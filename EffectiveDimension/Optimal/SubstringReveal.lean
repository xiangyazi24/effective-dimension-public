/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetNonoptimal
import EffectiveDimension.Euclidean.PointChainRule
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complexity lost when a substring is revealed

The oracle-relative prefix chain rule and conditional simulation inequality
show that revealing a substring decreases the complexity of the whole word
by at least the complexity of that substring, modulo logarithmic endpoint
and coding costs. Computable endpoint descriptions give the corresponding
bound for each fixed base oracle.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18, formula (1), and the coding estimates used in Lemma 20.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Pair coding and an inexpensive description of the revealed word imply
a logarithmic lower bound on the complexity lost when the oracle is
strengthened. Stull, Lemma 18, formula (1). -/
private theorem oracleComplexity_revelation_from_word_bounds
    (A R : Set ℕ)
    (hAR : charOracle A ≤ᵀ charOracle R)
    (cPair cReveal : ℝ)
    (hcPair : 0 ≤ cPair) (hcReveal : 0 ≤ cReveal) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p u : BitString) (b : ℕ),
        u.length ≤ b →
        (oracleComplexity A (pairCode u p) : ℝ) ≤
          (oracleComplexity A p : ℝ) +
            cPair * (Real.logb 2 ((b : ℝ) + 2) + 1) →
        (oracleComplexity R u : ℝ) ≤
          cReveal * (Real.logb 2 ((b : ℝ) + 2) + 1) →
        (oracleComplexity A p : ℝ) -
            (oracleComplexity R p : ℝ) ≥
          (oracleComplexity A u : ℝ) -
            C * (Real.logb 2 ((b : ℝ) + 2) + 1) := by
  obtain ⟨cConditional, hConditional⟩ :=
    stullConditionalOracle_cost A R hAR
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cWord, hcWord, hWord⟩ := stullWordComplexity_log_bound A
  let C : ℝ :=
    cPair + cReveal + 2 * cWord + |cChain| +
      (cConditional : ℝ) + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro p u b hu hpair hrevealed
  have hchain := (hChain u p).2
  have hconditionalNat := hConditional p u
  have hconditional :
      (oracleComplexity R p : ℝ) ≤
        (oraclePrefixComplexityNat A p u : ℝ) +
          (oracleComplexity R u : ℝ) +
          (cConditional : ℝ) := by
    exact_mod_cast hconditionalNat
  have hword := hWord u b hu
  have hlogNonneg :
      0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hlogChain :
      2 * Real.logb 2
          ((oracleComplexity A u : ℝ) + 1) ≤
        2 * Real.logb 2 ((b : ℝ) + 2) +
          2 * cWord := by
    have h := mul_le_mul_of_nonneg_left hword
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h]
  have hlogAbsorb :
      2 * Real.logb 2 ((b : ℝ) + 2) + 2 * cWord ≤
        2 * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          2 * cWord := by
    linarith
  have hlogCost :
      2 * Real.logb 2
          ((oracleComplexity A u : ℝ) + 1) ≤
        2 * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          2 * cWord :=
    hlogChain.trans hlogAbsorb
  have hcombined :
      (oracleComplexity A u : ℝ) +
          (oracleComplexity R p : ℝ) ≤
        (oracleComplexity A p : ℝ) +
          cPair * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          2 * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          2 * cWord + cChain +
          cReveal * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          (cConditional : ℝ) := by
    linarith only [hchain, hpair, hconditional, hrevealed, hlogCost]
  have hnonneg :
      0 ≤ 2 * cWord + |cChain| + (cConditional : ℝ) := by
    positivity
  have hbudget := mul_nonneg hnonneg hlogNonneg
  have hscaled :
      cPair * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          2 * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          2 * cWord + cChain +
          cReveal * (Real.logb 2 ((b : ℝ) + 2) + 1) +
          (cConditional : ℝ) ≤
        C * (Real.logb 2 ((b : ℝ) + 2) + 1) := by
    dsimp only [C]
    nlinarith only [hbudget, le_abs_self cChain]
  linarith only [hcombined, hscaled]

/-- Revealing a word through a stronger oracle loses at least its
base-oracle complexity, subject to the indicated pair-coding and reveal
estimates. Stull, Lemma 18, formula (1). -/
theorem oracleComplexity_substring_revelation_of_coding_bounds
    (A R : Set ℕ)
    (hAR : charOracle A ≤ᵀ charOracle R)
    (cPair cReveal : ℝ)
    (hcPair : 0 ≤ cPair) (hcReveal : 0 ≤ cReveal)
    (hPair : ∀ (p u : BitString) (b : ℕ),
      p.length ≤ b → u.length ≤ b →
      (oracleComplexity A (pairCode u p) : ℝ) ≤
        (oracleComplexity A p : ℝ) +
          cPair * (Real.logb 2 ((b : ℝ) + 2) + 1))
    (hReveal : ∀ (u : BitString) (_a b : ℕ),
      (oracleComplexity R u : ℝ) ≤
        cReveal * (Real.logb 2 ((b : ℝ) + 2) + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p u : BitString) (b : ℕ),
        p.length ≤ b → u.length ≤ b →
        (oracleComplexity A p : ℝ) -
            (oracleComplexity R p : ℝ) ≥
          (oracleComplexity A u : ℝ) -
            C * (Real.logb 2 ((b : ℝ) + 2) + 1) := by
  obtain ⟨C, hC, hcost⟩ :=
    oracleComplexity_revelation_from_word_bounds
      A R hAR cPair cReveal hcPair hcReveal
  refine ⟨C, hC, ?_⟩
  intro p u b hp hu
  exact hcost p u b hu (hPair p u b hp hu) (hReveal u 0 b)

private def stullSubstringPairWords (xs : List BitString) : BitString :=
  pairCode ((xs.getD 0 []).drop (decodeBits (xs.getD 1 [])))
    (xs.getD 0 [])

private theorem stullSubstringPairWords_computable :
    Computable stullSubstringPairWords := by
  have hword := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 0)).to_comp
  have ha := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 1)).to_comp)
  have hdrop := Primrec.list_drop.to_comp.comp ha hword
  have h := pairCode_computable.comp (hdrop.pair hword)
  exact h.of_eq fun _ => rfl

private def stullEndpointWords (f : ℕ → ℕ → BitString)
    (xs : List BitString) : BitString :=
  f (decodeBits (xs.getD 0 [])) (decodeBits (xs.getD 1 []))

private theorem stullEndpointWords_computableIn
    (R : Set ℕ) (f : ℕ → ℕ → BitString)
    (hf : ComputableIn {charOracle R}
      (fun ab : ℕ × ℕ => f ab.1 ab.2)) :
    ComputableIn {charOracle R} (stullEndpointWords f) := by
  have ha := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 0)).to_comp)
  have hb := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 1)).to_comp)
  have h := hf.comp (ha.computableIn.pair hb.computableIn)
  exact h.of_eq fun _ => rfl

/-- For each fixed base oracle, an interval produced from two endpoints
by a computation relative to the auxiliary oracle can be revealed with
logarithmic complexity loss. Stull, Lemma 18, formula (1).
The coding constants here are selected after the base oracle. -/
theorem oracleComplexity_substring_revelation_of_computable_endpoints
    (A B : Set ℕ) (f : ℕ → ℕ → BitString)
    (hf : ComputableIn {charOracle B}
      (fun ab : ℕ × ℕ => f ab.1 ab.2)) :
    ∃ C cB : ℝ, 0 ≤ C ∧ 0 ≤ cB ∧
      ∀ (p : BitString) (a b : ℕ),
        p.length = b → a ≤ b →
        f a b = p.drop a →
        (oracleComplexity A p : ℝ) -
            (oracleComplexity (oracleJoin A B) p : ℝ) ≥
          (oracleComplexity A (p.drop a) : ℝ) -
            C * (Real.logb 2 ((b : ℝ) + 2) + 1) - cB := by
  let R : Set ℕ := oracleJoin A B
  have hAR : charOracle A ≤ᵀ charOracle R := oracle_joins A B
  have hfR : ComputableIn {charOracle R}
      (fun ab : ℕ × ℕ => f ab.1 ab.2) := by
    exact RecursiveIn.subst hf (by
      simpa only [Set.mem_singleton_iff, forall_eq] using
        (oracle_joins_right A B))
  obtain ⟨cPairNat, hPairNat⟩ :=
    oracle_tuple_bounds_composition A 2
      (fun xs => Part.some (stullSubstringPairWords xs))
      stullSubstringPairWords_computable.partrecIn
  obtain ⟨cPairLog, hPairLog⟩ := oracleNatComplexity_log_bound A
  let cPair : ℝ := 2 + |cPairLog| + (cPairNat : ℝ)
  have hcPair : 0 ≤ cPair := by
    dsimp only [cPair]
    positivity
  have hPair : ∀ (p : BitString) (a b : ℕ),
      p.length = b → a ≤ b →
      (oracleComplexity A (pairCode (p.drop a) p) : ℝ) ≤
        (oracleComplexity A p : ℝ) +
          cPair * (Real.logb 2 ((b : ℝ) + 2) + 1) := by
    intro p a b _hp hab
    have heq : stullSubstringPairWords [p, natBits a] =
        pairCode (p.drop a) p := by
      simp [stullSubstringPairWords, natBits, decodeBits_natBits]
    have hc := hPairNat [p, natBits a]
      (stullSubstringPairWords [p, natBits a])
      (by simp) (Part.mem_some _)
    rw [heq] at hc
    have hnat :
        oracleComplexity A (pairCode (p.drop a) p) ≤
          oracleComplexity A p +
            oracleNatComplexity A a + cPairNat := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, oracleNatComplexity] using hc
    have hr :
        (oracleComplexity A (pairCode (p.drop a) p) : ℝ) ≤
          (oracleComplexity A p : ℝ) +
            (oracleNatComplexity A a : ℝ) + (cPairNat : ℝ) := by
      exact_mod_cast hnat
    have ha := hPairLog a
    have hla : Real.logb 2 ((a : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast (show a + 1 ≤ b + 2 by omega)
    have hlaScaled :
        2 * Real.logb 2 ((a : ℝ) + 1) ≤
          2 * Real.logb 2 ((b : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hla (by norm_num)
    have hlogNonneg :
        0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num)
      have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have hcoeff :
        0 ≤ |cPairLog| + (cPairNat : ℝ) := by
      positivity
    have hbudget := mul_nonneg hcoeff hlogNonneg
    dsimp only [cPair]
    nlinarith only [hr, ha, hlaScaled, hbudget, le_abs_self cPairLog]
  obtain ⟨cRevealNat, hRevealNat⟩ :=
    oracle_tuple_bounds_composition R 2
      (fun xs => Part.some (stullEndpointWords f xs))
      (stullEndpointWords_computableIn R f hfR).partrecIn
  obtain ⟨cRevealLog, hRevealLog⟩ := oracleNatComplexity_log_bound R
  let cReveal : ℝ := 4 + 2 * |cRevealLog| + (cRevealNat : ℝ)
  have hcReveal : 0 ≤ cReveal := by
    dsimp only [cReveal]
    positivity
  have hReveal : ∀ a b : ℕ, a ≤ b →
      (oracleComplexity R (f a b) : ℝ) ≤
        cReveal * (Real.logb 2 ((b : ℝ) + 2) + 1) := by
    intro a b hab
    have heq : stullEndpointWords f [natBits a, natBits b] =
        f a b := by
      simp [stullEndpointWords, natBits, decodeBits_natBits]
    have hc := hRevealNat [natBits a, natBits b]
      (stullEndpointWords f [natBits a, natBits b])
      (by simp) (Part.mem_some _)
    rw [heq] at hc
    have hnat :
        oracleComplexity R (f a b) ≤
          oracleNatComplexity R a +
            oracleNatComplexity R b + cRevealNat := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, oracleNatComplexity] using hc
    have hr :
        (oracleComplexity R (f a b) : ℝ) ≤
          (oracleNatComplexity R a : ℝ) +
            (oracleNatComplexity R b : ℝ) + (cRevealNat : ℝ) := by
      exact_mod_cast hnat
    have ha := hRevealLog a
    have hb := hRevealLog b
    have hla : Real.logb 2 ((a : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast (show a + 1 ≤ b + 2 by omega)
    have hlb : Real.logb 2 ((b : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      linarith
    have hlaScaled :
        2 * Real.logb 2 ((a : ℝ) + 1) ≤
          2 * Real.logb 2 ((b : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hla (by norm_num)
    have hlbScaled :
        2 * Real.logb 2 ((b : ℝ) + 1) ≤
          2 * Real.logb 2 ((b : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hlb (by norm_num)
    have hlogNonneg :
        0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num)
      have hbn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have hcoeff :
        0 ≤ 2 * |cRevealLog| + (cRevealNat : ℝ) := by
      positivity
    have hbudget := mul_nonneg hcoeff hlogNonneg
    dsimp only [cReveal]
    nlinarith only [hr, ha, hb, hlaScaled, hlbScaled, hbudget,
      le_abs_self cRevealLog]
  obtain ⟨C, hC, hcost⟩ :=
    oracleComplexity_revelation_from_word_bounds
      A R hAR cPair cReveal hcPair hcReveal
  refine ⟨C, 0, hC, by norm_num, ?_⟩
  intro p a b hp hab hsegment
  have hu : (p.drop a).length ≤ b := by
    rw [List.length_drop, hp]
    omega
  have hrevealed :
      (oracleComplexity R (p.drop a) : ℝ) ≤
        cReveal * (Real.logb 2 ((b : ℝ) + 2) + 1) := by
    rw [← hsegment]
    exact hReveal a b hab
  simpa only [R, sub_zero] using
    hcost p (p.drop a) b hu (hPair p a b hp hab) hrevealed

end Kolmogorov.PointToSet
