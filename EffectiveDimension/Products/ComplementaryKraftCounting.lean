/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.IncompressibleBlocks
import KolmogorovMathlib.Prefix.Kraft
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional Kraft bounds and admissible word distributions

N. Lutz, Fractal intersections and products via algorithmic dimension,
Section 6, Lemmas 11 and 12. The conditional Kraft inequality is at a
single oracle and a single condition; natural-number encodings are not
substituted for the binary outputs.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal BigOperators

noncomputable section

/-- Kraft's inequality for all conditional binary outputs at a single
oracle and condition. N. Lutz, Section 6, incompressible blocks. -/
theorem oracleConditionalKraft_tsum (B : Set ℕ) (w : BitString) :
    (∑' u : BitString,
      (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat B u w) ≤ 1 := by
  have hprefix : IsPrefixMachine (optimalOraclePrefix B) :=
    (exists_optimalOraclePrefix_spec B).2.1
  have hm := tsum_aprioriMeasure_le_one (optimalOraclePrefix B) w hprefix
  have hle : ∀ u : BitString,
      (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat B u w ≤
        aprioriMeasure (optimalOraclePrefix B) u w := by
    intro u
    rw [← complexityWeight_coe, oraclePrefixComplexity_coe,
      oraclePrefixComplexity]
    exact complexityWeight_KP_le_aprioriMeasure (optimalOraclePrefix B) u w
  exact (ENNReal.tsum_le_tsum hle).trans hm

/-- The shortest conditional programs for distinct outputs are distinct
and their image is prefix-free at the given condition.
N. Lutz, Section 6, Kraft counting. -/
theorem exists_oracleConditionalShortestPrograms
    (B : Set ℕ) (w : BitString) :
    ∃ p : BitString → BitString,
      Function.Injective p ∧
      (∀ u, (p u).length = oraclePrefixComplexityNat B u w) ∧
      IsPrefixFree (Set.range p) := by
  classical
  have hex : ∀ u : BitString, ∃ p : BitString,
      produces (optimalOraclePrefix B) p w u ∧
      p.length = oraclePrefixComplexityNat B u w := by
    intro u
    obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
      (exists_optimalOraclePrefix_finite B u w)
    refine ⟨p, hp, ?_⟩
    apply ENat.natCast_inj.mp
    exact hlen.trans (oraclePrefixComplexity_coe B u w).symm
  choose p hp hlen using hex
  refine ⟨p, ?_, hlen, ?_⟩
  · intro u v huv
    exact Part.mem_unique (huv ▸ hp u) (hp v)
  · have hU := (exists_optimalOraclePrefix_spec B).2.1
    apply (hU w).mono
    rintro q ⟨u, rfl⟩
    exact produces_mem_domainAt (hp u)

/-- Finite real Kraft sum for arbitrary conditional outputs, with
no loss depending on the condition or output lengths.
N. Lutz, Section 6, Lemma 12, Kraft counting. -/
theorem oracleConditionalKraft_finset
    (B : Set ℕ) (w : BitString) (F : Finset BitString) :
    ∑ u ∈ F, ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat B u w ≤ 1 := by
  classical
  obtain ⟨p, hp, hlen, hprefix⟩ :=
    exists_oracleConditionalShortestPrograms B w
  have hpf : IsPrefixFree ((F.image p : Finset BitString) : Set BitString) := by
    apply hprefix.mono
    intro v hv
    change v ∈ F.image p at hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u, rfl⟩
  have h := finset_kraft_real_le_one (F.image p) hpf
  rw [Finset.sum_image hp.injOn] at h
  simpa only [hlen] using h

/-- Binary inverse powers decrease with the exponent.
N. Lutz, Section 6, finite Kraft weights. -/
theorem complementaryHalfPow_antitone {a b : ℕ} (h : a ≤ b) :
    ((1 : ℝ) / 2) ^ b ≤ ((1 : ℝ) / 2) ^ a := by
  simpa only [div_pow, one_pow] using
    (one_div_pow_le_one_div_pow_of_le (a := (2 : ℝ))
      (by norm_num) h)

/-- A finite set of outputs of conditional prefix complexity at most
k has cardinality at most 2^k.
N. Lutz, Section 6, exact Kraft sublevel count. -/
theorem oracleConditionalSublevel_card_le
    (B : Set ℕ) (w : BitString) (F : Finset BitString) (k : ℕ)
    (hF : ∀ u ∈ F, oraclePrefixComplexityNat B u w ≤ k) :
    F.card ≤ 2 ^ k := by
  have hsum : (F.card : ℝ) * ((1 : ℝ) / 2) ^ k ≤ 1 := by
    calc
      _ = ∑ u ∈ F, ((1 : ℝ) / 2) ^ k := by simp
      _ ≤ ∑ u ∈ F, ((1 : ℝ) / 2) ^
          oraclePrefixComplexityNat B u w :=
        Finset.sum_le_sum fun u hu => complementaryHalfPow_antitone (hF u hu)
      _ ≤ 1 := oracleConditionalKraft_finset B w F
  have hprod :
      ((1 : ℝ) / 2) ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hscaled := mul_le_mul_of_nonneg_right hsum
    (by positivity : 0 ≤ (2 : ℝ) ^ k)
  have hcard : (F.card : ℝ) ≤ (2 : ℝ) ^ k := by
    rw [mul_assoc, hprod, mul_one, one_mul] at hscaled
    exact hscaled
  exact_mod_cast hcard

/-- The length-L words admissible for a random block.
N. Lutz, Section 6, equation (31). -/
def complementaryAdmissibleWords (B : Set ℕ) (w : BitString)
    (L : ℕ) : Finset BitString := by
  classical
  exact (stringsOfLength L).filter
    (fun u => L ≤ oraclePrefixComplexityNat B u w)

/-- Membership is exactly the length and full incompressibility test.
N. Lutz, Section 6, equation (31). -/
theorem mem_complementaryAdmissibleWords
    (B : Set ℕ) (w u : BitString) (L : ℕ) :
    u ∈ complementaryAdmissibleWords B w L ↔
      u.length = L ∧ L ≤ oraclePrefixComplexityNat B u w := by
  classical
  simp only [complementaryAdmissibleWords, Finset.mem_filter,
    mem_stringsOfLength]

/-- For positive L, at most half of the length-L outputs are shorter
than L in conditional prefix complexity.
N. Lutz, Section 6, Lemma 12, Kraft counting. -/
theorem complementaryShortWords_card_le
    (B : Set ℕ) (w : BitString) (L : ℕ) :
    ((stringsOfLength L).filter
      (fun u => oraclePrefixComplexityNat B u w < L)).card ≤ 2 ^ (L - 1) := by
  classical
  apply oracleConditionalSublevel_card_le B w _ (L - 1)
  intro u hu
  have h := (Finset.mem_filter.mp hu).2
  omega

/-- At least half of all words of any prescribed length are admissible.
The zero-length case also has its unique word.
N. Lutz, Section 6, random block selection. -/
theorem complementaryAdmissibleWords_card_ge
    (B : Set ℕ) (w : BitString) (L : ℕ) :
    2 ^ (L - 1) ≤ (complementaryAdmissibleWords B w L).card := by
  classical
  cases L with
  | zero =>
      have h : [] ∈ complementaryAdmissibleWords B w 0 :=
        (mem_complementaryAdmissibleWords B w [] 0).2 ⟨rfl, Nat.zero_le _⟩
      simpa using (Finset.card_pos.mpr ⟨[], h⟩)
  | succ L =>
      have hparts := Finset.card_filter_add_card_filter_not
        (s := stringsOfLength (L + 1))
        (fun u : BitString => oraclePrefixComplexityNat B u w < L + 1)
      simp only [not_lt] at hparts
      change
        ((stringsOfLength (L + 1)).filter
          (fun u => oraclePrefixComplexityNat B u w < L + 1)).card +
          (complementaryAdmissibleWords B w (L + 1)).card =
          (stringsOfLength (L + 1)).card at hparts
      rw [card_stringsOfLength, pow_succ] at hparts
      have hbad := complementaryShortWords_card_le B w (L + 1)
      have hsub : L + 1 - 1 = L := by omega
      rw [hsub] at hbad
      change 2 ^ (L + 1 - 1) ≤
        (complementaryAdmissibleWords B w (L + 1)).card
      rw [hsub]
      omega

/-- Every conditional admissible family is nonempty.
N. Lutz, Section 6, equation (31). -/
theorem complementaryAdmissibleWords_nonempty
    (B : Set ℕ) (w : BitString) (L : ℕ) :
    (complementaryAdmissibleWords B w L).Nonempty := by
  apply Finset.card_pos.mp
  exact lt_of_lt_of_le (by positivity)
    (complementaryAdmissibleWords_card_ge B w L)

/-- A finite word cylinder at prescribed length.
N. Lutz, Section 6, prefix-counting argument. -/
theorem complementaryWordCylinder_card (u : BitString) (L : ℕ)
    (hu : u.length ≤ L) :
    ((stringsOfLength L).filter (fun v => u <+: v)).card =
      2 ^ (L - u.length) := by
  classical
  have heq :
      (stringsOfLength L).filter (fun v => u <+: v) =
        (stringsOfLength (L - u.length)).image (fun t => u ++ t) := by
    ext v
    rw [Finset.mem_filter, mem_stringsOfLength, Finset.mem_image]
    constructor
    · rintro ⟨hlen, hpre⟩
      refine ⟨v.drop u.length, ?_, ?_⟩
      · rw [mem_stringsOfLength, List.length_drop, hlen]
      · exact List.prefix_iff_eq_append.mp hpre
    · rintro ⟨t, ht, rfl⟩
      rw [mem_stringsOfLength] at ht
      refine ⟨?_, List.prefix_append u t⟩
      rw [List.length_append, ht]
      omega
  rw [heq, Finset.card_image_of_injective _
    (fun a b hab => List.append_cancel_left hab), card_stringsOfLength]

/-- Uniform point weights for a nonempty finite family of words.
N. Lutz, Section 6, distribution on admissible blocks. -/
def complementaryUniformWeight (F : Finset BitString) (u : BitString) : ℝ :=
  if u ∈ F then (F.card : ℝ)⁻¹ else 0

/-- All uniform point weights are nonnegative.
N. Lutz, Section 6, finite block probabilities. -/
theorem complementaryUniformWeight_nonneg (F : Finset BitString) (u : BitString) :
    0 ≤ complementaryUniformWeight F u := by
  unfold complementaryUniformWeight
  split <;> positivity

/-- Summing uniform weights over a finite event gives its cardinality
divided by the size of the admissible family.
N. Lutz, Section 6, uniform block probability. -/
theorem complementaryUniformWeight_sum
    (F G : Finset BitString) (hG : G ⊆ F) :
    (∑ u ∈ G, complementaryUniformWeight F u) =
      (G.card : ℝ) / (F.card : ℝ) := by
  calc
    _ = ∑ _u ∈ G, (F.card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [complementaryUniformWeight, hG hu, ↓reduceIte]
    _ = _ := by simp [div_eq_mul_inv]

/-- Uniform weights sum to one on a nonempty finite family.
N. Lutz, Section 6, block probabilities. -/
theorem complementaryUniformWeight_total
    (F : Finset BitString) (hF : F.Nonempty) :
    (∑ u ∈ F, complementaryUniformWeight F u) = 1 := by
  rw [complementaryUniformWeight_sum F F (fun _ h => h)]
  have hp : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hF
  exact div_self hp.ne'

/-- The probability of an initial segment under uniform choice of
an admissible word. N. Lutz, Section 6, partial-block cylinders. -/
def complementaryAdmissibleCylinder
    (B : Set ℕ) (w : BitString) (L : ℕ) (u : BitString) : ℝ := by
  classical
  exact
    (((complementaryAdmissibleWords B w L).filter
      (fun v => u <+: v)).card : ℝ) /
      ((complementaryAdmissibleWords B w L).card : ℝ)

/-- A uniform admissible block has cylinder probability at most
2 times the fair binary probability of the visible initial segment.
The inequality holds also at length zero.
N. Lutz, Section 6, Lemma 12, partial-block cylinder estimate. -/
theorem complementaryAdmissibleCylinder_le
    (B : Set ℕ) (w u : BitString) (L : ℕ) (hu : u.length ≤ L) :
    complementaryAdmissibleCylinder B w L u * (2 : ℝ) ^ u.length ≤ 2 := by
  classical
  have hsub :
      (complementaryAdmissibleWords B w L).filter (fun v => u <+: v) ⊆
        (stringsOfLength L).filter (fun v => u <+: v) := by
    intro v hv
    obtain ⟨hv, hpre⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨
      (mem_stringsOfLength L v).mpr
        ((mem_complementaryAdmissibleWords B w v L).mp hv).1,
      hpre⟩
  have hn := (Finset.card_le_card hsub).trans_eq
    (complementaryWordCylinder_card u L hu)
  have hd := complementaryAdmissibleWords_card_ge B w L
  have hp : (0 : ℝ) < ((complementaryAdmissibleWords B w L).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      (complementaryAdmissibleWords_nonempty B w L)
  have hnR : (((complementaryAdmissibleWords B w L).filter
      (fun v => u <+: v)).card : ℝ) ≤ (2 : ℝ) ^ (L - u.length) := by
    exact_mod_cast hn
  have hdR : (2 : ℝ) ^ (L - 1) ≤
      ((complementaryAdmissibleWords B w L).card : ℝ) := by
    exact_mod_cast hd
  have hpow : (2 : ℝ) ^ (L - u.length) * (2 : ℝ) ^ u.length =
      (2 : ℝ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hu]
  have htwice : (2 : ℝ) ^ L ≤ 2 * (2 : ℝ) ^ (L - 1) := by
    cases L with
    | zero => norm_num
    | succ L => simp [pow_succ, mul_comm]
  unfold complementaryAdmissibleCylinder
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ (2 : ℝ) ^ (L - u.length) * (2 : ℝ) ^ u.length :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    _ = (2 : ℝ) ^ L := hpow
    _ ≤ 2 * (2 : ℝ) ^ (L - 1) := htwice
    _ ≤ _ := mul_le_mul_of_nonneg_left hdR (by norm_num)

/-- Full admissibility implies the same type of uniform logarithmic
prefix deficiency used for the random blocks of Lemma 11.
The constant is chosen before the condition, block and prefix length.
N. Lutz, Section 6, equation (31). -/
theorem complementaryAdmissibleWords_prefix_loss (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w v : BitString) (L t : ℕ),
      v ∈ complementaryAdmissibleWords B w L → t ≤ L →
      (t : ℝ) - C * Real.logb 2 ((L : ℝ) + 2) - C ≤
        (oraclePrefixComplexityNat B (v.take t) w : ℝ) := by
  obtain ⟨C, hC, h⟩ := oraclePrefixComplexityNat_prefix_loss B
  refine ⟨C, hC, ?_⟩
  intro w v L t hv ht
  obtain ⟨hlen, hfull⟩ := (mem_complementaryAdmissibleWords B w v L).mp hv
  have hh := h w v t (by simpa only [hlen] using ht)
  rw [hlen] at hh
  have hc : (L : ℝ) ≤ (oraclePrefixComplexityNat B v w : ℝ) := by
    exact_mod_cast hfull
  linarith only [hh, hc]

end

end Kolmogorov.PointToSet
