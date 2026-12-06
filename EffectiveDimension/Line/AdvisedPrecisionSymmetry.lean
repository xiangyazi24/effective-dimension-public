/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedPointChain
import EffectiveDimension.Line.PrecisionSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-scale precision symmetry with finite conditional advice

A signed dyadic floor at a finer scale coarsens exactly to the signed
dyadic floor at a coarser scale. Consequently, a coarse/fine pair of
grid descriptions can be reconstructed from the finer grid description
and the coarser precision index. The upper and lower conditional
prefix chain inequalities give the self-information identity with
uniform logarithmic precision error and one fixed oracle.

Reference: Lutz–Stull (2020), Lemma 2.6(ii).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem dyadicFloor_coarsening (t : ℝ) (s k : ℕ) :
    rationalDyadicFloor (realDyadicFloor t (s + k)) s =
      realDyadicFloor t s := by
  let a : ℤ := ⌊t * (2 : ℝ) ^ s⌋
  let b : ℤ := ⌊t * (2 : ℝ) ^ (s + k)⌋
  let q : ℚ := (2 : ℚ) ^ k
  have hpowR : 0 < (2 : ℝ) ^ k := by positivity
  have hpowQ : 0 < q := by dsimp [q]; positivity
  have hlowR :
      ((a * (2 : ℤ) ^ k : ℤ) : ℝ) ≤
        t * (2 : ℝ) ^ (s + k) := by
    calc
      ((a * (2 : ℤ) ^ k : ℤ) : ℝ) =
          (a : ℝ) * (2 : ℝ) ^ k := by norm_cast
      _ ≤ (t * (2 : ℝ) ^ s) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right
          (show (a : ℝ) ≤ t * (2 : ℝ) ^ s from Int.floor_le _) hpowR.le
      _ = t * (2 : ℝ) ^ (s + k) := by rw [pow_add]; ring
  have hhighR :
      t * (2 : ℝ) ^ (s + k) <
        (((a + 1) * (2 : ℤ) ^ k : ℤ) : ℝ) := by
    calc
      t * (2 : ℝ) ^ (s + k) =
          (t * (2 : ℝ) ^ s) * (2 : ℝ) ^ k := by rw [pow_add]; ring
      _ < ((a : ℝ) + 1) * (2 : ℝ) ^ k :=
        mul_lt_mul_of_pos_right
          (show t * (2 : ℝ) ^ s < (a : ℝ) + 1 from Int.lt_floor_add_one _)
          hpowR
      _ = (((a + 1) * (2 : ℤ) ^ k : ℤ) : ℝ) := by norm_cast
  have hlow : a * (2 : ℤ) ^ k ≤ b := (Int.le_floor).2 hlowR
  have hhigh : b < (a + 1) * (2 : ℤ) ^ k :=
    (Int.floor_lt).2 hhighR
  have hlowQ : (a : ℚ) * q ≤ (b : ℚ) := by
    dsimp [q]
    exact_mod_cast hlow
  have hhighQ : (b : ℚ) < ((a + 1 : ℤ) : ℚ) * q := by
    dsimp [q]
    exact_mod_cast hhigh
  have hfloor : ⌊(b : ℚ) / q⌋ = a := by
    apply le_antisymm
    · have hdiv : (b : ℚ) / q < (a : ℚ) + 1 := by
        apply (div_lt_iff₀ hpowQ).2
        simpa only [Int.cast_add, Int.cast_one] using hhighQ
      have hdiv' : (b : ℚ) / q < ((a + 1 : ℤ) : ℚ) := by
        push_cast
        exact hdiv
      have hh : ⌊(b : ℚ) / q⌋ < a + 1 := (Int.floor_lt).2 hdiv'
      omega
    · exact (Int.le_floor).2 ((le_div_iff₀ hpowQ).2 hlowQ)
  have hs0 : (2 : ℚ) ^ s ≠ 0 := by positivity
  have hk0 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have harg :
      ((b : ℚ) / (2 : ℚ) ^ (s + k)) * (2 : ℚ) ^ s =
        (b : ℚ) / q := by
    dsimp [q]
    rw [pow_add]
    field_simp [hs0, hk0]
  change
    (⌊((b : ℚ) / (2 : ℚ) ^ (s + k)) * (2 : ℚ) ^ s⌋ : ℚ) /
        (2 : ℚ) ^ s =
      (a : ℚ) / (2 : ℚ) ^ s
  rw [harg, hfloor]

/-- Coarsening a signed real dyadic grid by a rational dyadic floor
reproduces the coarser real dyadic grid, including negative coordinates.
See Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem rationalDyadicGrid_realDyadicGrid {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) {s r : ℕ} (hsr : s ≤ r) :
    rationalDyadicGrid (realDyadicGrid z r) s =
      realDyadicGrid z s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hsr
  funext j
  exact dyadicFloor_coarsening (z j) s k

private theorem precisionLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  exact Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
    (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

private theorem precisionLog_mono (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hle : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

private theorem precisionLog_succ_le (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hle : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

private theorem precisionLog_abs_slack
    (c : ℝ) (s r : ℕ) (hsr : s ≤ r) :
    c * Real.logb 2 ((s : ℝ) + 2) + c ≤
      |c| * Real.logb 2 ((r : ℝ) + 2) + |c| := by
  let Ls := Real.logb 2 ((s : ℝ) + 2)
  let Lr := Real.logb 2 ((r : ℝ) + 2)
  have hLs : 0 ≤ Ls := precisionLog_nonneg s
  have hsrLog : Ls ≤ Lr := precisionLog_mono s r hsr
  have hfirst := mul_le_mul_of_nonneg_right (le_abs_self c) hLs
  have hsecond := mul_le_mul_of_nonneg_left hsrLog (abs_nonneg c)
  dsimp only [Ls, Lr] at hfirst hsecond
  linarith [le_abs_self c]

private def precisionPairSwap (w : BitString) : BitString :=
  pairCode (decodeSecond w) (decodeFirst w)

private theorem precisionPairSwap_computable :
    Computable precisionPairSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

private theorem precisionPairSwap_pair (u v : BitString) :
    precisionPairSwap (pairCode u v) = pairCode v u := by
  simp [precisionPairSwap, decodeFirst_pairCode, decodeSecond_pairCode]

/-- The advised complexity at a fine precision is at most the advised
coarse precision complexity plus the advised conditional self-information,
with logarithmic overhead uniform in the point, advice, and precisions.
See Lutz–Stull (2020), Lemma 2.6(ii), upper inequality. -/
theorem advisedPrecisionComplexity_le_coarse_add_conditional
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ), s ≤ r →
      (advisedPrecisionComplexityNat n A z r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cC, hC⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv n n hn hn A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cProject, hProject⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A precisionPairSwap precisionPairSwap_computable
  let coeff : ℝ := 2 * |cG| + |cC|
  let c : ℝ := coeff + (cProject : ℝ) + (cSwap : ℝ) + |cChain| + 1
  refine ⟨c, ?_⟩
  intro σ z r s hsr
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid z s)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := precisionLog_nonneg r
  have hGFine :
      (advisedPrecisionComplexityNat n A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A U σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z r).1
    have hslack := precisionLog_abs_slack cG r r le_rfl
    dsimp only [U, L] at *
    linarith only [hh, hslack]
  have hGCoarse :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z s).2
    have hslack := precisionLog_abs_slack cG s r hsr
    dsimp only [V, L] at *
    linarith only [hh, hslack]
  have hCAdv :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          n n hn hn A z z r s σ : ℝ) +
          |cC| * L + |cC| := by
    have hh := (hC σ z z r s).2
    have hslack := precisionLog_abs_slack cC r r le_rfl
    simp only [max_eq_left hsr] at hh
    dsimp only [U, V, L] at *
    linarith only [hh, hslack]
  have hProjNat :
      oraclePrefixComplexityNat A U σ ≤
        oraclePrefixComplexityNat A (pairCode V U) σ + cProject := by
    simpa only [decodeSecond_pairCode] using
      hProject (pairCode V U) σ
  have hSwapNat :
      oraclePrefixComplexityNat A U (pairCode σ V) ≤
        oraclePrefixComplexityNat A U (pairCode V σ) + cSwap := by
    simpa only [precisionPairSwap_pair] using
      hSwap U (pairCode σ V)
  have hProjR :
      (oraclePrefixComplexityNat A U σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) +
          (cProject : ℝ) := by exact_mod_cast hProjNat
  have hSwapR :
      (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          (cSwap : ℝ) := by exact_mod_cast hSwapNat
  have hChainR := (hChain σ V U).1
  have hRaw :
      (advisedPrecisionComplexityNat n A z r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) +
          coeff * L +
          (coeff + (cProject : ℝ) + (cSwap : ℝ) + cChain) := by
    dsimp only [coeff]
    linarith only [hGFine, hGCoarse, hCAdv, hProjR, hSwapR, hChainR]
  have hConst :
      coeff + (cProject : ℝ) + (cSwap : ℝ) + cChain ≤ c := by
    dsimp [c]
    linarith [le_abs_self cChain]
  have hCoeff : coeff ≤ c := by
    dsimp [c]
    have hp : (0 : ℝ) ≤ (cProject : ℝ) := Nat.cast_nonneg _
    have hs : (0 : ℝ) ≤ (cSwap : ℝ) := Nat.cast_nonneg _
    linarith [hp, hs, abs_nonneg cChain]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  dsimp only [L] at hRaw hCoeffScaled
  linarith only [hRaw, hConst, hCoeffScaled]

private noncomputable def coarsenAndPair (n : ℕ) (w : BitString × ℕ) : BitString :=
  pairCode (rationalCoarseGridCode n w.1 w.2) w.1

private theorem coarsenAndPair_computable (n : ℕ) :
    Computable (coarsenAndPair n) := by
  have hCoarse : Computable
      (fun w : BitString × ℕ => rationalCoarseGridCode n w.1 w.2) :=
    rationalCoarseGridCode_computable n
  have hFirst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hArgs := hCoarse.pair hFirst
  have h := pairCode_computable.comp hArgs
  exact h

private theorem coarsenAndPair_realDyadicGrid
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    {s r : ℕ} (hsr : s ≤ r) :
    coarsenAndPair n
        (rationalEuclideanVectorCode n (realDyadicGrid z r), s) =
      pairCode
        (rationalEuclideanVectorCode n (realDyadicGrid z s))
        (rationalEuclideanVectorCode n (realDyadicGrid z r)) := by
  change
    pairCode
        (rationalCoarseGridCode n
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) s)
        (rationalEuclideanVectorCode n (realDyadicGrid z r)) =
      pairCode
        (rationalEuclideanVectorCode n (realDyadicGrid z s))
        (rationalEuclideanVectorCode n (realDyadicGrid z r))
  rw [rationalCoarseGridCode_vector,
    rationalDyadicGrid_realDyadicGrid z hsr]

/-- For a fixed Euclidean point, the advised coarse-scale complexity
plus advised two-scale self-information is at most the advised
fine-scale complexity with logarithmic overhead. The constant is
independent of the advice and of both precisions.
See Lutz–Stull (2020), Lemma 2.6(ii), lower inequality. -/
theorem advisedCoarse_add_conditional_le_precisionComplexity
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ (σ : BitString) (r s : ℕ), s ≤ r →
      (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cC, hC⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv n n hn hn A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A precisionPairSwap precisionPairSwap_computable
  obtain ⟨cPair, hPair⟩ :=
    oracle_precision_parameter_conditional_cost A
      (coarsenAndPair n) (coarsenAndPair_computable n)
  obtain ⟨M, hM, hLinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A z
  let coeff : ℝ := 2 * |cG| + |cC| + 4
  let c : ℝ :=
    coeff + (cSwap : ℝ) + |cChain| + |cPair| +
      2 * |Real.logb 2 M| + 1
  refine ⟨c, ?_⟩
  intro σ r s hsr
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid z s)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := precisionLog_nonneg r
  have hGCoarse :
      (advisedPrecisionComplexityNat n A z s σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z s).1
    have hslack := precisionLog_abs_slack cG s r hsr
    dsimp only [V, L] at *
    linarith only [hh, hslack]
  have hCAdv :
      (advisedConditionalPrecisionComplexityNat
        n n hn hn A z z r s σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          |cC| * L + |cC| := by
    have hh := (hC σ z z r s).1
    have hslack := precisionLog_abs_slack cC r r le_rfl
    simp only [max_eq_left hsr] at hh
    dsimp only [U, V, L] at *
    linarith only [hh, hslack]
  have hGFine :
      (oraclePrefixComplexityNat A U σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z r).2
    have hslack := precisionLog_abs_slack cG r r le_rfl
    dsimp only [U, L] at *
    linarith only [hh, hslack]
  have hSwapNat :
      oraclePrefixComplexityNat A U (pairCode V σ) ≤
        oraclePrefixComplexityNat A U (pairCode σ V) + cSwap := by
    simpa only [precisionPairSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapR :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by exact_mod_cast hSwapNat
  have hChainR := (hChain σ V U).2
  have hPairR :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (oraclePrefixComplexityNat A U σ : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + cPair := by
    have hh := hPair U σ s
    simpa only [coarsenAndPair_realDyadicGrid n z hsr, U, V] using hh
  have hPairLog :
      2 * Real.logb 2 ((s : ℝ) + 1) ≤ 2 * L := by
    have hh := precisionLog_succ_le s r hsr
    dsimp only [L]
    linarith only [hh]
  have hLin : (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤
      M * ((r : ℝ) + 2) := by
    have hsmall := hLinear σ s
    have hle : (s : ℝ) + 2 ≤ (r : ℝ) + 2 := by
      have hs : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
      linarith
    exact hsmall.trans (mul_le_mul_of_nonneg_left hle hM.le)
  have hKLog :
      2 * Real.logb 2 ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * L + 2 * Real.logb 2 M := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hLin
    calc
      2 * Real.logb 2 ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
          2 * Real.logb 2 (M * ((r : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 2 * L + 2 * Real.logb 2 M := by
        rw [Real.logb_mul (ne_of_gt hM)
          (show (r : ℝ) + 2 ≠ 0 by positivity)]
        ring
  have hRaw :
      (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          coeff * L +
          (2 * |cG| + |cC| + (cSwap : ℝ) + cChain + cPair +
            2 * Real.logb 2 M) := by
    dsimp only [coeff]
    linarith only [hGCoarse, hCAdv, hSwapR, hChainR,
      hPairR, hPairLog, hKLog, hGFine]
  have hCoeff : coeff ≤ c := by
    dsimp [c]
    have hs : (0 : ℝ) ≤ (cSwap : ℝ) := Nat.cast_nonneg _
    linarith [hs, abs_nonneg cChain, abs_nonneg cPair,
      abs_nonneg (Real.logb 2 M)]
  have hConst :
      2 * |cG| + |cC| + (cSwap : ℝ) + cChain + cPair +
          2 * Real.logb 2 M ≤ c := by
    dsimp [c, coeff]
    linarith [le_abs_self cChain, le_abs_self cPair,
      le_abs_self (Real.logb 2 M)]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  dsimp only [L] at hRaw hCoeffScaled
  linarith only [hRaw, hConst, hCoeffScaled]

theorem advisedCoarse_add_conditional_le_precisionComplexity_bounded
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (R : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin n, |z j| ≤ (R : ℝ)) →
      ∀ (σ : BitString) (r s : ℕ), s ≤ r →
      (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cC, hC⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv n n hn hn A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A precisionPairSwap precisionPairSwap_computable
  obtain ⟨cPair, hPair⟩ :=
    oracle_precision_parameter_conditional_cost A
      (coarsenAndPair n) (coarsenAndPair_computable n)
  obtain ⟨M, hM, hLinear⟩ :=
    advisedGridCode_complexity_linear_bounded n hn A R
  let coeff : ℝ := 2 * |cG| + |cC| + 4
  let c : ℝ :=
    coeff + (cSwap : ℝ) + |cChain| + |cPair| +
      2 * |Real.logb 2 M| + 1
  refine ⟨c, ?_⟩
  intro z hz σ r s hsr
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid z s)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := precisionLog_nonneg r
  have hGCoarse :
      (advisedPrecisionComplexityNat n A z s σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z s).1
    have hslack := precisionLog_abs_slack cG s r hsr
    dsimp only [V, L] at *
    linarith only [hh, hslack]
  have hCAdv :
      (advisedConditionalPrecisionComplexityNat
        n n hn hn A z z r s σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          |cC| * L + |cC| := by
    have hh := (hC σ z z r s).1
    have hslack := precisionLog_abs_slack cC r r le_rfl
    simp only [max_eq_left hsr] at hh
    dsimp only [U, V, L] at *
    linarith only [hh, hslack]
  have hGFine :
      (oraclePrefixComplexityNat A U σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z r).2
    have hslack := precisionLog_abs_slack cG r r le_rfl
    dsimp only [U, L] at *
    linarith only [hh, hslack]
  have hSwapNat :
      oraclePrefixComplexityNat A U (pairCode V σ) ≤
        oraclePrefixComplexityNat A U (pairCode σ V) + cSwap := by
    simpa only [precisionPairSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapR :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by exact_mod_cast hSwapNat
  have hChainR := (hChain σ V U).2
  have hPairR :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (oraclePrefixComplexityNat A U σ : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + cPair := by
    have hh := hPair U σ s
    simpa only [coarsenAndPair_realDyadicGrid n z hsr, U, V] using hh
  have hPairLog :
      2 * Real.logb 2 ((s : ℝ) + 1) ≤ 2 * L := by
    have hh := precisionLog_succ_le s r hsr
    dsimp only [L]
    linarith only [hh]
  have hLin : (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤
      M * ((r : ℝ) + 2) := by
    have hsmall := hLinear z hz σ s
    have hle : (s : ℝ) + 2 ≤ (r : ℝ) + 2 := by
      have hs : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
      linarith
    exact hsmall.trans (mul_le_mul_of_nonneg_left hle hM.le)
  have hKLog :
      2 * Real.logb 2 ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * L + 2 * Real.logb 2 M := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hLin
    calc
      2 * Real.logb 2 ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
          2 * Real.logb 2 (M * ((r : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 2 * L + 2 * Real.logb 2 M := by
        rw [Real.logb_mul (ne_of_gt hM)
          (show (r : ℝ) + 2 ≠ 0 by positivity)]
        ring
  have hRaw :
      (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          coeff * L +
          (2 * |cG| + |cC| + (cSwap : ℝ) + cChain + cPair +
            2 * Real.logb 2 M) := by
    dsimp only [coeff]
    linarith only [hGCoarse, hCAdv, hSwapR, hChainR,
      hPairR, hPairLog, hKLog, hGFine]
  have hCoeff : coeff ≤ c := by
    dsimp [c]
    have hs : (0 : ℝ) ≤ (cSwap : ℝ) := Nat.cast_nonneg _
    linarith [hs, abs_nonneg cChain, abs_nonneg cPair,
      abs_nonneg (Real.logb 2 M)]
  have hConst :
      2 * |cG| + |cC| + (cSwap : ℝ) + cChain + cPair +
          2 * Real.logb 2 M ≤ c := by
    dsimp [c, coeff]
    linarith [le_abs_self cChain, le_abs_self cPair,
      le_abs_self (Real.logb 2 M)]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  dsimp only [L] at hRaw hCoeffScaled
  linarith only [hRaw, hConst, hCoeffScaled]


/-- The reverse self two-scale rule with the size of the coarse grid code
left as an explicit parameter: for any bound `B` on
`K^A(⟨z⟩_s | σ) + 1`, the error is `c log₂(r+2) + c + 2 log₂ B`, with `c`
independent of `z`, `σ`, `r`, `s` and `B`. -/
theorem advisedCoarse_add_conditional_le_precisionComplexity_of_gridBound
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : BitString) (r s : ℕ), s ≤ r →
      ∀ B : ℝ,
      (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n (realDyadicGrid z s)) σ : ℝ) + 1 ≤ B →
      (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c + 2 * Real.logb 2 B := by
  obtain ⟨cG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cC, hC⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv n n hn hn A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A precisionPairSwap precisionPairSwap_computable
  obtain ⟨cPair, hPair⟩ :=
    oracle_precision_parameter_conditional_cost A
      (coarsenAndPair n) (coarsenAndPair_computable n)
  let coeff : ℝ := 2 * |cG| + |cC| + 2
  let c : ℝ := coeff + (cSwap : ℝ) + |cChain| + |cPair| + 1
  refine ⟨c, ?_⟩
  intro z σ r s hsr B hB
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid z s)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := precisionLog_nonneg r
  have hGCoarse :
      (advisedPrecisionComplexityNat n A z s σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z s).1
    have hslack := precisionLog_abs_slack cG s r hsr
    dsimp only [V, L] at *
    linarith only [hh, hslack]
  have hCAdv :
      (advisedConditionalPrecisionComplexityNat
        n n hn hn A z z r s σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          |cC| * L + |cC| := by
    have hh := (hC σ z z r s).1
    have hslack := precisionLog_abs_slack cC r r le_rfl
    simp only [max_eq_left hsr] at hh
    dsimp only [U, V, L] at *
    linarith only [hh, hslack]
  have hGFine :
      (oraclePrefixComplexityNat A U σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ z r).2
    have hslack := precisionLog_abs_slack cG r r le_rfl
    dsimp only [U, L] at *
    linarith only [hh, hslack]
  have hSwapNat :
      oraclePrefixComplexityNat A U (pairCode V σ) ≤
        oraclePrefixComplexityNat A U (pairCode σ V) + cSwap := by
    simpa only [precisionPairSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapR :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by exact_mod_cast hSwapNat
  have hChainR := (hChain σ V U).2
  have hPairR :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (oraclePrefixComplexityNat A U σ : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + cPair := by
    have hh := hPair U σ s
    simpa only [coarsenAndPair_realDyadicGrid n z hsr, U, V] using hh
  have hPairLog :
      2 * Real.logb 2 ((s : ℝ) + 1) ≤ 2 * L := by
    have hh := precisionLog_succ_le s r hsr
    dsimp only [L]
    linarith only [hh]
  have hKLog :
      2 * Real.logb 2 ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * Real.logb 2 B := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hB
    linarith only [hmono]
  have hRaw :
      (advisedPrecisionComplexityNat n A z s σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            n n hn hn A z z r s σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A z r σ : ℝ) +
          coeff * L +
          (2 * |cG| + |cC| + (cSwap : ℝ) + cChain + cPair) +
          2 * Real.logb 2 B := by
    dsimp only [coeff]
    linarith only [hGCoarse, hCAdv, hSwapR, hChainR,
      hPairR, hPairLog, hKLog, hGFine]
  have hCoeff : coeff ≤ c := by
    dsimp [c]
    have hs : (0 : ℝ) ≤ (cSwap : ℝ) := Nat.cast_nonneg _
    linarith [hs, abs_nonneg cChain, abs_nonneg cPair]
  have hConst :
      2 * |cG| + |cC| + (cSwap : ℝ) + cChain + cPair ≤ c := by
    dsimp [c, coeff]
    linarith [le_abs_self cChain, le_abs_self cPair]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  dsimp only [L] at hRaw hCoeffScaled
  linarith only [hRaw, hConst, hCoeffScaled]

end Kolmogorov.PointToSet
