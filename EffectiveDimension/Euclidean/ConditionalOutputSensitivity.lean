/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import EffectiveDimension.Euclidean.PrecisionOutputSensitivity

/-!
# Precision sensitivity of max-over-condition conditional precision complexity

For the two-scale conditional precision complexity `K_{t,s}(x | y)` (maximum over rational
condition centres within `2^{-s}` of `y`, minimum over rational output centres within `2^{-t}`
of `x`):

* shrinking the condition ball (raising `s`) can only decrease the value;
* raising the output precision from `t` to `t + h` costs at most `m * h` bits plus a term
  logarithmic in `t + h`.

The second statement lifts the fixed-condition output sensitivity estimate through the
supremum over admissible conditions, and bounds the complexity of the precision header
`Nat.pair t h` logarithmically.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, Section 4 and Lemma A.5; Lutz–Stull (2020), Lemma 2.6(ii).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- Shrinking the condition ball (finer condition precision) can only decrease K_{t,s}(x|y). -/
theorem conditionalPrecisionComplexityNat_condition_antitone_general
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (t s s' : ℕ) (hs : s ≤ s') :
    conditionalPrecisionComplexityNat m n hm hn A x y t s' ≤
      conditionalPrecisionComplexityNat m n hm hn A x y t s := by
  unfold conditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_
    (conditionalPrecisionComplexity_finite m n hm hn A x y t s)
  have hrad : dyadicRadius s' ≤ dyadicRadius s := dyadicRadius_antitone hs
  unfold conditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j (le_iSup_of_le (lt_of_lt_of_le hj hrad) le_rfl)

/-- Every admissible condition gives a fixed-condition value at most the
max-over-conditions value. -/
private theorem fixedConditionPrecisionComplexityNat_le_conditional
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (t s j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s) :
    fixedConditionPrecisionComplexityNat m A x t (natBits (euclideanCanonicalIndex n j)) ≤
      conditionalPrecisionComplexityNat m n hm hn A x y t s := by
  have hle : fixedConditionPrecisionComplexity m A x t (natBits (euclideanCanonicalIndex n j)) ≤
      conditionalPrecisionComplexity m n hm hn A x y t s := by
    rw [conditionalPrecisionComplexity_eq_iSup_perCondition]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  unfold fixedConditionPrecisionComplexityNat conditionalPrecisionComplexityNat
  exact ENat.toNat_le_toNat hle (conditionalPrecisionComplexity_finite m n hm hn A x y t s)

/-- The precision header `Nat.pair t h` has logarithmic complexity in `t + h`. -/
private theorem oracleNatComplexity_pair_log_bound (A : Set ℕ) :
    ∃ C : ℝ, ∀ t h : ℕ,
      (oracleNatComplexity A (Nat.pair t h) : ℝ) ≤
        4 * Real.logb 2 ((t : ℝ) + h + 2) + C := by
  obtain ⟨C, hC⟩ := oracleNatComplexity_log_bound A
  refine ⟨C, fun t h => ?_⟩
  have hs : Nat.pair t h + 1 ≤ (t + h + 2) ^ 2 := by
    have hp := Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq t h)
    exact hp.trans (Nat.pow_le_pow_left (by omega) _)
  have hs' : (Nat.pair t h : ℝ) + 1 ≤ ((t : ℝ) + h + 2) ^ 2 := by exact_mod_cast hs
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (Nat.pair t h : ℝ) + 1 by positivity) hs'
  rw [Real.logb_pow] at hl
  norm_num at hl
  linarith [hC (Nat.pair t h)]

/-- Raising the output precision by h costs at most m·h bits plus a logarithmic term. -/
theorem conditionalPrecisionComplexityNat_output_sensitivity
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (t s h : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn A x y (t + h) s : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y t s : ℝ) + (m : ℝ) * h +
          C * Real.logb 2 ((t : ℝ) + h + 2) + C := by
  obtain ⟨C₁, hC₁⟩ := fixedConditionPrecisionComplexity_output_sensitivity m A
  obtain ⟨C₂, hC₂⟩ := oracleNatComplexity_pair_log_bound A
  refine ⟨6 + |C₁ + C₂|, by positivity, fun x y t s h => ?_⟩
  set L : ℝ := Real.logb 2 ((t : ℝ) + h + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
    positivity
  have hlogh : Real.logb 2 ((h : ℝ) + 1) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)])
  set K := conditionalPrecisionComplexityNat m n hm hn A x y t s with hK
  set E : ℝ := (K : ℝ) + (m : ℝ) * h + (6 + |C₁ + C₂|) * L + (6 + |C₁ + C₂|) with hE
  -- Every admissible condition gives a fixed-condition value at precision `t + h` below `E`.
  have hj (j : ℕ) (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s) :
      (fixedConditionPrecisionComplexityNat m A x (t + h)
        (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤ E := by
    have h1 := (hC₁ x t h (natBits (euclideanCanonicalIndex n j))).2
    have h2 : (fixedConditionPrecisionComplexityNat m A x t
        (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤ K := by
      exact_mod_cast fixedConditionPrecisionComplexityNat_le_conditional m n hm hn A x y t s j hj
    have h3 := hC₂ t h
    rw [← hL] at h3
    have habs : C₁ + C₂ ≤ |C₁ + C₂| := le_abs_self _
    have hprod : 0 ≤ |C₁ + C₂| * (L - 1) :=
      mul_nonneg (abs_nonneg _) (by linarith)
    rw [hE]
    nlinarith [abs_nonneg (C₁ + C₂)]
  have hE0 : 0 ≤ E := by
    have := hj (euclideanPointIndex y s) (euclideanPointIndex_spec y s)
    exact le_trans (Nat.cast_nonneg _) this
  -- Hence the supremum, and its natural value, is at most `⌊E⌋₊`.
  have hsup : conditionalPrecisionComplexity m n hm hn A x y (t + h) s ≤ (⌊E⌋₊ : ENat) := by
    rw [conditionalPrecisionComplexity_eq_iSup_perCondition]
    refine iSup_le fun j => iSup_le fun hjj => ?_
    rw [← fixedConditionPrecisionComplexityNat_coe]
    exact_mod_cast Nat.le_floor (hj j hjj)
  have hnat : conditionalPrecisionComplexityNat m n hm hn A x y (t + h) s ≤ ⌊E⌋₊ := by
    unfold conditionalPrecisionComplexityNat
    have := ENat.toNat_le_toNat hsup (ENat.natCast_ne_top _)
    simpa using this
  have hreal : (conditionalPrecisionComplexityNat m n hm hn A x y (t + h) s : ℝ) ≤ ⌊E⌋₊ := by
    exact_mod_cast hnat
  exact hreal.trans (Nat.floor_le hE0)

end Kolmogorov.PointToSet
