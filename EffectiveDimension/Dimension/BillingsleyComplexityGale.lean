/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyGale
import EffectiveDimension.Dimension.RelativeKaryComplexityGale
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Billingsley complexity capital

The oracle prefix mass is rescaled by the reciprocal product of the
one-letter Billingsley factors. The tree-semimeasure inequality then
becomes the weighted Billingsley supergale inequality.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3 and Theorem 4.1.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Topology BigOperators

noncomputable section

/-- The reciprocal product of the one-letter Billingsley scale factors.
For a word w this is the product-cylinder factor π(w)^(-s).
Lutz–Mayordomo (2008), Section 3. -/
def billingsleyComplexityScale {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) :
    List (Fin k) → ℝ≥0∞
  | w => (w.map fun a => (billingsleyLetterFactor π s a)⁻¹).prod

/-- The Billingsley-weighted oracle prefix-mass capital.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.1. -/
def billingsleyComplexityCapital {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ) :
    List (Fin k) → ℝ≥0∞ :=
  fun w => billingsleyComplexityScale π s w *
    kAryOraclePrefixMass k A w

/-- Each one-letter Billingsley factor is positive.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyLetterFactor_pos {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (a : Fin k) :
    0 < billingsleyLetterFactor π s a := by
  unfold billingsleyLetterFactor
  exact ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (π.positive a) _)

/-- Each one-letter Billingsley factor is finite.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyLetterFactor_ne_top {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (a : Fin k) :
    billingsleyLetterFactor π s a ≠ ⊤ := by
  unfold billingsleyLetterFactor
  exact ENNReal.ofReal_ne_top

/-- The reciprocal one-letter factor is finite.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyLetterFactor_inv_ne_top {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (a : Fin k) :
    (billingsleyLetterFactor π s a)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr
    (billingsleyLetterFactor_pos π s a).ne'

/-- The weighted scale multiplies under word concatenation.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityScale_append {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (u v : List (Fin k)) :
    billingsleyComplexityScale π s (u ++ v) =
      billingsleyComplexityScale π s u *
        billingsleyComplexityScale π s v := by
  simp [billingsleyComplexityScale, List.map_append, List.prod_append]

/-- Appending a letter and multiplying by its Billingsley factor
cancels the corresponding reciprocal scale factor.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityScale_step {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) (a : Fin k) :
    billingsleyComplexityScale π s (w ++ [a]) *
        billingsleyLetterFactor π s a =
      billingsleyComplexityScale π s w := by
  rw [billingsleyComplexityScale_append]
  simp only [billingsleyComplexityScale, List.map_singleton,
    List.prod_singleton]
  rw [mul_assoc,
    ENNReal.inv_mul_cancel
      (billingsleyLetterFactor_pos π s a).ne'
      (billingsleyLetterFactor_ne_top π s a), mul_one]

/-- The weighted scale is finite at every finite word.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityScale_ne_top {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) :
    billingsleyComplexityScale π s w ≠ ⊤ := by
  induction w with
  | nil =>
      simp [billingsleyComplexityScale]
  | cons a w ih =>
      simp only [billingsleyComplexityScale, List.map_cons,
        List.prod_cons]
      exact ENNReal.mul_ne_top
        (billingsleyLetterFactor_inv_ne_top π s a) ih

/-- The weighted complexity capital is finite at every word.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityCapital_ne_top {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ)
    (w : List (Fin k)) :
    billingsleyComplexityCapital π s A w ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · exact billingsleyComplexityScale_ne_top π s w
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (kAryOraclePrefixMass_le_one k A w)

/-- At the empty word the weighted complexity capital is the
ordinary oracle prefix mass, hence is finite.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityCapital_root_ne_top {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ) :
    billingsleyComplexityCapital π s A [] ≠ ⊤ := by
  have hroot :
      billingsleyComplexityCapital π s A [] =
        kAryOraclePrefixMass k A [] := by
    simp [billingsleyComplexityCapital, billingsleyComplexityScale]
  rw [hroot]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (kAryOraclePrefixMass_root_le_one k A)

/-- The weighted oracle prefix-mass capital is a Billingsley
s-supergale whenever s is nonnegative.
The proof is the tree-semimeasure inequality after cancellation
of the one-letter scale factors.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityCapital_isSupergale {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ)
    (hs : 0 ≤ s) :
    BillingsleyIsSupergale π s
      (billingsleyComplexityCapital π s A) := by
  refine ⟨hs, lt_top_iff_ne_top.mpr (billingsleyComplexityCapital_root_ne_top π s A), ?_⟩
  intro w
  have hchildren := kAryOraclePrefixMass_children_le k A w
  calc
    (∑ a : Fin k,
        billingsleyComplexityCapital π s A (w ++ [a]) *
          billingsleyLetterFactor π s a) =
        ∑ a : Fin k,
          billingsleyComplexityScale π s (w ++ [a]) *
            (kAryOraclePrefixMass k A (w ++ [a]) *
              billingsleyLetterFactor π s a) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp [billingsleyComplexityCapital, mul_assoc]
    _ = ∑ a : Fin k,
          billingsleyComplexityScale π s w *
            kAryOraclePrefixMass k A (w ++ [a]) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [mul_comm (kAryOraclePrefixMass k A (w ++ [a])), ← mul_assoc,
            billingsleyComplexityScale_step π s w a]
    _ = billingsleyComplexityScale π s w *
          (∑ a : Fin k, kAryOraclePrefixMass k A (w ++ [a])) := by
          rw [Finset.mul_sum]
    _ ≤ billingsleyComplexityScale π s w *
          kAryOraclePrefixMass k A w :=
        mul_le_mul' le_rfl hchildren
    _ = billingsleyComplexityCapital π s A w := rfl

/-- The weighted capital dominates its scale multiplied by the
usual oracle complexity weight. This is the direct consequence of
the prefix-mass complexity lower bound.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityCapital_scaled_lower {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ)
    (w : List (Fin k)) :
    billingsleyComplexityScale π s w *
        (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w ≤
      billingsleyComplexityCapital π s A w := by
  unfold billingsleyComplexityCapital
  exact mul_le_mul'
    le_rfl (kAryOraclePrefixMass_complexity_lower k A w)

end

end Kolmogorov.PointToSet
