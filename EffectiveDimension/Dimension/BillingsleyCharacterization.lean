/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyTheorem
import EffectiveDimension.Dimension.BillingsleyCapitalSemicomputable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators

noncomputable section

/-- The reciprocal one-letter Billingsley factor is the base-two
exponential of the one-letter information contribution.
Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyLetterFactor_inv_eq_two_rpow_information
    {k : ℕ} (π : BillingsleyProbability k) (s : ℚ) (a : Fin k) :
    (billingsleyLetterFactor π s a)⁻¹ =
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * billingsleyInformation π [a]) := by
  have hbase :
      (2 : ℝ) ^ Real.logb 2 (π.weight a) = π.weight a :=
    Real.rpow_logb (by norm_num) (by norm_num) (π.positive a)
  have hreal :
      (π.weight a ^ (s : ℝ))⁻¹ =
        (2 : ℝ) ^ ((s : ℝ) * (-Real.logb 2 (π.weight a))) := by
    calc
      (π.weight a ^ (s : ℝ))⁻¹ =
          (((2 : ℝ) ^ Real.logb 2 (π.weight a)) ^ (s : ℝ))⁻¹ := by
            rw [hbase]
      _ = ((2 : ℝ) ^
            (Real.logb 2 (π.weight a) * (s : ℝ)))⁻¹ := by
            rw [Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^
            (-(Real.logb 2 (π.weight a) * (s : ℝ))) := by
            rw [← Real.rpow_neg (by norm_num)]
      _ = (2 : ℝ) ^
            ((s : ℝ) * (-Real.logb 2 (π.weight a))) := by
            congr 1
            ring
  calc
    (billingsleyLetterFactor π s a)⁻¹ =
        (ENNReal.ofReal (π.weight a ^ (s : ℝ)))⁻¹ := rfl
    _ = ENNReal.ofReal ((π.weight a ^ (s : ℝ))⁻¹) := by
          rw [← ENNReal.ofReal_inv_of_pos
            (Real.rpow_pos_of_pos (π.positive a) _)]
    _ = ENNReal.ofReal
          ((2 : ℝ) ^ ((s : ℝ) * (-Real.logb 2 (π.weight a)))) := by
          rw [hreal]
    _ = (2 : ℝ≥0∞) ^
          ((s : ℝ) * billingsleyInformation π [a]) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
          simp [billingsleyInformation, billingsleyCylinderWeight]

/-- The reciprocal product of the one-letter factors is exactly
the exponential of the Billingsley information of the word.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityScale_eq_two_rpow_information
    {k : ℕ} (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) :
    billingsleyComplexityScale π s w =
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * billingsleyInformation π w) := by
  induction w with
  | nil =>
      simp [billingsleyComplexityScale, billingsleyInformation,
        billingsleyCylinderWeight]
  | cons a w ih =>
      calc
        billingsleyComplexityScale π s (a :: w) =
            billingsleyComplexityScale π s [a] *
              billingsleyComplexityScale π s w := by
                simpa using billingsleyComplexityScale_append π s [a] w
        _ = (2 : ℝ≥0∞) ^
              ((s : ℝ) * billingsleyInformation π [a]) *
            (2 : ℝ≥0∞) ^
              ((s : ℝ) * billingsleyInformation π w) := by
                simp only [billingsleyComplexityScale,
                  List.map_singleton, List.prod_singleton]
                rw [billingsleyLetterFactor_inv_eq_two_rpow_information
                  π s a, ← ih]
                rfl
        _ = (2 : ℝ≥0∞) ^
              ((s : ℝ) * billingsleyInformation π [a] +
                (s : ℝ) * billingsleyInformation π w) := by
                rw [← ENNReal.rpow_add _ _
                  (by norm_num) (by norm_num)]
        _ = (2 : ℝ≥0∞) ^
              ((s : ℝ) * billingsleyInformation π (a :: w)) := by
                have hinfo :
                    billingsleyInformation π (a :: w) =
                      billingsleyInformation π [a] +
                        billingsleyInformation π w := by
                  simpa using billingsleyInformation_append π [a] w
                rw [hinfo]
                congr 1
                ring

/-- A computable Billingsley probability supplies the constructive
complexity-capital family used in Lutz–Mayordomo (2008), Theorem 4.1.
The witness is the weighted oracle prefix-mass capital. -/
theorem billingsleyComplexityCapitalFamily_of_computable
    {k : ℕ} (π : BillingsleyProbability k) (A : Set ℕ)
    (hπ : BillingsleyProbabilityComputableIn A π) :
    BillingsleyComplexityCapitalFamily π A := by
  intro s hs
  refine ⟨billingsleyComplexityCapital π s A,
    billingsleyComplexityCapital_isSupergale π s A hs,
    billingsleyComplexityCapital_lowerSemicomputable π s hs A hπ,
    ?_⟩
  intro w
  have hscaled := billingsleyComplexityCapital_scaled_lower π s A w
  rw [billingsleyComplexityScale_eq_two_rpow_information π s w] at hscaled
  have hpowK :
      (2 : ℝ≥0∞) ^ (-(kAryWordComplexity k A w : ℝ)) =
        (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
  have hcombine :
      (2 : ℝ≥0∞) ^
          ((s : ℝ) * billingsleyInformation π w) *
        (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w =
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * billingsleyInformation π w -
          (kAryWordComplexity k A w : ℝ)) := by
    calc
      _ = (2 : ℝ≥0∞) ^
            ((s : ℝ) * billingsleyInformation π w) *
          (2 : ℝ≥0∞) ^
            (-(kAryWordComplexity k A w : ℝ)) := by
              rw [hpowK]
      _ = (2 : ℝ≥0∞) ^
            ((s : ℝ) * billingsleyInformation π w +
              (-(kAryWordComplexity k A w : ℝ))) := by
              rw [← ENNReal.rpow_add _ _
                (by norm_num) (by norm_num)]
      _ = (2 : ℝ≥0∞) ^
            ((s : ℝ) * billingsleyInformation π w -
              (kAryWordComplexity k A w : ℝ)) := by
              congr 1
  rw [← hcombine]
  exact hscaled

/-- A computable Billingsley probability gives the ordinary
dimension upper bound by lower information complexity rate.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyDimension_le_lowerRate
    {k : ℕ} (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hπ : BillingsleyProbabilityComputableIn A π) :
    billingsleyDimension π A T ≤
      billingsleyLowerComplexityRate π A T :=
  billingsleyDimension_le_lowerRate_of_capital π hk A T
    (billingsleyComplexityCapitalFamily_of_computable π A hπ)

/-- A computable Billingsley probability gives the strong
dimension upper bound by upper information complexity rate.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyStrongDimension_le_upperRate
    {k : ℕ} (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hπ : BillingsleyProbabilityComputableIn A π) :
    billingsleyStrongDimension π A T ≤
      billingsleyUpperComplexityRate π A T :=
  billingsleyStrongDimension_le_upperRate_of_capital π hk A T
    (billingsleyComplexityCapitalFamily_of_computable π A hπ)

end

end Kolmogorov.PointToSet
