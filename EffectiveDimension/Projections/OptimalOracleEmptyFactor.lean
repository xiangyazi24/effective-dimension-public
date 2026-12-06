/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-! # The empty-factor obstruction to optimal oracle equivalence

Stull, arXiv:2101.11152v2, Lemma 21, with its printed empty-factor allowance.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- For the literal printed hypotheses, take the first factor empty and the
second factor a singleton in the Euclidean line. The singleton admits an
optimal Hausdorff oracle, but the product does not. -/
theorem optimalHausdorffOracle_product_empty_factor_counterexample :
    ∃ F G : Set (EuclideanSpace ℝ (Fin 1)),
      dimH F = metricPackingDimension F ∧
      (∃ A, OptimalHausdorffOracle (euclideanPresentation 1) G A) ∧
      ¬(∃ A, OptimalHausdorffOracle (euclideanPresentation (1 + 1))
        {z | ∃ x ∈ F, ∃ y ∈ G, euclideanAppend x y = z} A) := by
  let X := EuclideanSpace ℝ (Fin 1)
  let P := euclideanPresentation 1
  let x : X := 0
  have hP₁ : metricPackingDimension (∅ : Set X) = 0 := by
    apply le_antisymm _ zero_le
    exact (packingLeSupPointDimension P ∅ ∅).trans (by simp)
  have hP₂ : metricPackingDimension ({x} : Set X) = 0 := by
    apply le_antisymm _ zero_le
    apply (packingLeSupPointDimension P {x} (pointOracle x)).trans
    refine iSup₂_le fun y hy ↦ ?_
    have hy' : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact (pointOracle_staticPointDimensions_upper_zero x).le
  refine ⟨∅, {x}, (dimH_empty : dimH (∅ : Set X) = 0).trans hP₁.symm, ?_, ?_⟩
  · exact exists_optimalHausdorffOracle_euclidean_of_dimH_eq_packing 1 {x}
      ⟨x, by simp⟩ ((dimH_singleton x).trans hP₂.symm)
  · rintro ⟨A,hA⟩
    have hempty : ({z | ∃ a ∈ (∅ : Set X), ∃ y ∈ ({x} : Set X), euclideanAppend a y = z} :
        Set (EuclideanSpace ℝ (Fin (1 + 1)))) = ∅ := by
      ext z
      simp
    rw [hempty] at hA
    exact not_optimalHausdorffOracle_empty _ _ hA

end Kolmogorov.PointToSet
