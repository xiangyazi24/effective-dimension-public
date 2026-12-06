/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Restrict

namespace Kolmogorov.PointToSet

open MeasureTheory

/-- There is no unit direction in ambient dimension zero. -/
theorem euclidean_zero_unitSphere :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h : x = 0 := by
    ext j
    exact Fin.elim0 j
  simp [h] at hx

/-- Any almost-everywhere conclusion on the dimension-zero unit sphere
is vacuous, for any ambient measure. -/
theorem euclidean_ae_zero_unitSphere {P : EuclideanSpace ℝ (Fin 0) → Prop}
    (μ : Measure (EuclideanSpace ℝ (Fin 0))) :
    ∀ᵐ x ∂μ.restrict (Metric.sphere 0 1), P x := by
  rw [euclidean_zero_unitSphere, Measure.restrict_empty]
  simp

end Kolmogorov.PointToSet
