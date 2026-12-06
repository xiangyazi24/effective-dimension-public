/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SpherePointDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Coordinate reindexing and almost-everywhere direction bounds -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- The ambient Hausdorff surface measure on the unit sphere is invariant
under a linear isometry equivalence. Lutz–Stull, Section 4.1, all
coordinate-deletion pairs. This does not assume oracle invariance. -/
theorem euclidean_sphere_ae_comp
    (n : ℕ) (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → Prop)
    (h : ∀ᵐ e ∂(Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1), p e) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1), p (f e) := by
  rw [ae_iff, Measure.restrict_apply' isClosed_sphere.measurableSet] at h ⊢
  have heq : {x | ¬ p (f x)} ∩ Metric.sphere 0 1 =
      f ⁻¹' ({y | ¬ p y} ∩ Metric.sphere 0 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Metric.mem_sphere, dist_zero_right, f.norm_map]
  rw [heq]
  simpa using f.toIsometryEquiv.hausdorffMeasure_preimage ((n-1 : ℕ) : ℝ)
    ({y | ¬ p y} ∩ Metric.sphere 0 1) |>.trans h

/-- For one fixed base oracle, almost every direction and every one
of its finitely many coordinate permutations have full lower point
dimension. Lutz–Stull, Section 4.1, quantifying over deleted pairs. -/
theorem euclidean_ae_sphere_permuted_lowerPointDimension (n : ℕ) (A : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1),
      ∀ π : Equiv.Perm (Fin n),
        ((n-1 : ℕ) : ℝ≥0∞) ≤
          (staticPointDimensions (euclideanPresentation n) A
            (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e)).1 := by
  classical
  rw [ae_all_iff]
  intro π
  refine euclidean_sphere_ae_comp n (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π)
    (fun e => ((n-1 : ℕ) : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation n) A e).1) ?_
  simpa only [NNReal.coe_natCast] using euclidean_ae_sphere_lowerPointDimension n A

end Kolmogorov.PointToSet
