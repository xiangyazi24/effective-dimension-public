/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionSetScaleEstimates
import EffectiveDimension.Projections.LutzStullPointwise

/-! # Lutz–Stull projection theorems in ambient dimension at least two -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

/-- Lutz–Stull, Theorem 1.2, scalar projection for arbitrary sets
in Euclidean dimension at least two. -/
theorem lutzStull_projection_dimH_ae_of_two_le (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n))))
    (h : dimH E = metricPackingDimension E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 :=
  projectionSet_ae_hausdorff_of_scale_estimate n
    (@lutzStull_projection_precision_lower n) E h

/-- Lutz–Stull, Theorem 1.3, scalar projection for arbitrary sets
in Euclidean dimension at least two. -/
theorem lutzStull_projection_dimP_ae_of_two_le (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n)))) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      min (dimH E) 1 ≤ metricPackingDimension ((fun z => inner ℝ e z) '' E) :=
  projectionSet_ae_packing_of_scale_estimate n
    (@lutzStull_projection_precision_lower n) E

end Kolmogorov.PointToSet
