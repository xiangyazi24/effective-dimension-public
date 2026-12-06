/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullProjectionTheorems
import EffectiveDimension.Projections.LutzStullLine
import EffectiveDimension.Projections.ZeroDimensionalSphere

/-! # Lutz–Stull projections of arbitrary subsets of Euclidean space -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

/-- Lutz–Stull, Theorem 1.2: for any set whose Hausdorff and packing
dimensions agree, almost every scalar projection has the expected
Hausdorff dimension. No regularity assumption on the set is used. -/
theorem lutzStullTheorem12 (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (hEq : dimH E = metricPackingDimension E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1),
      dimH (lutzStullProjection e '' E) = min (dimH E) 1 := by
  rcases d with _ | d
  · exact euclidean_ae_zero_unitSphere _
  rcases d with _ | n
  · have h : ∀ᵐ e ∂(Measure.hausdorffMeasure ((1-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.sphere 0 1),
        e ∈ Metric.sphere 0 1 :=
      self_mem_ae_restrict isClosed_sphere.measurableSet
    filter_upwards [h] with e he
    have hn : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
    exact (lutzStull_line_scalar_dimensions e hn E).1
  have hDim : n + 1 + 1 = 2+n := by omega
  revert E
  rw [hDim]
  intro E hEq
  have hn : (2+n)-1 = n+1 := by omega
  rw [hn]
  exact lutzStull_projection_dimH_ae_of_two_le n E hEq

/-- Lutz–Stull, Theorem 1.3: the packing dimension of almost every
scalar projection is at least the truncated Hausdorff dimension of
the source. The source is arbitrary. -/
theorem lutzStullTheorem13 (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.sphere 0 1),
      min (dimH E) 1 ≤ metricPackingDimension (lutzStullProjection e '' E) := by
  rcases d with _ | d
  · exact euclidean_ae_zero_unitSphere _
  rcases d with _ | n
  · have h : ∀ᵐ e ∂(Measure.hausdorffMeasure ((1-1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.sphere 0 1),
        e ∈ Metric.sphere 0 1 :=
      self_mem_ae_restrict isClosed_sphere.measurableSet
    filter_upwards [h] with e he
    have hn : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
    exact (lutzStull_line_scalar_dimensions e hn E).2
  have hDim : n + 1 + 1 = 2+n := by omega
  revert E
  rw [hDim]
  intro E
  have hn : (2+n)-1 = n+1 := by omega
  rw [hn]
  exact lutzStull_projection_dimP_ae_of_two_le n E

end Kolmogorov.PointToSet
