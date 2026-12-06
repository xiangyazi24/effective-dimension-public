/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanExistence

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Even a compact planar set with a finite nonzero t-Frostman measure
can itself have infinite t-dimensional Hausdorff measure. A closed ball
witnesses the distinction relevant to the compact-selection step. -/
theorem closedBall_frostman_and_hausdorff_top {t : ℝ≥0}
    (ht : 0 < t) (ht₂ : (t : ℝ≥0∞) < 2) :
    FrostmanMeasureExists (Metric.closedBall (0 : PlanePoint) 1) t ∧
      Measure.hausdorffMeasure (t : ℝ) (Metric.closedBall (0 : PlanePoint) 1) = ⊤ := by
  let K := Metric.closedBall (0 : PlanePoint) 1
  have hdim : dimH K = 2 := by
    have hi : (interior K).Nonempty := by
      refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
      exact Metric.closedBall_mem_nhds (0 : PlanePoint) (by norm_num)
    simpa [PlanePoint] using Real.dimH_of_nonempty_interior hi
  have hs : (t : ℝ≥0∞) < dimH K := by rwa [hdim]
  exact ⟨frostmanLemma K (isCompact_closedBall _ _) t ht hs,
    hausdorffMeasure_of_lt_dimH hs⟩

end Kolmogorov.PointToSet
