/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem36
import EffectiveDimension.Distance.FiedlerStullPinnedPackingSqrtTwo

/-!
# Fiedler–Stull (arXiv:2309.11701), Theorem 4

The pointwise bound of Theorem 36 is minimized at `D = √2`. The Frostman
reduction in §5.2 gives a pin in the original analytic set at which the pinned
distance set has packing dimension at least this minimum.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Theorem 36's packing bound is minimized at `D = √2`. -/
private theorem fiedlerStull_theorem36_bound_ge {D : ℝ} (hD : 0 < D) :
    (12 - Real.sqrt 2) / (8 * Real.sqrt 2) ≤ (3 * D ^ 2 - D + 6) / (8 * D) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquot : (12 : ℝ) / Real.sqrt 2 = 6 * Real.sqrt 2 :=
    (div_eq_iff hs.ne').2 (by nlinarith only [hsq])
  have hconst : (12 - Real.sqrt 2) / (8 * Real.sqrt 2) = (6 * Real.sqrt 2 - 1) / 8 := by
    rw [mul_comm (8 : ℝ), ← div_div, sub_div, hquot, div_self hs.ne']
  rw [hconst, le_div_iff₀ (by positivity)]
  nlinarith only [hsq, sq_nonneg (D - Real.sqrt 2)]

/-- **Fiedler–Stull (arXiv:2309.11701), Theorem 4.** If `E ⊆ ℝ²` is analytic
with `dim_H E > 1`, some `x ∈ E` has `dim_P(Δ_x E) ≥ (12 - √2)/(8√2)`. -/
theorem fiedlerStullTheorem4 (E : Set PlanePoint) (hE : AnalyticSet E) (hE1 : 1 < dimH E) :
    ∃ x ∈ E, ENNReal.ofReal ((12 - Real.sqrt 2) / (8 * Real.sqrt 2)) ≤
      metricPackingDimension (pinnedDistanceSet x E) := by
  refine fiedlerStull_exists_pinnedPacking_ge_of_pointwise ?_ E hE hE1
  intro A Z x y hxy hAZ hZ hc2 _ hC5 d D hd hdD hD2 hdimx hDimx hdimy hDimy
  exact (ENNReal.ofReal_le_ofReal (fiedlerStull_theorem36_bound_ge (D := D) (by linarith))).trans
    (fiedlerStullTheorem36 A Z x y hxy hAZ hZ hc2 hC5 hd hdD hD2 hdimx hDimx hdimy hDimy)

end

end Kolmogorov.PointToSet
