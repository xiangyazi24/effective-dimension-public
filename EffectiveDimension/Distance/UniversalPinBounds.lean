/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedPointToSet

/-!
# Classical bounds and assembly for universal pins

The statements package the elementary upper bound and isolate the
selection input in Fiedler–Stull, arXiv:2408.00889v2, §1.1 and §6.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- The upper bound in Fiedler–Stull, arXiv:2408.00889v2, §1.1:
a pinned distance set has Hausdorff dimension at most that of the
target, and at most one. No measurability is needed. -/
theorem dimH_pinnedDistanceSet_le (x : PlanePoint) (Y : Set PlanePoint) :
    dimH (pinnedDistanceSet x Y) ≤ min (dimH Y) (1 : ℝ≥0∞) := by
  apply le_min
  · have h : LipschitzWith 1 (fun y : PlanePoint => dist x y) := by
      simpa using
        (lipschitzWith_iff_dist_le_mul.2 fun y z : PlanePoint => by
          simpa [Real.dist_eq, dist_comm x y, dist_comm x z] using abs_dist_sub_le y z x :
          LipschitzWith 1 (fun y : PlanePoint => dist x y))
    exact h.dimH_image_le Y
  · calc
      dimH (pinnedDistanceSet x Y) ≤ dimH (Set.univ : Set ℝ) :=
        dimH_mono (Set.subset_univ _)
      _ = 1 := Real.dimH_univ

/-- The supremum assembly in Fiedler–Stull, arXiv:2408.00889v2,
Theorem 4 and Corollary 5: strict subcritical bounds may use a
different pin at every exponent. -/
theorem iSup_dimH_pinnedDistanceSet_eq_of_exponents (X Y : Set PlanePoint)
    (h : ∀ a : ℝ≥0∞, a < min (dimH Y) 1 →
      ∃ x ∈ X, a < dimH (pinnedDistanceSet x Y)) :
    (⨆ x ∈ X, dimH (pinnedDistanceSet x Y)) = min (dimH Y) 1 := by
  apply le_antisymm
  · exact iSup_le fun x => iSup_le fun _ => dimH_pinnedDistanceSet_le x Y
  · apply le_of_not_gt
    intro ha
    obtain ⟨x, hx, hlt⟩ := h _ ha
    exact (not_lt_of_ge (le_iSup_of_le x (le_iSup_of_le (f := fun _ : x ∈ X => dimH (pinnedDistanceSet x Y)) hx le_rfl))) hlt

end Kolmogorov.PointToSet
