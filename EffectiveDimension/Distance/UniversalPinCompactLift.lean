/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedPreimageCodesExist
import EffectiveDimension.Distance.UniversalPinBounds

/-! # Lifting effective distances to the weak universal-pin conclusion
Fiedler–Stull, arXiv:2408.00889v2, Theorem 40 and Corollary 41. -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- A witness in an effectively compact subpiece gives a classical
lower bound in the original target. This is the point-to-set step
of Fiedler–Stull, arXiv:2408.00889v2, Theorem 40. -/
theorem effectivePinnedDistance_le_dimH_of_compactPiece
    (A : Set ℕ) (x y : PlanePoint) (E Y : Set PlanePoint)
    (hE : EffectivelyCompactIn 2 A E) (hEY : E ⊆ Y) (hy : y ∈ E) :
    (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 ≤
        dimH (pinnedDistanceSet x Y) := by
  calc
    _ ≤ dimH (pinnedDistanceSet x E) := by
      rw [pinnedDistanceSet_pointToSet A x E hE]
      apply le_iSup_of_le y
      exact le_iSup_of_le
        (f := fun _ : y ∈ E => (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1)
        hy le_rfl
    _ ≤ dimH (pinnedDistanceSet x Y) := by
      apply dimH_mono
      exact Set.image_mono hEY

/-- Compact-piece effective witnesses at all positive subcritical
exponents imply weak universality for the target. The oracle, pin,
point and compact piece can each depend on the exponent. This
isolates the classical lift in Fiedler–Stull, arXiv:2408.00889v2,
Theorem 40 and Corollary 41. -/
theorem iSup_dimH_pinnedDistanceSet_eq_of_compactPiece_witnesses
    (X Y : Set PlanePoint)
    (h : ∀ a : ℝ≥0∞, 0 < a → a < min (dimH Y) 1 →
      ∃ x ∈ X, ∃ (E : Set PlanePoint) (A : Set ℕ) (y : PlanePoint),
        E ⊆ Y ∧ EffectivelyCompactIn 2 A E ∧ y ∈ E ∧
        a ≤ (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1) :
    (⨆ x ∈ X, dimH (pinnedDistanceSet x Y)) = min (dimH Y) 1 := by
  apply iSup_dimH_pinnedDistanceSet_eq_of_exponents X Y
  intro a ha
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨x,hx,E,A,y,hEY,hE,hy,hK⟩ := h b (bot_le.trans_lt hab) hb
  exact ⟨x,hx,hab.trans_le (hK.trans
    (effectivePinnedDistance_le_dimH_of_compactPiece A x y E Y hE hEY hy))⟩

end Kolmogorov.PointToSet
