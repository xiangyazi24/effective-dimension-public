/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedPreimageCodesExist

/-!
# Fiedler–Stull (arXiv:2309.11701), Observation 12

If `E ⊆ ℝ²` is compact and effectively compact relative to `A`, then for every pin
`x ∈ ℝ²` the pinned distance set `Δ_x E` is effectively compact relative to the join of
`A` with the point oracle of `x`.

The proof is the composition of the transfer of effective compactness along the pinned
norm map (`EffectivelyCompactIn.pinnedNormImage_of_preimageCodes`) with the supply of
preimage cover codes in the joined oracle (`pinnedPreimageCoverCodes_exists`). The distance
set is viewed as a subset of one-dimensional Euclidean space through `euclideanOne`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- **Fiedler–Stull (arXiv:2309.11701), Observation 12.** If `E` is effectively compact
relative to `A` (this includes compactness), then for every `x`, the pinned distance set
`Δ_x E`, as a subset of `ℝ¹`, is effectively compact relative to `(A, x)`. -/
theorem fiedlerStull2309_observation12 (A : Set ℕ) (E : Set PlanePoint)
    (hE : EffectivelyCompactIn 2 A E) (x : PlanePoint) :
    EffectivelyCompactIn 1 (oracleJoin A (pointOracle x))
      (euclideanOne '' pinnedDistanceSet x E) := by
  rw [← pinnedNormImage_eq_euclideanOne_image]
  rcases pinnedPreimageCoverCodes_exists A x with ⟨hpre⟩
  exact hE.pinnedNormImage_of_preimageCodes x hpre

end

end Kolmogorov.PointToSet
