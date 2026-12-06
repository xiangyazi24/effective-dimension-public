/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedAngularRefinement
import EffectiveDimension.Distance.PinnedDistanceChordCoarse
import EffectiveDimension.Distance.PinnedDistanceChordDirectionCode
import EffectiveDimension.Distance.PinnedDistanceClippedProfile

namespace Kolmogorov.PointToSet

/-- The finite same-advice signed-chord inequality: the coarse-grid
chain and the conditional radial code use exactly the same finite
word and the same rational condition grid. -/
theorem pinnedDistanceSignedChordCoding_of_distinct
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    PinnedDistanceSignedChordCoding A x y := by
  obtain ⟨CC, hCC, hC⟩ := pinnedDistanceChordCoarseChain A y
  obtain ⟨CD, hCD, hD⟩ := pinnedDistanceChordDirectionFromFineGrid A x y hxy
  refine ⟨CC + CD, add_nonneg hCC hCD, ?_⟩
  intro w b s σ hwy heq hs hus hl hh
  have hc := hC w b s σ hs hh.le
  have hd := hD w b s σ hwy heq hs hus hl hh
  linarith only [hc, hd]

/-- Stull's eventual local distance reconstruction, including the cost
of its finite advice, follows from the mixed consequence of C5 and
distinctness.
The cap proof calls the native three-precision Lemma 12. -/
theorem pinnedDistanceIntervalReconstruction_of_conditions
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint)
    (h : PinnedConditions d A x y) :
    PinnedDistanceIntervalReconstruction A x y := by
  apply pinnedDistanceIntervalReconstruction_of_clippedCompetitors A x y
  apply pinnedDistanceClippedCompetitors_of_signedChordCoding A x y
  · exact pinnedConditionC5_mixed_lower h.radialDirection_unit h.2
  · exact pinnedDistanceSignedChordCoding_of_distinct A x y h.1.1

/-- The resulting eventual Theorem 22 half-distance statement at the
actual pinned Theorem 28 hypotheses, using C4 only at its native scale. -/
theorem pinnedDistanceTheorem22Conclusion_of_conditions
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint)
    (h : PinnedConditions d A x y) :
    PinnedDistanceTheorem22Conclusion A x y :=
  PinnedDistanceTheorem22Conclusion.of_interval_reconstruction h
    (pinnedDistanceIntervalReconstruction_of_conditions d A x y h)

end Kolmogorov.PointToSet
