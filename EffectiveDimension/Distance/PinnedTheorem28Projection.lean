/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapOuterProjection
import EffectiveDimension.Distance.PinnedDistanceIntervalRows
import EffectiveDimension.Distance.PinnedTheorem28DistanceCondition

namespace Kolmogorov.PointToSet
open scoped ENNReal

/-- The pointwise Theorem 28 cap certificate from the pinned conditions,
with only the native uniform projection row as a separate geometric input. -/
theorem pinned28CapCertificate_of_projection
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) (h13 : StullProjectionUniform A x) :
    Pinned28CapCertificate d A x y :=
  pinned28CapCertificate_of_outerSeparation d A x y hd h
    (pinned28CapOuterSeparation_of_projection d A x y hd h h13)

/-- The pointwise Theorem 28 lower bound, using the native uniform
projection row at the pin as the only additional premise. -/
theorem stullTheorem28_of_projection
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) (h13 : StullProjectionUniform A x) :
    ENNReal.ofReal (d / 4 + 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).1 :=
  stullTheorem28_of_eventual22_and_capCertificate d A x y hd h
    (pinnedDistanceTheorem22Conclusion_of_conditions d A x y h)
    (pinned28CapCertificate_of_projection d A x y hd h h13)
end Kolmogorov.PointToSet
