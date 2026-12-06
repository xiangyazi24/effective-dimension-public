/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalDimensionsAdditive
import EffectiveDimension.OuterMeasure.SetComplexity

/-!
# Ball information for the prefix-complexity outer measure

The mass of a set is the supremal rational prefix weight, hence it is the
complexity weight of the least prefix complexity among its rational points.
This records the ball specialization needed for Lutz–Lutz, Observation 4.2
and Theorem 4.10, equations (4.4)–(4.5).
-/

namespace Kolmogorov.PointToSet

/-- The prefix-complexity outer measure of a dyadic open ball is the
complexity weight of the least prefix complexity of a rational point in
that ball. This is the set-weight identity in Lutz–Lutz, Observation 4.2. -/
theorem prefixComplexityOuterMeasure_ball_eq_complexityWeight
    {n : ℕ} (U : Map) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    prefixComplexityOuterMeasure (n := n) U
        (Metric.ball x (dyadicRadius r)) =
      complexityWeight
        (rationalSetComplexity U (Metric.ball x (dyadicRadius r))) := by
  change rationalSetWeight U (Metric.ball x (dyadicRadius r)) = _
  exact rationalSetWeight_eq_complexityWeight U _

/-- The real mass used in local dimensions is the real conversion of
the rational-set complexity weight of the ball. This is the ball-mass
form of Lutz–Lutz, Observation 4.2 and Theorem 4.10. -/
theorem prefixComplexityOuterMeasure_localBallMass_eq
    {n : ℕ} (U : Map) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    localBallMass (prefixComplexityOuterMeasure (n := n) U) x r =
      (complexityWeight
        (rationalSetComplexity U (Metric.ball x (dyadicRadius r)))).toReal := by
  change (prefixComplexityOuterMeasure (n := n) U
    (Metric.ball x (dyadicRadius r))).toReal = _
  rw [prefixComplexityOuterMeasure_ball_eq_complexityWeight]

end Kolmogorov.PointToSet
