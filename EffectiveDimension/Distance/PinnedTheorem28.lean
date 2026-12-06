/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Growth
import EffectiveDimension.Distance.PinnedTheorem28Recovery
import EffectiveDimension.Distance.PinnedLemma31Elementary
import EffectiveDimension.Distance.PinnedTheorem28Scalar

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- The precision-preserving distance condition map with oracle access to
the fixed pin. Stull, Theorem 28, the first inequality on p. 36. -/
def Pinned28DistanceConditionMap (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ r t : ℕ, t < r →
    pinned28DistanceOnPoint A x y r t ≤
      pinned28DistanceSelf A x y r t + pinned28Log c r

private theorem pinned28DistanceComparisons_of_conditionMap
    (A : Set ℕ) (x y : PlanePoint)
    (hmap : Pinned28DistanceConditionMap A x y) : Pinned28DistanceComparisons A x y := by
  obtain ⟨a, ha, h₁⟩ := hmap
  obtain ⟨b, hb, h₂⟩ := pinned28ScalarSelfInformation_le
    (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
  let c := a + b
  refine ⟨c, by dsimp [c]; positivity, fun r t htr => ?_⟩
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hac : pinned28Log a r ≤ pinned28Log c r :=
    add_le_add (mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) hlog)
      (by dsimp [c]; linarith)
  have hbc : pinned28Log b r ≤ pinned28Log c r :=
    add_le_add (mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) hlog)
      (by dsimp [c]; linarith)
  have h₂' : pinned28DistanceSelf A x y r t ≤ pinned28DistanceK A x y r -
      pinned28DistanceK A x y t + pinned28Log b r := by
    simpa only [pinned28DistanceSelf, pinned28DistanceK, pinned28ScalarK,
      pinned28Log, add_assoc] using h₂ t r htr.le
  exact ⟨by linarith only [h₁ r t htr, hac],
    by linarith only [h₂', hbc]⟩

/-- Stull, Theorem 28, with the missing finite producer interfaces visible.
The per-oracle, per-pin conclusion is the exact pointwise field used
by the main theorem. -/
theorem stullTheorem28_of_capCertificate
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint)
    (hd : 1 < d) (h : PinnedConditions d A x y)
    (h22 : PinnedDistanceTheorem22Conclusion A x y)
    (hcap : Pinned28CapCertificate d A x y)
    (hmap : Pinned28DistanceConditionMap A x y) :
    ENNReal.ofReal (d / 4 + 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).1 :=
  pinnedTheorem28_of_finiteRows d A x y hd h h22 (pinned28ProfileRows_proved A y)
    (pinned28CrossingDistanceBound_of_capCertificate d A x y hcap)
    (pinned28DistanceComparisons_of_conditionMap A x y hmap)
    pinnedLemma31LogAbsorption_proved

/-- A use at one stage of the main theorem, where the indexed exponent is
strictly above one and the selected oracle does not depend on precision. -/
theorem stullTheorem28_stage
    (s : ℝ) (hs : 1 < s) (n : ℕ) (A : Set ℕ) (x y : PlanePoint)
    (h : PinnedConditions (pinnedIntermediateExponent s n) A x y)
    (h22 : PinnedDistanceTheorem22Conclusion A x y)
    (hcap : Pinned28CapCertificate (pinnedIntermediateExponent s n) A x y)
    (hmap : Pinned28DistanceConditionMap A x y) :
    ENNReal.ofReal (pinnedIntermediateExponent s n / 4 + 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).1 :=
  stullTheorem28_of_capCertificate _ A x y (pinnedIntermediateExponent_between s hs n).1
    h h22 hcap hmap

/-- The Lemma 31 adapter supplies C5 from C1–C4. Its two remaining
hypotheses are the uniform projection theorem and the unit-circle
one-dimensional upper estimate, not a full oracle for the direction. -/
theorem pinned28Conditions_of_C1C4
    {d : ℝ} {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedConditionsC1C4 d A x y)
    (h13 : StullProjectionUniform A x)
    (hunit : PinnedUnitCirclePrecisionBound A (pinnedRadialDirection x y)) :
    PinnedConditions d A x y :=
  pinned28Lemma31_of_elementary h h13 (pinnedRadialQuarterTurnRandomness A x y)
    hunit pinnedLemma31LogAbsorption_proved

end

end Kolmogorov.PointToSet
