/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma35

/-!
# The yellow-interval estimate for Fiedler–Stull, Theorem 36

For arXiv:2309.11701v1, §4.5, apply the two bounds preceding (35) at the left
endpoint of a yellow interval of at most doubling length. Both bounds gain the
full interval length. Weights proportional to `D - 1` and `D + 1` eliminate
the unknown yellow length in the partition preceding the interval.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- On a yellow interval `[a,b]` with `b ≤ 2a`, the deficit in distance
complexity is at most `(D - 1)/(2D)` times the ambient complexity deficit at
`a`, up to an arbitrarily small linear error at `b`. -/
theorem fiedlerStull_yellow_distance_bound (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℕ, R ≤ a → a ≤ b → b ≤ 2 * a →
      (∀ j : ℕ, a ≤ j → j ≤ b →
        pinnedDistancePrecisionProfile A y a - a ≤ pinnedDistancePrecisionProfile A y j - j) →
      (b : ℝ) - (D - 1) / (2 * D) * (2 * (a : ℝ) - pinnedDistancePrecisionProfile A y a) -
          ε * b ≤ (precisionComplexityNat (euclideanPresentation 1) Z
            (euclideanOne (dist x y)) (dyadicRadius b) : ℝ) := by
  intro ε hε
  obtain ⟨κ, hκ, hgap, hρ⟩ := fiedlerStull_exists_slack_rate hd hdD hD2
  obtain ⟨R, hR⟩ := fiedlerStull_theorem32_pair_oracle A Z x y hxy hAZ hZ hc2 hc4 hC5 hd hdD
    hD2 hdimx hDimx hdimy hDimy hκ hgap ε hε
  refine ⟨R, fun a b ha hab hdouble hy => ?_⟩
  have hall : FiedlerStullAllYellow (pinnedDistancePrecisionProfile A y) a b := by
    rcases hab.eq_or_lt with he | hlt
    · subst b
      exact .refl
    · exact .snoc .refl hlt hdouble hy
  obtain ⟨L, -, hLa, h₁, h₂⟩ := hR a b ha hab hall
  have hpos : 0 < D + 1 := by linarith
  have hr := mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr hLa)
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at hr
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ D - 1 by linarith)
  have h₂' := mul_le_mul_of_nonneg_left h₂ hpos.le
  have hden : 0 < 2 * D := by linarith
  let K : ℝ := precisionComplexityNat (euclideanPresentation 1) Z
    (euclideanOne (dist x y)) (dyadicRadius b)
  have hdeficit : (b : ℝ) - ε * b - K ≤
      (D - 1) / (2 * D) * (2 * (a : ℝ) - pinnedDistancePrecisionProfile A y a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    dsimp only [K]
    nlinarith only [h₁', h₂', hr]
  change _ ≤ K
  linarith only [hdeficit]

end Kolmogorov.PointToSet
