/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma35

/-!
# Fiedler–Stull (2309.11701), Lemma 35 (33), with a retaining oracle

The estimate is at natural precisions, with a sufficiently large lower
endpoint and error proportional to the upper endpoint. The oracle may
compute the pin and contain additional information, provided that it
retains the target relative to the base oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemma 35, equation (33),
at natural precisions and relative to any retaining oracle above
the base oracle joined with the pin. On an all-yellow interval
containing a precision where the target profile is within the specified
linear tolerance of its upper rate, the distance complexity at the
right endpoint is at least that endpoint minus the stated deficit
and an error proportional to the right endpoint. An error proportional
to the interior maximal precision instead of the right endpoint,
and arbitrary real endpoints, are not established here. -/
theorem fs2309_lemma35_allYellow_oracle
    (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hc5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hdx : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdy : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r₁ r r₂ : ℕ,
      R ≤ r₁ → r₁ ≤ r → r ≤ r₂ →
      FiedlerStullAllYellow (pinnedDistancePrecisionProfile A y) r₁ r₂ →
      (D-ε)*r ≤ pinnedDistancePrecisionProfile A y r →
      (r₂ : ℝ) - (3*D-D^2-2)/(2*D)*r - ε*r₂ ≤
      (precisionComplexityNat (euclideanPresentation 1) Z
        (euclideanOne (dist x y)) (dyadicRadius r₂) : ℝ) := by
  intro ε hε
  have hDpos : 0 < D := by linarith only [hd, hdD]
  have hDminus : 0 ≤ D - 1 := by linarith only [hd, hdD]
  have hDplus : 0 < D + 1 := by linarith only [hDpos]
  obtain ⟨κ, hκ, hκgap, hρ⟩ :=
    fiedlerStull_exists_slack_rate hd hdD hD
  obtain ⟨R₁, hR⟩ :=
    fiedlerStull_theorem32_pair_oracle A Z x y hxy hAZ hZ hc2 hc4 hc5
      hd hdD hD hdx hDx hdy hDy hκ hκgap (ε / 4) (by positivity)
  obtain ⟨CG, -, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨R₂, hlog⟩ :=
    eventually_logarithmic_precision_bound CG (ε / 4) (by positivity)
  refine ⟨max R₁ R₂, ?_⟩
  intro r₁ r r₂ hr₁ hr₁r hrr₂ hall hmax
  obtain ⟨L, -, hLr, hK1, hK2⟩ :=
    hR r₁ r₂ (le_of_max_le_left hr₁) (hr₁r.trans hrr₂) hall
  set K := (precisionComplexityNat (euclideanPresentation 1) Z
    (euclideanOne (dist x y)) (dyadicRadius r₂) : ℝ) with hKdef
  set ρ := min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) with hρdef
  set F₁ := pinnedDistancePrecisionProfile A y r₁ with hF₁def
  set F := pinnedDistancePrecisionProfile A y r with hFdef
  have hrL : 0 ≤ (r₁ : ℝ) - L := sub_nonneg.mpr hLr
  have hρgain : 2 * ((r₁ : ℝ) - L) ≤
      (D + 1) * (ρ * ((r₁ : ℝ) - L)) := by
    have h := mul_le_mul_of_nonneg_right hρ hrL
    change (2 / (D + 1)) * ((r₁ : ℝ) - L) ≤
      ρ * ((r₁ : ℝ) - L) at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hDplus] at h
    nlinarith only [h]
  -- Both estimates have the same yellow length and the same oracle.
  change ((r₂ : ℝ) - r₁) + F₁ - L - (ε / 4) * r₂ ≤ K at hK1
  change ((r₂ : ℝ) - r₁) + L + ρ * ((r₁ : ℝ) - L) -
    (ε / 4) * r₂ ≤ K at hK2
  have hweight₁ := mul_le_mul_of_nonneg_left hK1 hDminus
  have hweight₂ := mul_le_mul_of_nonneg_left hK2 hDplus.le
  have hsum : (D - 1) * F₁ + 2 * r₁ +
      2 * D * ((r₂ : ℝ) - r₁) - 2 * D * (ε / 4) * r₂ ≤
      2 * D * K := by
    nlinarith only [hweight₁, hweight₂, hρgain]
  -- The original maximality tolerance is not reduced.
  have hgrow := hG r₁ r hr₁r
  change F - F₁ ≤ _ at hgrow
  have hl := hlog r ((le_of_max_le_right hr₁).trans hr₁r)
  have hF₁ : F - 2 * ((r : ℝ) - r₁) - (ε / 4) * r ≤ F₁ := by
    linarith only [hgrow, hl]
  change (D - ε) * (r : ℝ) ≤ F at hmax
  have hF₁max : (D - 2) * (r : ℝ) + 2 * r₁ -
      (5 * ε / 4) * r ≤ F₁ := by
    nlinarith only [hF₁, hmax]
  have hweightedF := mul_le_mul_of_nonneg_left hF₁max hDminus
  have hmain : 2 * D * r₂ - (3 * D - D ^ 2 - 2) * r -
      (D - 1) * (5 * ε / 4) * r - 2 * D * (ε / 4) * r₂ ≤
      2 * D * K := by
    nlinarith only [hsum, hweightedF]
  -- Pay the weighted maximality and growth losses using r ≤ r₂.
  have hr₂ : (r : ℝ) ≤ r₂ := by exact_mod_cast hrr₂
  have heR : ε * (r : ℝ) ≤ ε * r₂ :=
    mul_le_mul_of_nonneg_left hr₂ hε.le
  have hweightErr := mul_le_mul_of_nonneg_left heR hDminus
  have heR₂ : 0 ≤ ε * (r₂ : ℝ) :=
    mul_nonneg hε.le (Nat.cast_nonneg r₂)
  have hDE : 0 ≤ D * (ε * (r₂ : ℝ)) :=
    mul_nonneg hDpos.le heR₂
  have hgoal : 2 * D * r₂ - (3 * D - D ^ 2 - 2) * r -
      2 * D * ε * r₂ ≤ 2 * D * K := by
    nlinarith only [hmain, hweightErr, heR₂, hDE]
  change (r₂ : ℝ) - (3 * D - D ^ 2 - 2) / (2 * D) * r -
    ε * r₂ ≤ K
  have hden : 0 < 2 * D := by positivity
  have hcoef : (r₂ : ℝ) - (3 * D - D ^ 2 - 2) / (2 * D) * r -
      ε * r₂ =
      (2 * D * r₂ - (3 * D - D ^ 2 - 2) * r - 2 * D * ε * r₂) /
        (2 * D) := by
    field_simp [hDpos.ne']
  rw [hcoef, div_le_iff₀ hden]
  nlinarith only [hgoal]

end

end Kolmogorov.PointToSet
