/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem36Yellow
import EffectiveDimension.Distance.FiedlerStullTheorem36Profile
import EffectiveDimension.Optimal.DilutionDimensions
import EffectiveDimension.Projections.LutzStullSingleScaleChain

/-! # Fiedler–Stull (2309.11701), Theorem 36

The planar precision profile supplies arbitrarily late yellow intervals whose left
endpoint has small deficit relative to the right endpoint's precision. The
distance complexity bound on these intervals gives the upper effective dimension
bound. Retention by the extra oracle implies retention by the base oracle
joined with the pin, by constant-overhead oracle simulation.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

/-- Retention descends from an oracle that computes the base oracle joined with the pin. -/
private theorem pinnedConditionC4_of_retains
    (A Z : Set ℕ) (x y : PlanePoint)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y) :
    PinnedConditionC4 A x y := by
  obtain ⟨C, hC, R, hR⟩ := hZ
  obtain ⟨c, hc⟩ := precisionComplexityNat_le_of_turing (d := 2) _ _ hAZ
  refine ⟨C + (c : ℝ), by positivity, R, ?_⟩
  intro r hr
  have hsim :
      (precisionComplexityNat (euclideanPresentation 2) Z y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          y (dyadicRadius r) : ℝ) + c := by
    exact_mod_cast hc y r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith only [hR r hr, hsim, mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hlog]

/-- **Fiedler–Stull (2309.11701), Theorem 36.** Let D be the upper effective
dimension of the target, at least that of the pin. The upper effective dimension
of the distance relative to a retaining oracle above (A, x) is at least
(3D² − D + 6)/(8D). The common lower dimension bound d > 1 can be chosen strictly
below both lower dimensions in condition C1. -/
theorem fiedlerStullTheorem36 (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal D) :
    ENNReal.ofReal ((3 * D ^ 2 - D + 6) / (8 * D)) ≤
      (staticPointDimensions (euclideanPresentation 1) Z (euclideanOne (dist x y))).2 := by
  have hc4 := pinnedConditionC4_of_retains A Z x y hAZ hZ
  let d' : ℝ := (1 + d) / 2
  have hd' : 1 < d' := by dsimp [d']; linarith only [hd]
  have hlt : ENNReal.ofReal d' < ENNReal.ofReal d :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hd])).mpr (by
      dsimp [d']
      linarith only [hd])
  obtain ⟨Rlower, hlower⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A y (hlt.trans_le hdimy)
  have hnear (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
      ∃ r : ℕ, N ≤ r ∧ (D - δ) * (r : ℝ) ≤ pinnedDistancePrecisionProfile A y r :=
    frequently_atTop.mp
      (precisionDyadic_frequently_of_ofReal_le_upper (euclideanPresentation 2) A y
        hDimy.ge δ hδ) N
  obtain ⟨C, _hC, hCgrowth⟩ := intervalPrecisionGrowth_le A y
  have hgrowth (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ r : ℕ in atTop, ∀ a : ℕ, a ≤ r →
      pinnedDistancePrecisionProfile A y r - pinnedDistancePrecisionProfile A y a ≤
        2 * ((r : ℝ) - (a : ℝ)) + δ * (r : ℝ) := by
    obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound C δ hδ
    refine eventually_atTop.mpr ⟨R, fun r hr a har => ?_⟩
    have h := hCgrowth a r har
    change pinnedDistancePrecisionProfile A y r - pinnedDistancePrecisionProfile A y a ≤ _ at h
    linarith only [h, hR r hr]
  have hD : 0 < D := by linarith only [hd, hdD]
  let c : ℝ := (D - 1) / (2 * D)
  have hc : 0 ≤ c := div_nonneg (by linarith only [hd, hdD]) (by positivity)
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hD]
  have hcoef : (3 * D ^ 2 - D + 6) / (8 * D) = 1 - c * (3 / 4 * (2 - D)) := by
    dsimp [c]
    field_simp [hD.ne']
    ring
  apply upperDimension_of_precisionDyadic_frequently_ge
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨R, hR⟩ := fiedlerStull_yellow_distance_bound A Z x y hxy hAZ hZ hc2 hc4 hC5
    hd hdD hD2 hdimx hDimx hdimy hDimy.le (ε / 2) hε₂
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨a, b, ha, hab, hb₂, hyellow, hdeficit⟩ :=
    fiedlerStull_theorem36_yellow_profile hd' hD2 (pinnedDistancePrecisionProfile_monotone A y)
      (eventually_atTop.mpr ⟨Rlower, hlower⟩) hnear hgrowth hε₂ (max N R)
  refine ⟨b, (le_of_max_le_left ha).trans hab, ?_⟩
  have hdist := hR a b (le_of_max_le_right ha) hab hb₂ hyellow
  have hweight := mul_le_mul_of_nonneg_left hdeficit hc
  have herror : c * (ε / 2) ≤ ε / 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ hε₂.le
  rw [hcoef]
  change (1 - c * (3 / 4 * (2 - D)) - ε) * (b : ℝ) ≤ _
  change (b : ℝ) - c * (2 * (a : ℝ) - pinnedDistancePrecisionProfile A y a) -
    ε / 2 * (b : ℝ) ≤ _ at hdist
  nlinarith only [hdist, hweight, mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg b)]

end Kolmogorov.PointToSet
