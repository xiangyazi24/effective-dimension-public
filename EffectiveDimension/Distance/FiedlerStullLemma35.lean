/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem32
import EffectiveDimension.Optimal.DilutionDimensions

/-!
# Fiedler–Stull (2309.11701), Lemma 35

**Lemma 35, (32).** Under the hypotheses of Theorem 32, let `D ≥ Dim^A x, Dim^A y`.
At a precision `r` that is maximal for `y`, in the sense that `K^A_r(y) ≥ (D - ε) r`,

  K^{A,x}_r(|x - y|) ≥ ((D² - D + 2)/(2D) - ε) r.

The proof is the paper's: the pair of bounds (35) behind Theorem 32
(`fiedlerStull_theorem32_pair`), `max{K^A_r(y) - L, L + ρ(r - L)}` with the teal growth
rate `ρ ≥ 2/(D + 1)`, minimised over the yellow length `L`.

**Lemma 35, (33).** If moreover `r` lies in an all yellow interval `[r₁, r₂]`
(`FiedlerStullAllYellow`), then `K^{A,x}_{r₂}(|x - y|) ≥ r₂ - (3D - D² - 2)/(2D) · r - ε r₂`
(`fiedlerStullLemma35_allYellow`): the pair (35) at `r₁` plus Lemma 20 on `[r₁, r₂]`, and
`K^A_{r₁}(y) ≥ K^A_r(y) - 2(r - r₁)`.

Since `Dim^A y` is a limit superior, maximal precisions exist cofinally when
`D = Dim^A y`, which gives the packing form `Dim^{A,x}(|x - y|) ≥ (D² - D + 2)/(2D)`
(`fiedlerStullLemma35_packing`). Its minimum over `D` is `√2 - 1/2`
(`fiedlerStull_lemma35_bound_ge`).

Theorem 36 is not formalized: the second case of its printed proof is incomplete. Theorem 4 is formalized with the constant `√2 - 1/2` that (32) gives, in
place of the printed `(12 - √2)/(8√2)` (`FiedlerStullPinnedPackingSqrtTwo.lean`).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

noncomputable section

/-- Lemma 28's rate is strictly above `2/(D + 1)` when `1 < d ≤ D`. -/
theorem fiedlerStull_rate_gt_two_div {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) :
    2 / (D + 1) < d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) := by
  have hQ : 0 < D ^ 2 + D - D * d - 1 := by nlinarith
  have hD1 : 0 < D + 1 := by linarith
  rw [div_lt_div_iff₀ hD1 hQ]
  have hfac : 0 < 2 * D ^ 2 + 2 * D - 2 - (D + 1) * d := by nlinarith
  have hkey : d * (2 * D - d - 1) * (D + 1) - 2 * (D ^ 2 + D - D * d - 1) =
      (d - 1) * (2 * D ^ 2 + 2 * D - 2 - (D + 1) * d) := by ring
  nlinarith [mul_pos (sub_pos.mpr hd) hfac]

/-- A slack `κ` for Lemma 26 that keeps the teal rate at least `2/(D + 1)`. -/
theorem fiedlerStull_exists_slack_rate {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2) :
    ∃ κ : ℝ, 0 < κ ∧ 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D ∧
      2 / (D + 1) ≤ min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) := by
  have hD : 0 < D := by linarith
  have hc1 := fiedlerStullC_lt_one hd hdD
  let g : ℝ → ℝ := fun κ => fiedlerStullGrowth d D (fiedlerStullC d D - κ)
  have hden : D * (1 - (fiedlerStullC d D - 0)) ≠ 0 := by
    apply mul_ne_zero hD.ne'; linarith
  have hcont : ContinuousAt g 0 := by
    unfold g fiedlerStullGrowth
    apply ContinuousAt.div (f := fun κ => d - (d + 1 - D) * (fiedlerStullC d D - κ))
      (g := fun κ => D * (1 - (fiedlerStullC d D - κ))) _ _ hden
    · exact continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    · exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.sub continuousAt_id))
  have hg0 : g 0 = d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) := by
    simp only [g, sub_zero, fiedlerStullGrowth_C hd hdD]
  have hlt : 2 / (D + 1) < g 0 := hg0 ▸ fiedlerStull_rate_gt_two_div hd hdD
  have hpre : g ⁻¹' Set.Ioi (2 / (D + 1)) ∈ 𝓝 (0 : ℝ) := hcont (Ioi_mem_nhds hlt)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hgap : 0 < fiedlerStullC d D - fiedlerStullC2 d D := by
    have := fiedlerStullC2_lt_C hd hdD hD2; linarith
  set κ := min (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  refine ⟨κ, hκ, ?_, ?_⟩
  · have := min_le_right (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2); linarith
  · have hκball : κ ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hκ]
      have := min_le_left (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2); linarith
    have h := hball hκball
    have h2 : 2 / (D + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact le_min h2 (le_of_lt h)

/-- **Fiedler–Stull (2309.11701), Lemma 35, (32).** At precisions where
`K^A_r(y) ≥ (D - ε) r`, the distance has complexity at least
`((D² - D + 2)/(2D) - ε) r`, for all large `r`. -/
theorem fiedlerStullLemma35 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (D - ε) * r ≤ pinnedDistancePrecisionProfile A y r →
      ((D ^ 2 - D + 2) / (2 * D) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  have hD : 0 < D := by linarith
  obtain ⟨κ, hκ, hκgap, hρ⟩ := fiedlerStull_exists_slack_rate hd hdD hD2
  obtain ⟨R, hR⟩ := fiedlerStull_theorem32_pair A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx
    hdimy hDimy hκ hκgap (ε / 2) (by positivity)
  refine ⟨R, fun r hr hmax => ?_⟩
  obtain ⟨L', hL0, hLr, hK1, hK2⟩ := hR r r hr le_rfl .refl
  simp only [sub_self, zero_add] at hK1 hK2
  set K := (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
    (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)
  set F := pinnedDistancePrecisionProfile A y r
  set ρ := min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))
  have hrL : 0 ≤ (r : ℝ) - L' := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- the teal rate is at least `2/(D + 1)`
  have hD1 : 0 < D + 1 := by linarith
  have hρ' : 2 * ((r : ℝ) - L') ≤ (D + 1) * (ρ * ((r : ℝ) - L')) := by
    have h := mul_le_mul_of_nonneg_right hρ hrL
    rw [div_mul_eq_mul_div, div_le_iff₀ hD1] at h
    linarith
  -- `(D - 1)(F - L') + (D + 1)(L' + ρ(r - L')) ≥ (D - 1)F + 2r`
  have h1 := mul_le_mul_of_nonneg_left hK1 (show (0 : ℝ) ≤ D - 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hK2 hD1.le
  have hsum : (D - 1) * F + 2 * r - D * ε * r ≤ 2 * D * K := by nlinarith
  have hF := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ D - 1 by linarith)
  have hgoal : (D ^ 2 - D + 2 - 2 * D * ε) * r ≤ 2 * D * K := by
    have : 0 ≤ ε * (r : ℝ) := by positivity
    nlinarith
  have hcoef : ((D ^ 2 - D + 2) / (2 * D) - ε) = (D ^ 2 - D + 2 - 2 * D * ε) / (2 * D) := by
    field_simp
  rw [hcoef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Fiedler–Stull (2309.11701), Lemma 35, (33).** If `[r₁, r₂]` is all yellow and
contains a precision `r` with `K^A_r(y) ≥ (D - ε) r`, then
`K^{A,x}_{r₂}(|x - y|) ≥ r₂ - (3D - D² - 2)/(2D) · r - ε r₂`, for all large `r₁`. -/
theorem fiedlerStullLemma35_allYellow (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r₁ r r₂ : ℕ, R ≤ r₁ → r₁ ≤ r → r ≤ r₂ →
      FiedlerStullAllYellow (pinnedDistancePrecisionProfile A y) r₁ r₂ →
      (D - ε) * r ≤ pinnedDistancePrecisionProfile A y r →
      (r₂ : ℝ) - (3 * D - D ^ 2 - 2) / (2 * D) * r - ε * r₂ ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r₂) : ℝ) := by
  intro ε hε
  have hD : 0 < D := by linarith
  obtain ⟨κ, hκ, hκgap, hρ⟩ := fiedlerStull_exists_slack_rate hd hdD hD2
  obtain ⟨R₁, hR⟩ := fiedlerStull_theorem32_pair A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx
    hdimy hDimy hκ hκgap (ε / 4) (by positivity)
  obtain ⟨CG, _hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨R₂, hlog⟩ := eventually_logarithmic_precision_bound CG (ε / 4) (by positivity)
  refine ⟨max R₁ R₂, fun r₁ r r₂ hr₁ hr₁r hrr₂ hall hmax => ?_⟩
  obtain ⟨L', hL0, hLr, hK1, hK2⟩ :=
    hR r₁ r₂ (le_of_max_le_left hr₁) (hr₁r.trans hrr₂) hall
  set K := (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
    (euclideanOne (dist x y)) (dyadicRadius r₂) : ℝ)
  set ρ := min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))
  have hr₁R : (r₁ : ℝ) ≤ r := by exact_mod_cast hr₁r
  have hrR₂ : (r : ℝ) ≤ r₂ := by exact_mod_cast hrr₂
  have hrL : 0 ≤ (r₁ : ℝ) - L' := by linarith
  have hr0 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg r₁
  have hD1 : 0 < D + 1 := by linarith
  have hρ' : 2 * ((r₁ : ℝ) - L') ≤ (D + 1) * (ρ * ((r₁ : ℝ) - L')) := by
    have h := mul_le_mul_of_nonneg_right hρ hrL
    rw [div_mul_eq_mul_div, div_le_iff₀ hD1] at h
    linarith
  -- the profile grows by at most `2` per unit between `r₁` and `r`
  have hgrow := hG r₁ r hr₁r
  change pinnedDistancePrecisionProfile A y r - pinnedDistancePrecisionProfile A y r₁ ≤ _ at hgrow
  have hl := hlog r (le_trans (le_of_max_le_right hr₁) hr₁r)
  set F₁ := pinnedDistancePrecisionProfile A y r₁
  set F := pinnedDistancePrecisionProfile A y r
  have h1 := mul_le_mul_of_nonneg_left hK1 (show (0 : ℝ) ≤ D - 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hK2 hD1.le
  have hsum : (D - 1) * F₁ + 2 * r₁ + 2 * D * ((r₂ : ℝ) - r₁) - D * (ε / 2) * r₂ ≤ 2 * D * K := by
    nlinarith
  have hF₁ : F - 2 * ((r : ℝ) - r₁) - ε / 4 * r ≤ F₁ := by linarith
  have hF₁' := mul_le_mul_of_nonneg_left hF₁ (show (0 : ℝ) ≤ D - 1 by linarith)
  have hF := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ D - 1 by linarith)
  have hgoal : 2 * D * r₂ - (3 * D - D ^ 2 - 2) * r - 2 * D * ε * r₂ ≤ 2 * D * K := by
    have h3 : 0 ≤ ε * (r : ℝ) := by positivity
    have h4 : ε * (r : ℝ) ≤ ε * r₂ := mul_le_mul_of_nonneg_left hrR₂ hε.le
    nlinarith
  have hcoef : (r₂ : ℝ) - (3 * D - D ^ 2 - 2) / (2 * D) * r - ε * r₂ =
      (2 * D * r₂ - (3 * D - D ^ 2 - 2) * r - 2 * D * ε * r₂) / (2 * D) := by
    field_simp
  rw [hcoef, div_le_iff₀ (by positivity)]
  linarith

/-- **Fiedler–Stull (2309.11701), Lemma 35, packing form.** If
`Dim^A x ≤ Dim^A y = D`, then `Dim^{A,x}(|x - y|) ≥ (D² - D + 2)/(2D)`. -/
theorem fiedlerStullLemma35_packing (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal D) :
    ENNReal.ofReal ((D ^ 2 - D + 2) / (2 * D)) ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).2 := by
  apply upperDimension_of_precisionDyadic_frequently_ge
  intro ε hε
  obtain ⟨R, hR⟩ := fiedlerStullLemma35 A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx hdimy
    hDimy.le ε hε
  have hfreq := precisionDyadic_frequently_of_ofReal_le_upper (euclideanPresentation 2) A y
    hDimy.ge ε hε
  apply (hfreq.and_eventually (eventually_ge_atTop R)).mono
  intro r ⟨hmax, hr⟩
  exact hR r hr hmax

/-- The bound of (32) is at least `√2 - 1/2` for every `D > 0`, with equality at `D = √2`. -/
theorem fiedlerStull_lemma35_bound_ge {D : ℝ} (hD : 0 < D) :
    Real.sqrt 2 - 1 / 2 ≤ (D ^ 2 - D + 2) / (2 * D) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (D - Real.sqrt 2)]

end

end Kolmogorov.PointToSet
