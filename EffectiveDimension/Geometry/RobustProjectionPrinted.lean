/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionCellHypotheses

/-!
# O'Regan–Shmerkin–Wang, Theorem 1.3 and Proposition 5.2 for unions of real balls

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Theorem 1.3 and Proposition 5.2.

The statements are for real radius-`δ` balls in the plane, circle measures and covering numbers.
The proof discretises `E` by one centre per occupied grid square of side `δ / 2`
(`RobustProjectionBallCells`), dilates the squares into the unit square
(`RobustProjectionCellScaling`), applies the cell theorem `robust_projection` to the squares and to
their reflection, one for each of the two charts of the circle by slopes
(`RobustProjectionCircleSlopes`), and returns to real sets by attaching to an arbitrary
`G ⊆ E` the squares whose centre carries a point of `G` within `2δ`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- Theorem 1.3 with its parameters: for `δ < δ₀`, a `(κ, δ^{-ε})`-measure `μ` on the circle and a
`(δ, β, δ^{-ε})`-set `E ⊆ B(0, δ^{-ε})` of measure `≤ δ^{2-α}`, there is `Θ ⊆ spt μ` of measure
`> 1 - δ^ε` such that `|π_θ(G)|_δ > δ^{-η} |E|_δ^{1/2}` for all `θ ∈ Θ` and all `G ⊆ E` with
`|G| > δ^ε |E|`. -/
def OSWTheorem13Body (α β κ η ε δ₀ : ℝ) : Prop :=
  0 < η ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (μ : Measure PlanePoint) (E : Set PlanePoint),
        oswCircleMeasure κ (δ ^ (-ε)) μ →
        E ⊆ ball 0 (δ ^ (-ε)) →
        oswPlanarDeltaSet δ β (δ ^ (-ε)) E →
        volume E ≤ ENNReal.ofReal (δ ^ (2 - α)) →
        ∃ Θ : Set PlanePoint, Θ ⊆ μ.support ∧ ENNReal.ofReal (1 - δ ^ ε) < μ Θ ∧
          ∀ θ ∈ Θ, ∀ G ⊆ E, ENNReal.ofReal (δ ^ ε) * volume E < volume G →
            δ ^ (-η) * (oswCoveringNumber δ E : ℝ) ^ (1 / 2 : ℝ) <
              (oswCoveringNumber δ (projectionImage θ G) : ℝ)

/-- **O'Regan–Shmerkin–Wang, Theorem 1.3**, as printed: for `0 < α < 2` and `β, κ > 0` there are
`η > 0` and `ε, δ₀ ∈ (0, 1]` depending on `α, β, κ` only such that the conclusion of
`OSWTheorem13Body` holds for all `0 < δ < δ₀`.  Here `G` is an arbitrary subset of `E`, and
`|·|` is Lebesgue (outer) measure. -/
def OSWTheorem13Printed : Prop :=
  ∀ α β κ : ℝ, 0 < α → α < 2 → 0 < β → 0 < κ →
    ∃ η ε δ₀ : ℝ, OSWTheorem13Body α β κ η ε δ₀

/-! ### Squares attached to a subset: the count -/

theorem assoc_count {s : Finset PlanePoint} {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    {G : Set PlanePoint} (hG : G ⊆ ballUnionOf s δ)
    (hGvol : ENNReal.ofReal u * volume (ballUnionOf s δ) < volume G) :
    u * (ballCells s δ).card < 64 * (assocCells s δ G).card := by
  have h1 : ENNReal.ofReal u * ENNReal.ofReal ((δ / 2) ^ 2 * (ballCells s δ).card) <
      ENNReal.ofReal (16 * δ ^ 2 * (assocCells s δ G).card) :=
    calc ENNReal.ofReal u * ENNReal.ofReal ((δ / 2) ^ 2 * (ballCells s δ).card)
        ≤ ENNReal.ofReal u * volume (ballUnionOf s δ) := by
          gcongr; exact volume_cells_le hδ
      _ < volume G := hGvol
      _ ≤ _ := volume_le_assocCells hδ hG
  rw [← ENNReal.ofReal_mul hu.le, ENNReal.ofReal_lt_ofReal_iff'] at h1
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hcon), h1.1]

/-- The real-number estimate behind the lower bound for the covering number. -/
theorem coveringNumber_lower_numeric {δ u ηT cθ V N Pc Nc : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (hNc : Nc ≤ 25 * Pc) (hc : 1 / 2 ≤ cθ)
    (hV : (δ * u / 4) ^ (-ηT) * Real.sqrt ((δ * u / 4) ^ 2 * Pc) < V)
    (hb : cθ * (2 * u⁻¹) * V ≤ 8 * δ * N)
    (hmain : 160 * δ ^ (-(ηT / 2)) ≤ (δ * u / 4) ^ (-ηT)) :
    δ ^ (-(ηT / 2)) * Nc ^ (1 / 2 : ℝ) < N := by
  have hh0 : 0 < δ * u / 4 := by positivity
  have hW0 : 0 < (δ * u / 4) ^ (-ηT) := Real.rpow_pos_of_pos hh0 _
  have hsq : Real.sqrt ((δ * u / 4) ^ 2 * Pc) = (δ * u / 4) * Real.sqrt Pc := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh0.le]
  rw [hsq] at hV
  have hD0 : 0 < δ ^ (-(ηT / 2)) := Real.rpow_pos_of_pos hδ _
  have hNc' : Nc ^ (1 / 2 : ℝ) ≤ 5 * Real.sqrt Pc := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt Nc ≤ Real.sqrt (25 * Pc) := Real.sqrt_le_sqrt hNc
      _ = 5 * Real.sqrt Pc := by
        rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hui : 0 < u⁻¹ := inv_pos.2 hu
  have hcL : u⁻¹ ≤ cθ * (2 * u⁻¹) := by nlinarith
  have hS0 : 0 ≤ Real.sqrt Pc := Real.sqrt_nonneg _
  have e0 : u⁻¹ * (δ * u / 4) = δ / 4 := by
    calc u⁻¹ * (δ * u / 4) = (δ / 4) * (u * u⁻¹) := by ring
      _ = δ / 4 := by rw [mul_inv_cancel₀ hu.ne', mul_one]
  have h1 : u⁻¹ * ((δ * u / 4) ^ (-ηT) * ((δ * u / 4) * Real.sqrt Pc)) <
      cθ * (2 * u⁻¹) * V := by
    have a1 : u⁻¹ * ((δ * u / 4) ^ (-ηT) * ((δ * u / 4) * Real.sqrt Pc)) ≤
        cθ * (2 * u⁻¹) * ((δ * u / 4) ^ (-ηT) * ((δ * u / 4) * Real.sqrt Pc)) :=
      mul_le_mul_of_nonneg_right hcL (by positivity)
    have a2 : cθ * (2 * u⁻¹) * ((δ * u / 4) ^ (-ηT) * ((δ * u / 4) * Real.sqrt Pc)) <
        cθ * (2 * u⁻¹) * V := mul_lt_mul_of_pos_left hV (by positivity)
    linarith
  have h2 : (δ / 4) * ((δ * u / 4) ^ (-ηT) * Real.sqrt Pc) < 8 * δ * N := by
    have e : u⁻¹ * ((δ * u / 4) ^ (-ηT) * ((δ * u / 4) * Real.sqrt Pc)) =
        (δ / 4) * ((δ * u / 4) ^ (-ηT) * Real.sqrt Pc) := by
      rw [← e0]; ring
    linarith
  have h3 : (δ * u / 4) ^ (-ηT) * Real.sqrt Pc / 32 < N := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hδ.le]
  calc δ ^ (-(ηT / 2)) * Nc ^ (1 / 2 : ℝ) ≤ δ ^ (-(ηT / 2)) * (5 * Real.sqrt Pc) := by gcongr
    _ = (5 * δ ^ (-(ηT / 2))) * Real.sqrt Pc := by ring
    _ ≤ ((δ * u / 4) ^ (-ηT) / 32) * Real.sqrt Pc := by gcongr; linarith
    _ = (δ * u / 4) ^ (-ηT) * Real.sqrt Pc / 32 := by ring
    _ < N := h3

/-- The conclusion for one direction, from a lower bound for the projection of the squares
attached to `G`. -/
theorem direction_conclusion {s : Finset PlanePoint} {δ u ηT : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    {G : Set PlanePoint} (hG : G ⊆ ballUnionOf s δ) {θ : PlanePoint} (hθ : ‖θ‖ = 1)
    {cθ V : ℝ} (hc : 1 / 2 ≤ cθ)
    (hV : (δ * u / 4) ^ (-ηT) * Real.sqrt ((δ * u / 4) ^ 2 * (ballCells s δ).card) < V)
    (hvol : volume (projectionImage θ (planePair '' cellUnion2 (δ / 2) (assocCells s δ G))) =
      ENNReal.ofReal (cθ * (2 * u⁻¹) * V))
    (hmain : 160 * δ ^ (-(ηT / 2)) ≤ (δ * u / 4) ^ (-ηT)) :
    δ ^ (-(ηT / 2)) * (oswCoveringNumber δ (ballUnionOf s δ) : ℝ) ^ (1 / 2 : ℝ) <
      (oswCoveringNumber δ (projectionImage θ G) : ℝ) := by
  have hcov : ∃ t : Finset ℝ, projectionImage θ G ⊆ ⋃ a ∈ t, closedBall a δ := by
    refine ⟨s.image (projectionScalar θ), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, hc, hgc⟩ := mem_iUnion₂.1 (hG hg)
    refine mem_iUnion₂.2 ⟨projectionScalar θ c, Finset.mem_image_of_mem _ hc, mem_closedBall.2 ?_⟩
    rw [Real.dist_eq]
    have h1 := projectionScalar_dist_le θ g c hθ
    have h2 := mem_closedBall.1 hgc
    rw [dist_eq_norm] at h2
    linarith
  obtain ⟨t, htc, ht⟩ := exists_cover_card_eq hcov
  have hvolle := volume_projection_assocCells_le (s := s) hδ hθ t ht
  rw [hvol, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvolle
  rw [← htc]
  exact coveringNumber_lower_numeric hδ hu
    (by exact_mod_cast covering_ballUnionOf_le hδ) hc hV hvolle hmain

theorem dilation_eq {δ u : ℝ} (hu : 0 < u) : 2 * u⁻¹ * (δ * u / 4) = δ / 2 :=
  calc 2 * u⁻¹ * (δ * u / 4) = (δ / 2) * (u * u⁻¹) := by ring
    _ = δ / 2 := by rw [mul_inv_cancel₀ hu.ne', mul_one]

/-- The numerical conditions of the cell hypotheses (first part). -/
theorem osw_numerics_cell {δ ε εT u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hεT : 0 < εT)
    (hεdef : ε = εT / 100) (hudef : u = δ ^ ε) (hu0 : 0 < u)
    (hY : 16384 ≤ δ ^ (-(εT / 2))) :
    4096 * u⁻¹ ^ 3 ≤ (δ * u / 4) ^ (-εT) ∧ 64 ≤ (δ * u / 4) ^ (-εT) * u ^ 2 ∧
      (δ * u / 4) ^ εT * 64 ≤ u := by
  have hu1 : u ≤ 1 := by rw [hudef]; exact Real.rpow_le_one hδ.le hδ1 (by rw [hεdef]; positivity)
  have hh0 : 0 < δ * u / 4 := by positivity
  have hhδ : δ * u / 4 ≤ δ := by nlinarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = δ ^ (-(εT / 2)) := ⟨_, rfl⟩
  have hYb : 16384 ≤ Y := by rw [hYdef]; exact hY
  have hY0 : 0 < Y := by linarith
  have hneg : δ ^ (-ε) = u⁻¹ := by rw [hudef, Real.rpow_neg hδ.le]
  have hY2 : δ ^ (-εT) = Y ^ 2 := by
    rw [hYdef, rpow_pow_eq hδ]; congr 1; push_cast; ring
  have hu3 : u⁻¹ ^ 3 ≤ Y := by
    rw [← hneg, rpow_pow_eq hδ, hYdef]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; rw [hεdef]; linarith)
  have hu2 : Y⁻¹ ≤ u ^ 2 := by
    have e1 : Y⁻¹ = δ ^ (εT / 2) := by rw [hYdef, ← Real.rpow_neg hδ.le, neg_neg]
    have e2 : u ^ 2 = δ ^ (ε * 2) := by rw [hudef, rpow_pow_eq hδ]; norm_num
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by rw [hεdef]; linarith)
  have hWY : Y ^ 2 ≤ (δ * u / 4) ^ (-εT) := by
    rw [← hY2]; exact Real.rpow_le_rpow_of_nonpos hh0 hhδ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4096 * Y ≤ Y ^ 2 := by nlinarith
    calc 4096 * u⁻¹ ^ 3 ≤ 4096 * Y := by gcongr
      _ ≤ Y ^ 2 := h1
      _ ≤ _ := hWY
  · calc (64 : ℝ) ≤ Y := by linarith
      _ = Y ^ 2 * Y⁻¹ := by field_simp
      _ ≤ Y ^ 2 * u ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  · have e : δ ^ εT = u * δ ^ (εT - ε) := by
      rw [hudef, ← Real.rpow_add hδ]; congr 1; ring
    have h1 : δ ^ (εT - ε) ≤ δ ^ (εT / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by rw [hεdef]; linarith)
    have h2 : δ ^ (εT / 2) = Y⁻¹ := by
      rw [hYdef, ← Real.rpow_neg hδ.le, neg_neg]
    have h3 : Y⁻¹ ≤ 16384⁻¹ := inv_anti₀ (by norm_num) hYb
    have h5 : δ ^ εT ≤ u * 16384⁻¹ := by
      rw [e]; exact mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans h3)) hu0.le
    have h6 : (δ * u / 4) ^ εT ≤ u * 16384⁻¹ :=
      (Real.rpow_le_rpow hh0.le hhδ hεT.le).trans h5
    nlinarith

/-- The numerical conditions of the cell hypotheses (second part). -/
theorem osw_numerics_exponent {δ ε α u : ℝ} (hδ : 0 < δ) (hudef : u = δ ^ ε) (hu0 : 0 < u)
    (hE1 : 4 ≤ δ ^ (-(ε * α))) : 4 * u ^ 2 ≤ u ^ (2 - α) := by
  have hx : 0 < u ^ α := Real.rpow_pos_of_pos hu0 α
  have e : u ^ (2 - α) = u ^ 2 / u ^ α := by rw [Real.rpow_sub hu0, Real.rpow_two]
  have e2 : u ^ α = δ ^ (ε * α) := by rw [hudef, ← Real.rpow_mul hδ.le]
  rw [Real.rpow_neg hδ.le, ← e2] at hE1
  have h2 : 4 * u ^ α ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hE1 hx.le
    rw [inv_mul_cancel₀ hx.ne'] at this
    exact this
  rw [e, le_div_iff₀ hx]
  nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 h2)]

/-- The numerical condition for the covering number. -/
theorem coveringNumber_exponent_numeric {δ εT ηT u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hεηT : εT ≤ ηT)
    (hηT : 0 < ηT) (hu0 : 0 < u) (hu1 : u ≤ 1) (hY : 16384 ≤ δ ^ (-(εT / 2))) :
    160 * δ ^ (-(ηT / 2)) ≤ (δ * u / 4) ^ (-ηT) := by
  have hh0 : 0 < δ * u / 4 := by positivity
  have hhδ : δ * u / 4 ≤ δ := by nlinarith
  have hD : δ ^ (-(εT / 2)) ≤ δ ^ (-(ηT / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hD2 : δ ^ (-ηT) = (δ ^ (-(ηT / 2))) ^ 2 := by
    rw [rpow_pow_eq hδ]; congr 1; push_cast; ring
  have : δ ^ (-ηT) ≤ (δ * u / 4) ^ (-ηT) :=
    Real.rpow_le_rpow_of_nonpos hh0 hhδ (by linarith)
  rw [hD2] at this
  nlinarith

/-- The directions bad for a chart: either the chart carries little mass of the circle measure,
or the cell theorem controls its bad slopes. -/
theorem chart_bad_set {ν : Measure PlanePoint} [IsProbabilityMeasure ν] {κ u h εT ηT β' a : ℝ}
    (hν : oswCircleMeasure κ u⁻¹ ν) (hκ : 0 < κ) (hu0 : 0 < u) (hu1 : u ≤ 1) (hh0 : 0 < h)
    (hW1 : 4096 * u⁻¹ ^ 3 ≤ h ^ (-εT))
    (hRP : ∀ (Pj : Finset (ℤ × ℤ)) (μ : Measure ℝ), IsProbabilityMeasure μ →
      CellHyps h εT β' a Pj → μ (Icc (-1) 1)ᶜ = 0 →
      (∀ x r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (h ^ (-εT) * r ^ (min κ 1))) →
      μ (robustBad h Pj (h ^ εT) (h ^ (-ηT) * Real.sqrt (h ^ 2 * Pj.card))) ≤
        ENNReal.ofReal (h ^ εT))
    (ch : SlopeChart) (Pj : Finset (ℤ × ℤ)) (hPj : CellHyps h εT β' a Pj) :
    ∃ B : Set ℝ, robustBad h Pj (h ^ εT) (h ^ (-ηT) * Real.sqrt (h ^ 2 * Pj.card)) ⊆ B ∧
      ν (ch.A ∩ ch.t ⁻¹' B) ≤ ENNReal.ofReal (h ^ εT + u ^ 2) := by
  by_cases hret : ENNReal.ofReal (u ^ 2) ≤ ν ch.A
  · have hpos : 0 < ENNReal.ofReal (u ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    have hne : ν ch.A ≠ 0 := (hpos.trans_le hret).ne'
    have hprob := chartMeasure_isProbability ch hne
    have hfr := chartMeasure_frostman_cell hν hκ ch hu0 hu1 hret hprob hW1
    have hbad := hRP Pj (chartMeasure ν ch) hprob hPj (chartMeasure_Icc hν ch) hfr
    refine ⟨_, subset_rfl, ?_⟩
    calc ν (ch.A ∩ ch.t ⁻¹' _)
        ≤ chartMeasure ν ch _ :=
          measure_chart_le_chartMeasure ch hne (isClosed_robustBad hh0.le _ _ _).measurableSet
      _ ≤ ENNReal.ofReal (h ^ εT) := hbad
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg u])
  · push Not at hret
    refine ⟨univ, subset_univ _, ?_⟩
    rw [preimage_univ, inter_univ]
    exact hret.le.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.rpow_nonneg hh0.le εT]))

/-- A set of directions whose complement has small measure has measure `> 1 - u`. -/
theorem good_directions_measure {ν : Measure PlanePoint} [IsProbabilityMeasure ν] {u b : ℝ}
    {Θ : Set PlanePoint} (hu0 : 0 < u) (hb0 : 0 ≤ b) (hb : 2 * b ≤ 3 * u / 4) (hu1 : u ≤ 1)
    (hΘm : ν Θᶜ ≤ ENNReal.ofReal b + ENNReal.ofReal b) : ENNReal.ofReal (1 - u) < ν Θ := by
  have hb' : ENNReal.ofReal b + ENNReal.ofReal b ≤ ENNReal.ofReal (3 * u / 4) := by
    rw [← ENNReal.ofReal_add hb0 hb0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcov : 1 ≤ ν Θ + ν Θᶜ :=
    calc (1 : ℝ≥0∞) = ν univ := measure_univ.symm
      _ = ν (Θ ∪ Θᶜ) := by rw [union_compl_self]
      _ ≤ ν Θ + ν Θᶜ := measure_union_le _ _
  have h1 : 1 ≤ ν Θ + ENNReal.ofReal (3 * u / 4) :=
    hcov.trans (add_le_add_right (hΘm.trans hb') _)
  have h2 : 1 - ENNReal.ofReal (3 * u / 4) ≤ ν Θ := tsub_le_iff_right.2 h1
  have h3 : ENNReal.ofReal (1 - 3 * u / 4) = 1 - ENNReal.ofReal (3 * u / 4) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  calc ENNReal.ofReal (1 - u) < ENNReal.ofReal (1 - 3 * u / 4) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    _ = 1 - ENNReal.ofReal (3 * u / 4) := h3
    _ ≤ ν Θ := h2

/-- The conclusion of Theorem 1.3 for a direction that is good in one of the two charts. -/
theorem direction_robust {s : Finset PlanePoint} {δ u εT ηT : ℝ} (hδ : 0 < δ) (hu0 : 0 < u)
    {G : Set PlanePoint} (hGE : G ⊆ ballUnionOf s δ) {θ : PlanePoint} (hθn : ‖θ‖ = 1)
    (hcount : (δ * u / 4) ^ εT * (ballCells s δ).card < (assocCells s δ G).card) {B₁ B₂ : Set ℝ}
    (hB₁ : robustBad (δ * u / 4) (ballCells s δ) ((δ * u / 4) ^ εT)
      ((δ * u / 4) ^ (-ηT) * Real.sqrt ((δ * u / 4) ^ 2 * (ballCells s δ).card)) ⊆ B₁)
    (hB₂ : robustBad (δ * u / 4) ((ballCells s δ).image Prod.swap) ((δ * u / 4) ^ εT)
      ((δ * u / 4) ^ (-ηT) *
        Real.sqrt ((δ * u / 4) ^ 2 * ((ballCells s δ).image Prod.swap).card)) ⊆ B₂)
    (hgood : (θ ∈ slopeChart1.A ∧ slopeChart1.t θ ∉ B₁) ∨
      (θ ∈ slopeChart2.A ∧ slopeChart2.t θ ∉ B₂))
    (hmain : 160 * δ ^ (-(ηT / 2)) ≤ (δ * u / 4) ^ (-ηT)) :
    δ ^ (-(ηT / 2)) * (oswCoveringNumber δ (ballUnionOf s δ) : ℝ) ^ (1 / 2 : ℝ) <
      (oswCoveringNumber δ (projectionImage θ G) : ℝ) := by
  have hL : 0 < 2 * u⁻¹ := by positivity
  have hLh := dilation_eq (δ := δ) hu0
  rcases hgood with ⟨hA, ht⟩ | ⟨hA, ht⟩
  · have h0 := chart1_ne hA hθn
    have hc := slopeChart1_coord hA hθn
    have hV : (δ * u / 4) ^ (-ηT) * Real.sqrt ((δ * u / 4) ^ 2 * (ballCells s δ).card) <
        projVol (δ * u / 4) (assocCells s δ G) (θ 1 / θ 0) := by
      by_contra hle
      push Not at hle
      exact ht (hB₁ ⟨assocCells s δ G, assocCells_subset G, hcount, hle⟩)
    exact direction_conclusion hδ hu0 hGE hθn hc hV
      (volume_projection_cells_eq_chart1 hL hLh _ h0) hmain
  · have h1 := chart2_ne hA
    have hc := slopeChart2_coord hA hθn
    have hcard : ((ballCells s δ).image Prod.swap).card = (ballCells s δ).card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hcard' : ((assocCells s δ G).image Prod.swap).card = (assocCells s δ G).card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hV : (δ * u / 4) ^ (-ηT) * Real.sqrt ((δ * u / 4) ^ 2 * (ballCells s δ).card) <
        projVol (δ * u / 4) ((assocCells s δ G).image Prod.swap) (θ 0 / θ 1) := by
      by_contra hle
      push Not at hle
      refine ht (hB₂ ⟨(assocCells s δ G).image Prod.swap,
        Finset.image_subset_image (assocCells_subset G), ?_, ?_⟩)
      · rw [hcard, hcard']; exact hcount
      · rw [hcard]; exact hle
    exact direction_conclusion hδ hu0 hGE hθn hc hV
      (volume_projection_cells_eq_chart2 hL hLh _ h1) hmain

/-- The core of Theorem 1.3 and Proposition 5.2: the exponents are produced from those of the cell
theorem `robust_projection`, with `ε = ε_T / 100` and `η = η_T / 2`. -/
theorem osw_theorem13_core {α β κ : ℝ} (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hκ : 0 < κ) :
    ∃ η ε δ₀ : ℝ, 20 * ε < η ∧ OSWTheorem13Body α β κ η ε δ₀ := by
  obtain ⟨εT, ηT, δT, hεT, hεηT, hηT1, hδT, hδT1, hT⟩ :=
    robust_projection (κ := min κ 1) (β := min β 2) (a := 2 - α) (lt_min hκ one_pos)
      (min_le_right _ _) (lt_min hβ two_pos) (min_le_right _ _) (by linarith) (by linarith)
  have hηT0 : 0 < ηT := lt_of_lt_of_le hεT hεηT
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = εT / 100 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨δ₁, hδ₁, hδ₁1, hE1⟩ := eventually_le_rpow_neg 4 (show 0 < ε * α by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂1, hE2⟩ := eventually_le_rpow_neg 16384 (show 0 < εT / 2 by positivity)
  obtain ⟨δ₃, hδ₃, hδ₃1, hE3⟩ := eventually_le_rpow_neg 4 hε
  refine ⟨ηT / 2, ε, min δT (min δ₁ (min δ₂ δ₃)), by rw [hεdef]; linarith, ?_⟩
  refine ⟨by positivity, hε, by rw [hεdef]; linarith,
    lt_min hδT (lt_min hδ₁ (lt_min hδ₂ hδ₃)), (min_le_left _ _).trans hδT1, ?_⟩
  intro δ hδ hδ₀ ν E hν hEb hEset hvol
  simp only [lt_min_iff] at hδ₀
  obtain ⟨hδT', hδ₁', hδ₂', hδ₃'⟩ := hδ₀
  have hδ1 : δ ≤ 1 := (hδT'.trans_le hδT1).le
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = δ ^ ε := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hudef]; exact Real.rpow_pos_of_pos hδ _
  have hu1 : u ≤ 1 := by rw [hudef]; exact Real.rpow_le_one hδ.le hδ1 hε.le
  have hneg : δ ^ (-ε) = u⁻¹ := by rw [hudef, Real.rpow_neg hδ.le]
  have hu4 : u ≤ 1 / 4 := by
    have h := hE3 δ hδ hδ₃'
    rw [hneg] at h
    have := mul_le_mul_of_nonneg_left h hu0.le
    rw [mul_inv_cancel₀ hu0.ne'] at this
    linarith
  rw [hneg] at hν hEb hEset
  rw [← hudef]
  have hνp : IsProbabilityMeasure ν := hν.1
  obtain ⟨⟨s, rfl⟩, hF⟩ := hEset
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨ν.support, subset_rfl, ?_, ?_⟩
    · have h1 : ν ν.support = 1 :=
        (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).1
          Measure.measure_compl_support
      rw [h1]
      exact ENNReal.ofReal_lt_one.2 (by linarith)
    · intro θ _ G hG hGv
      have hG0 : G = ∅ := by simpa using hG
      rw [hG0] at hGv
      simp at hGv
  · have hh0 : 0 < δ * u / 4 := by positivity
    have hhδ : δ * u / 4 ≤ δ := by nlinarith
    have hhT : δ * u / 4 < δT := lt_of_le_of_lt hhδ hδT'
    obtain ⟨hW1, hW2, hεb⟩ := osw_numerics_cell hδ hδ1 hεT hεdef hudef hu0 (hE2 δ hδ hδ₂')
    have h4 := osw_numerics_exponent hδ hudef hu0 (hE1 δ hδ hδ₁')
    have hmain := coveringNumber_exponent_numeric hδ hδ1 hεηT hηT0 hu0 hu1 (hE2 δ hδ hδ₂')
    have hhyp : CellHyps (δ * u / 4) εT (min β 2) (2 - α) (ballCells s δ) :=
      cellHyps_ballUnion hs hδ hu0 hu1 (by linarith) hβ hEb hvol hF h4 hW1 hW2
    have hRP : ∀ (Pj : Finset (ℤ × ℤ)) (μ : Measure ℝ), IsProbabilityMeasure μ →
        CellHyps (δ * u / 4) εT (min β 2) (2 - α) Pj → μ (Icc (-1) 1)ᶜ = 0 →
        (∀ x r : ℝ, 0 < r →
          μ (ball x r) ≤ ENNReal.ofReal ((δ * u / 4) ^ (-εT) * r ^ (min κ 1))) →
        μ (robustBad (δ * u / 4) Pj ((δ * u / 4) ^ εT)
          ((δ * u / 4) ^ (-ηT) * Real.sqrt ((δ * u / 4) ^ 2 * Pj.card))) ≤
          ENNReal.ofReal ((δ * u / 4) ^ εT) := by
      intro Pj μ hμ hP hI hfr
      have := hμ
      exact hT (δ * u / 4) hh0 hhT Pj μ hP.2.1 hP.2.2.1 hP.2.2.2 hI hfr
    obtain ⟨B₁, hB₁, hB₁m⟩ := chart_bad_set hν hκ hu0 hu1 hh0 hW1 hRP slopeChart1 _ hhyp
    obtain ⟨B₂, hB₂, hB₂m⟩ := chart_bad_set hν hκ hu0 hu1 hh0 hW1 hRP slopeChart2 _ hhyp.swap
    obtain ⟨Θ, hΘs, hΘm, hΘg⟩ := exists_good_directions B₁ B₂ hB₁m hB₂m
    refine ⟨Θ, hΘs, ?_, ?_⟩
    · have hsq : u ^ 2 ≤ u / 4 := by nlinarith
      exact good_directions_measure hu0 (by positivity) (by linarith) hu1 hΘm
    · intro θ hθ G hG hGv
      have hθn : ‖θ‖ = 1 := by simpa using hν.2.1 (hΘs hθ)
      have hGE : G ⊆ ballUnionOf s δ := hG
      have hcnt := assoc_count hδ hu0 hGE hGv
      have hcount : (δ * u / 4) ^ εT * (ballCells s δ).card < (assocCells s δ G).card := by
        nlinarith [mul_le_mul_of_nonneg_right hεb (Nat.cast_nonneg (ballCells s δ).card :
          (0 : ℝ) ≤ _)]
      exact direction_robust hδ hu0 hGE hθn hcount hB₁ hB₂ (hΘg θ hθ) hmain

/-- **O'Regan–Shmerkin–Wang, Theorem 1.3, as printed.** -/
theorem osw_theorem13_printed : OSWTheorem13Printed := by
  intro α β κ hα hα2 hβ hκ
  obtain ⟨η, ε, δ₀, _, h⟩ := osw_theorem13_core hα hα2 hβ hκ
  exact ⟨η, ε, δ₀, h⟩

end Kolmogorov.PointToSet
