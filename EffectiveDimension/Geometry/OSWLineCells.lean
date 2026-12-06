/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWLineChartTransport
import EffectiveDimension.Geometry.OSWPointCells

/-!
# Dyadic parameter cells of lines

Orponen–Shmerkin–Wang, arXiv:2209.00348, deduction of Theorem 2.7. A line of the closed
`δ`-neighbourhood of the unit ball has a chart `c`, a slope `m ∈ [-1, 1]` and an intercept `b`,
`|b| ≤ 4`, in that chart. Its cell at level `N` is `(c, T₁, T₂)` with
`T₁ = min ⌊m 2^N⌋ (2^N - 1)` and `T₂ = ⌊(b + 2 - 2m) / 4 · 2^N⌋`, the parameters of the line in the
normalization `x ↦ (x + 2) / 4` of the plane.

* `oswLineCell_osNear`: a point of the neighbourhood is near-incident to the cell of the line, with
  constant `260` (the hypothesis of `osw_thm_27`);
* `oswLineDist_le_of_coarse_eq`: lines with a common coarse cell are close in `oswLineDist`;
* `oswLineCell_card_le`: the lines of a ball of radius `δ` meet at most `2 · 20481²` cells.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The slope cell of a slope `m`: `⌊m 2^N⌋`, truncated to `2^N - 1`. -/
def oswSlopeCell (N : ℕ) (m : ℝ) : ℤ := min ⌊m * 2 ^ N⌋ (2 ^ N - 1)

/-- The intercept cell of a line of slope `m` and intercept `b`. -/
def oswInterceptCell (N : ℕ) (m b : ℝ) : ℤ := ⌊(b + 2 - 2 * m) / 4 * 2 ^ N⌋

/-- The cell of a line: its chart and its slope and intercept cells. -/
def oswLineCell (N : ℕ) (L : OSWAffineLine) : Bool × (ℤ × ℤ) :=
  (oswLineChart L, (oswSlopeCell N (oswLineSlope L),
    oswInterceptCell N (oswLineSlope L) (oswLineIntercept L)))

/-- The coarse class of a cell: the chart and the level-`m` ancestor of the parameters. -/
def oswCoarse (m N : ℕ) (i : Bool × (ℤ × ℤ)) : Bool × (ℤ × ℤ) := (i.1, osAnc m N i.2)

/-- The lines with a point of the unit ball in their closed `δ`-neighbourhood. -/
def OSWNearBall (δ : ℝ) : Set OSWAffineLine :=
  {L | ∃ x : PlanePoint, ‖x‖ ≤ 1 ∧ x ∈ oswMetricTube δ L}

theorem oswLineDist_comm (L M : OSWAffineLine) : oswLineDist L M = oswLineDist M L := by
  unfold oswLineDist
  rw [norm_sub_rev, norm_sub_rev L.offset]

theorem oswLineDist_triangle (L M K : OSWAffineLine) :
    oswLineDist L K ≤ oswLineDist L M + oswLineDist M K := by
  unfold oswLineDist
  have h1 := norm_sub_le_norm_sub_add_norm_sub (L.direction.starProjection)
    (M.direction.starProjection) (K.direction.starProjection)
  have h2 := norm_sub_le_norm_sub_add_norm_sub L.offset M.offset K.offset
  linarith

theorem oswLineDist_nonneg (L M : OSWAffineLine) : 0 ≤ oswLineDist L M := by
  unfold oswLineDist
  positivity

/-! ### Cells of slopes and intercepts -/

theorem oswSlopeCell_bounds (N : ℕ) {m : ℝ} (hm : |m| ≤ 1) :
    ((oswSlopeCell N m : ℤ) : ℝ) ≤ m * 2 ^ N ∧ m * 2 ^ N ≤ (oswSlopeCell N m : ℝ) + 1 := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have hm1 := abs_le.mp hm
  unfold oswSlopeCell
  constructor
  · exact (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le _)
  · rcases le_total ⌊m * 2 ^ N⌋ (2 ^ N - 1) with h | h
    · rw [min_eq_left h]
      exact (Int.lt_floor_add_one _).le
    · rw [min_eq_right h]
      push_cast
      have := mul_le_mul_of_nonneg_right hm1.2 hW.le
      linarith

theorem oswSlopeCell_ok (N : ℕ) {m : ℝ} (hm : |m| ≤ 1) :
    -(2 : ℤ) ^ N ≤ oswSlopeCell N m ∧ oswSlopeCell N m < 2 ^ N := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have hm1 := abs_le.mp hm
  have h1 : (1 : ℤ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  unfold oswSlopeCell
  constructor
  · refine le_min (Int.le_floor.mpr ?_) (by linarith)
    have := mul_le_mul_of_nonneg_right hm1.1 hW.le
    push_cast
    linarith
  · exact (min_le_right _ _).trans_lt (by linarith)

theorem oswInterceptCell_bounds (N : ℕ) (m b : ℝ) :
    ((oswInterceptCell N m b : ℤ) : ℝ) ≤ (b + 2 - 2 * m) / 4 * 2 ^ N ∧
      (b + 2 - 2 * m) / 4 * 2 ^ N < (oswInterceptCell N m b : ℝ) + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-! ### Incidence -/

theorem incidence_real {W m b y0 y1 δ t1 t2 P0 P1 : ℝ} (hW : 0 < W) (hm : |m| ≤ 1)
    (hP0 : P0 ≤ (y0 + 2) / 4 * W) (hP0' : (y0 + 2) / 4 * W < P0 + 1)
    (hP1 : P1 ≤ (y1 + 2) / 4 * W) (hP1' : (y1 + 2) / 4 * W < P1 + 1)
    (hP0n : 0 ≤ P0) (hP0W : P0 ≤ W)
    (ht1 : t1 ≤ m * W) (ht1' : m * W ≤ t1 + 1)
    (ht2 : t2 ≤ (b + 2 - 2 * m) / 4 * W) (ht2' : (b + 2 - 2 * m) / 4 * W < t2 + 1)
    (hres : |y1 - m * y0 - b| ≤ 2 * δ) (hδ : δ * W ≤ 512) :
    |t1 * P0 + t2 * W - P1 * W| ≤ 260 * W := by
  have hμ : |m * W| ≤ W := by
    rw [abs_mul, abs_of_pos hW]; exact mul_le_of_le_one_left hW.le hm
  have A : |(t1 - m * W) * P0| ≤ W := by
    rw [abs_mul]
    have h1 : |t1 - m * W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |P0| ≤ W := by rw [abs_of_nonneg hP0n]; exact hP0W
    calc |t1 - m * W| * |P0| ≤ 1 * W := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = W := one_mul W
  have B : |m * W * (P0 - (y0 + 2) / 4 * W)| ≤ W := by
    rw [abs_mul]
    have h1 : |P0 - (y0 + 2) / 4 * W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |m * W| * |P0 - (y0 + 2) / 4 * W| ≤ W * 1 := mul_le_mul hμ h1 (abs_nonneg _) hW.le
      _ = W := mul_one W
  have C : |(t2 - (b + 2 - 2 * m) / 4 * W) * W| ≤ W := by
    rw [abs_mul, abs_of_pos hW]
    have h1 : |t2 - (b + 2 - 2 * m) / 4 * W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |t2 - (b + 2 - 2 * m) / 4 * W| * W ≤ 1 * W := mul_le_mul_of_nonneg_right h1 hW.le
      _ = W := one_mul W
  have D : |(P1 - (y1 + 2) / 4 * W) * W| ≤ W := by
    rw [abs_mul, abs_of_pos hW]
    have h1 : |P1 - (y1 + 2) / 4 * W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |P1 - (y1 + 2) / 4 * W| * W ≤ 1 * W := mul_le_mul_of_nonneg_right h1 hW.le
      _ = W := one_mul W
  have I : |m * W * ((y0 + 2) / 4 * W) + (b + 2 - 2 * m) / 4 * W * W - (y1 + 2) / 4 * W * W|
      ≤ 256 * W := by
    have e : m * W * ((y0 + 2) / 4 * W) + (b + 2 - 2 * m) / 4 * W * W - (y1 + 2) / 4 * W * W
        = -(W * W * (y1 - m * y0 - b)) / 4 := by ring
    rw [e]
    have hR := abs_le.mp hres
    have h5 := mul_nonneg (mul_self_nonneg W) (sub_nonneg.2 hR.2)
    have h6 := mul_nonneg (mul_self_nonneg W) (sub_nonneg.2 hR.1)
    have h7 := mul_le_mul_of_nonneg_left hδ hW.le
    rw [abs_le]
    constructor <;> nlinarith
  have e : t1 * P0 + t2 * W - P1 * W =
      (t1 - m * W) * P0 + m * W * (P0 - (y0 + 2) / 4 * W) +
        (t2 - (b + 2 - 2 * m) / 4 * W) * W - (P1 - (y1 + 2) / 4 * W) * W +
        (m * W * ((y0 + 2) / 4 * W) + (b + 2 - 2 * m) / 4 * W * W - (y1 + 2) / 4 * W * W) := by
    ring
  rw [e]
  have A' := abs_le.mp A
  have B' := abs_le.mp B
  have C' := abs_le.mp C
  have D' := abs_le.mp D
  have I' := abs_le.mp I
  rw [abs_le]
  constructor <;> linarith [A'.1, A'.2, B'.1, B'.2, C'.1, C'.2, D'.1, D'.2, I'.1, I'.2]

/-- Near-incidence of a point with the cell of a line, from the vertical residual. -/
theorem osNear_of_vertical_gap {N : ℕ} {m b δ : ℝ} {y : PlanePoint} (hm : |m| ≤ 1) (hy : ‖y‖ ≤ 1)
    (hres : |y 1 - m * y 0 - b| ≤ 2 * δ) (hδ : δ * 2 ^ N ≤ 512) :
    osNear N 260 (oswPtCell N y) (oswSlopeCell N m, oswInterceptCell N m b) := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have hu := oswPtCell_unit (N := N) hy
  obtain ⟨ht1, ht1'⟩ := oswSlopeCell_bounds N hm
  obtain ⟨ht2, ht2'⟩ := oswInterceptCell_bounds N m b
  have hP0n : (0 : ℝ) ≤ ((oswPtCell N y).1 : ℝ) := by exact_mod_cast hu.1
  have hP0lt : ((oswPtCell N y).1 : ℝ) < 2 ^ N := by exact_mod_cast hu.2.1
  have key : |((oswSlopeCell N m : ℤ) : ℝ) * ((oswPtCell N y).1 : ℝ) +
      ((oswInterceptCell N m b : ℤ) : ℝ) * 2 ^ N - ((oswPtCell N y).2 : ℝ) * 2 ^ N| ≤ 260 * 2 ^ N :=
    incidence_real (W := 2 ^ N) (y0 := y 0) (y1 := y 1) hW hm
      (Int.floor_le ((y 0 + 2) / 4 * 2 ^ N)) (Int.lt_floor_add_one ((y 0 + 2) / 4 * 2 ^ N))
      (Int.floor_le ((y 1 + 2) / 4 * 2 ^ N)) (Int.lt_floor_add_one ((y 1 + 2) / 4 * 2 ^ N))
      hP0n hP0lt.le ht1 ht1' ht2 ht2' hres hδ
  unfold osNear
  exact_mod_cast key

theorem oswPtCell_chartIso (N : ℕ) (c : Bool) (x : PlanePoint) :
    oswPtCell N (oswChartIso c x) = osChartPt c (oswPtCell N x) := by
  cases c <;> simp [oswPtCell, osChartPt]

theorem oswLine_chart_data {L L' : OSWAffineLine} (hc : oswLineChart L = oswLineChart L') :
    OSWChart0 (L.map (oswChartIso (oswLineChart L))) (oswLineSlope L) ∧
    OSWChart0 (L'.map (oswChartIso (oswLineChart L))) (oswLineSlope L') ∧
    oswIntercept (L.map (oswChartIso (oswLineChart L))) (oswLineSlope L) = oswLineIntercept L ∧
    oswIntercept (L'.map (oswChartIso (oswLineChart L))) (oswLineSlope L') = oswLineIntercept L' := by
  refine ⟨oswLineSlope_spec L, ?_, rfl, ?_⟩
  · rw [hc]; exact oswLineSlope_spec L'
  · rw [hc]; rfl

theorem oswLineIntercept_abs_le {δ : ℝ} (hδ : δ ≤ 1) {L : OSWAffineLine}
    (hL : L ∈ OSWNearBall δ) : |oswLineIntercept L| ≤ 4 := by
  obtain ⟨x, hx, hxt⟩ := hL
  have hn : ‖oswChartIso (oswLineChart L) x‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hx
  exact (oswLineSlope_spec L).intercept_abs_le
    (map_mem_oswMetricTube (oswChartIso (oswLineChart L)) hxt) hn hδ

/-- A point of the closed `δ`-neighbourhood of a line of the neighbourhood of the ball is
near-incident to the cell of the line, as in the hypothesis of `osw_thm_27`. -/
theorem oswLineCell_osNear {N : ℕ} {δ : ℝ} {L : OSWAffineLine} {x : PlanePoint}
    (hx : x ∈ oswMetricTube δ L) (hxn : ‖x‖ ≤ 1) (hδ : δ * 2 ^ N ≤ 512) :
    OSSlopeOK N (oswLineCell N L).2 ∧
      osNear N 260 (osChartPt (oswLineCell N L).1 (oswPtCell N x)) (oswLineCell N L).2 := by
  have hσ := map_mem_oswMetricTube (oswChartIso (oswLineChart L)) hx
  have hres := (oswLineSlope_spec L).tube_resid hσ
  have hn : ‖oswChartIso (oswLineChart L) x‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hxn
  refine ⟨oswSlopeCell_ok N (oswLineSlope_spec L).1, ?_⟩
  have := osNear_of_vertical_gap (N := N) (oswLineSlope_spec L).1 hn hres hδ
  rw [oswPtCell_chartIso] at this
  exact this

/-! ### Distance of lines from their cells -/

theorem OSWChart0.dist_mul_le {N : ℕ} {M M' : OSWAffineLine} {m m' k : ℝ} (hM : OSWChart0 M m)
    (hM' : OSWChart0 M' m') (hb : |oswIntercept M m| ≤ 4) (hb' : |oswIntercept M' m'| ≤ 4)
    (h1 : |((oswSlopeCell N m : ℤ) : ℝ) - (oswSlopeCell N m' : ℤ)| ≤ k)
    (h2 : |((oswInterceptCell N m (oswIntercept M m) : ℤ) : ℝ) -
      (oswInterceptCell N m' (oswIntercept M' m') : ℤ)| ≤ k) :
    oswLineDist M M' * 2 ^ N ≤ 168 * (k + 1) := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  obtain ⟨a1, a2⟩ := oswSlopeCell_bounds N hM.1
  obtain ⟨a1', a2'⟩ := oswSlopeCell_bounds N hM'.1
  obtain ⟨c1, c2⟩ := oswInterceptCell_bounds N m (oswIntercept M m)
  obtain ⟨c1', c2'⟩ := oswInterceptCell_bounds N m' (oswIntercept M' m')
  have hm : |m - m'| * 2 ^ N ≤ k + 1 := by
    have e : |m - m'| * 2 ^ N = |m * 2 ^ N - m' * 2 ^ N| := by
      rw [← sub_mul, abs_mul, abs_of_pos hW]
    rw [e, abs_le]
    have := abs_le.mp h1
    constructor <;> linarith [this.1, this.2]
  have hq : |(oswIntercept M m + 2 - 2 * m) / 4 * 2 ^ N -
      (oswIntercept M' m' + 2 - 2 * m') / 4 * 2 ^ N| ≤ k + 1 := by
    rw [abs_le]
    have := abs_le.mp h2
    constructor <;> linarith [this.1, this.2]
  have hb2 : |oswIntercept M m - oswIntercept M' m'| * 2 ^ N ≤ 6 * (k + 1) := by
    have e : (oswIntercept M m - oswIntercept M' m') * 2 ^ N =
        4 * ((oswIntercept M m + 2 - 2 * m) / 4 * 2 ^ N -
          (oswIntercept M' m' + 2 - 2 * m') / 4 * 2 ^ N) + 2 * ((m - m') * 2 ^ N) := by ring
    have e2 : |oswIntercept M m - oswIntercept M' m'| * 2 ^ N =
        |(oswIntercept M m - oswIntercept M' m') * 2 ^ N| := by
      rw [abs_mul, abs_of_pos hW]
    rw [e2, e]
    have hm' : |(m - m') * 2 ^ N| ≤ k + 1 := by
      rw [abs_mul, abs_of_pos hW]; exact hm
    have t1 := abs_le.mp hq
    have t2 := abs_le.mp hm'
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have hd := hM.oswLineDist_le hM' hb hb'
  have := mul_le_mul_of_nonneg_right hd hW.le
  nlinarith

theorem OSWChart0.cells_le_of_dist {N : ℕ} {M M' : OSWAffineLine} {m m' δ : ℝ}
    (hM : OSWChart0 M m) (hM' : OSWChart0 M' m') (hb' : |oswIntercept M' m'| ≤ 4)
    (hd : oswLineDist M M' ≤ 2 * δ) (hδ : δ * 2 ^ N ≤ 512) :
    |oswSlopeCell N m - oswSlopeCell N m'| ≤ 10240 ∧
      |oswInterceptCell N m (oswIntercept M m) - oswInterceptCell N m' (oswIntercept M' m')|
        ≤ 10240 := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have hp := hM.param_le hM' hb'
  have hmb : |m - m'| + |oswIntercept M m - oswIntercept M' m'| ≤ 20 * δ := by linarith
  have h0 := abs_nonneg (m - m')
  have h0' := abs_nonneg (oswIntercept M m - oswIntercept M' m')
  have hδW : 20 * δ * 2 ^ N ≤ 10240 := by nlinarith
  have hm : |m * 2 ^ N - m' * 2 ^ N| ≤ ((10240 : ℕ) : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_pos hW]
    push_cast
    have := mul_le_mul_of_nonneg_right (show |m - m'| ≤ 20 * δ by linarith) hW.le
    linarith
  have hq : |(oswIntercept M m + 2 - 2 * m) / 4 * 2 ^ N -
      (oswIntercept M' m' + 2 - 2 * m') / 4 * 2 ^ N| ≤ ((10240 : ℕ) : ℝ) := by
    have e : (oswIntercept M m + 2 - 2 * m) / 4 * 2 ^ N -
        (oswIntercept M' m' + 2 - 2 * m') / 4 * 2 ^ N =
        ((oswIntercept M m - oswIntercept M' m') - 2 * (m - m')) / 4 * 2 ^ N := by ring
    rw [e, abs_mul, abs_of_pos hW, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    push_cast
    have t := abs_sub (oswIntercept M m - oswIntercept M' m') (2 * (m - m'))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t
    have := mul_le_mul_of_nonneg_right
      (show |oswIntercept M m - oswIntercept M' m' - 2 * (m - m')| ≤ 40 * δ by linarith) hW.le
    nlinarith
  refine ⟨?_, abs_floor_sub_floor_le_of_abs_le hq⟩
  have h3 := abs_min_sub_min_le_max ⌊m * 2 ^ N⌋ ((2 : ℤ) ^ N - 1) ⌊m' * 2 ^ N⌋ ((2 : ℤ) ^ N - 1)
  simp only [sub_self, abs_zero] at h3
  rw [max_eq_left (abs_nonneg _)] at h3
  exact h3.trans (by simpa using abs_floor_sub_floor_le_of_abs_le hm)

theorem oswLineDist_le_of_coarse_eq {N m : ℕ} (hm : m ≤ N) {δ : ℝ} (hδ : δ ≤ 1) {L L' : OSWAffineLine}
    (hL : L ∈ OSWNearBall δ) (hL' : L' ∈ OSWNearBall δ)
    (h : oswCoarse m N (oswLineCell N L) = oswCoarse m N (oswLineCell N L')) :
    oswLineDist L L' ≤ 168 * FrostmanDyadic.side m := by
  have hc : oswLineChart L = oswLineChart L' := congrArg Prod.fst h
  have hanc : osAnc m N (oswLineCell N L).2 = osAnc m N (oswLineCell N L').2 :=
    congrArg Prod.snd h
  obtain ⟨d1, d2, d3, d4⟩ := oswLine_chart_data hc
  have hb := oswLineIntercept_abs_le hδ hL
  have hb' := oswLineIntercept_abs_le hδ hL'
  rw [osAnc_eq, osAnc_eq] at hanc
  have hK : (0 : ℤ) < 2 ^ (N - m) := by positivity
  have c1 := abs_sub_lt_of_ediv_eq hK (congrArg Prod.fst hanc)
  have c2 := abs_sub_lt_of_ediv_eq hK (congrArg Prod.snd hanc)
  have c1' : |(oswSlopeCell N (oswLineSlope L) : ℤ) - oswSlopeCell N (oswLineSlope L')| ≤
      2 ^ (N - m) - 1 := Int.le_sub_one_of_lt c1
  have c2' : |oswInterceptCell N (oswLineSlope L) (oswLineIntercept L) -
      oswInterceptCell N (oswLineSlope L') (oswLineIntercept L')| ≤ 2 ^ (N - m) - 1 :=
    Int.le_sub_one_of_lt c2
  have r1 : |((oswSlopeCell N (oswLineSlope L) : ℤ) : ℝ) - (oswSlopeCell N (oswLineSlope L') : ℤ)|
      ≤ (2 : ℝ) ^ (N - m) - 1 := by exact_mod_cast c1'
  have r2 : |((oswInterceptCell N (oswLineSlope L) (oswLineIntercept L) : ℤ) : ℝ) -
      (oswInterceptCell N (oswLineSlope L') (oswLineIntercept L') : ℤ)| ≤ (2 : ℝ) ^ (N - m) - 1 := by
    exact_mod_cast c2'
  rw [← d3] at r2 hb
  rw [← d4] at r2 hb'
  have key := OSWChart0.dist_mul_le (N := N) d1 d2 hb hb' r1 r2
  rw [← oswLineDist_map (oswChartIso (oswLineChart L)) L L']
  have hnn := oswLineDist_nonneg (L.map (oswChartIso (oswLineChart L))) (L'.map (oswChartIso (oswLineChart L)))
  have := abs_le_side_of_mul_le hm (u := oswLineDist (L.map (oswChartIso (oswLineChart L)))
    (L'.map (oswChartIso (oswLineChart L)))) (c := 168) (by rw [abs_of_nonneg hnn]; linarith)
  rwa [abs_of_nonneg hnn] at this

theorem oswLineCell_dist_le_of_eq {N : ℕ} {δ : ℝ} (hδ : δ ≤ 1) {L L' : OSWAffineLine}
    (hL : L ∈ OSWNearBall δ) (hL' : L' ∈ OSWNearBall δ)
    (h : oswLineCell N L = oswLineCell N L') :
    oswLineDist L L' ≤ 168 * FrostmanDyadic.side N := by
  refine oswLineDist_le_of_coarse_eq le_rfl hδ hL hL' ?_
  simp only [oswCoarse, osAnc_self, h]

theorem oswLineCell_close {N : ℕ} {δ : ℝ} (hδ : δ ≤ 1) (hδ' : δ * 2 ^ N ≤ 512) {L L' : OSWAffineLine}
    (hL' : L' ∈ OSWNearBall δ) (hc : oswLineChart L = oswLineChart L')
    (hd : oswLineDist L L' ≤ 2 * δ) :
    |(oswLineCell N L).2.1 - (oswLineCell N L').2.1| ≤ 10240 ∧
      |(oswLineCell N L).2.2 - (oswLineCell N L').2.2| ≤ 10240 := by
  obtain ⟨d1, d2, d3, d4⟩ := oswLine_chart_data hc
  have hb' := oswLineIntercept_abs_le hδ hL'
  rw [← d4] at hb'
  have hd' : oswLineDist (L.map (oswChartIso (oswLineChart L))) (L'.map (oswChartIso (oswLineChart L)))
      ≤ 2 * δ := by rwa [oswLineDist_map]
  have := OSWChart0.cells_le_of_dist (N := N) d1 d2 hb' hd' hδ'
  rw [d3, d4] at this
  exact this

theorem oswLineCell_card_le {N : ℕ} {δ : ℝ} (hδ : δ ≤ 1) (hδ' : δ * 2 ^ N ≤ 512)
    (z : OSWAffineLine) (F' : Finset (Bool × (ℤ × ℤ)))
    (h : ∀ i ∈ F', ∃ a ∈ OSWNearBall δ, oswLineCell N a = i ∧ oswLineDist z a ≤ δ) :
    F'.card ≤ 2 * (2 * 10240 + 1) ^ 2 := by
  classical
  have pair : ∀ i ∈ F', ∀ j ∈ F', i.1 = j.1 →
      |i.2.1 - j.2.1| ≤ ((10240 : ℕ) : ℤ) ∧ |i.2.2 - j.2.2| ≤ ((10240 : ℕ) : ℤ) := by
    intro i hi j hj hij
    obtain ⟨a, ha, rfl, haz⟩ := h i hi
    obtain ⟨a', ha', rfl, ha'z⟩ := h j hj
    have hc : oswLineChart a = oswLineChart a' := hij
    have hd : oswLineDist a a' ≤ 2 * δ := by
      have := oswLineDist_triangle a z a'
      rw [oswLineDist_comm a z] at this
      linarith
    simpa using oswLineCell_close hδ hδ' ha' hc hd
  have hsplit : ∀ c : Bool, (F'.filter (fun i => i.1 = c)).card ≤ (2 * 10240 + 1) ^ 2 := by
    intro c
    have hinj : Set.InjOn Prod.snd (↑(F'.filter (fun i => i.1 = c)) : Set (Bool × (ℤ × ℤ))) := by
      intro i hi j hj hij
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hj).2
      exact Prod.ext (h1.trans h2.symm) hij
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le_of_close_box (B := 10240) ?_
    intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    have hi'' := Finset.mem_filter.mp hi'
    have hj'' := Finset.mem_filter.mp hj'
    simpa using pair i' hi''.1 j' hj''.1 (hi''.2.trans hj''.2.symm)
  have := Finset.card_filter_add_card_filter_not (s := F') (fun i => i.1 = false)
  have e : F'.filter (fun i => ¬ i.1 = false) = F'.filter (fun i => i.1 = true) :=
    Finset.filter_congr fun i _ => by simp
  rw [e] at this
  have := hsplit false
  have := hsplit true
  nlinarith

/-- The cells of lines of the neighbourhood of the ball lie in a finite box. -/
theorem oswLineCell_mem_box {N : ℕ} {δ : ℝ} (hδ : δ ≤ 1) {L : OSWAffineLine}
    (hL : L ∈ OSWNearBall δ) :
    oswLineCell N L ∈ (Finset.univ : Finset Bool) ×ˢ
      (Finset.Icc (-(2 : ℤ) ^ N) (2 ^ N) ×ˢ Finset.Icc (-(2 : ℤ) ^ N) (2 * 2 ^ N)) := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have hb := abs_le.mp (oswLineIntercept_abs_le hδ hL)
  have hm := abs_le.mp (oswLineSlope_spec L).1
  have hs := oswSlopeCell_ok N (oswLineSlope_spec L).1
  have h1 : (0 : ℝ) < 2 ^ N := hW
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_Icc.mpr ⟨hs.1, hs.2.le⟩
  · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · refine Int.le_floor.mpr ?_
      push_cast
      have : -1 ≤ (oswLineIntercept L + 2 - 2 * oswLineSlope L) / 4 := by linarith
      have := mul_le_mul_of_nonneg_right this hW.le
      linarith
    · have hle := Int.floor_le ((oswLineIntercept L + 2 - 2 * oswLineSlope L) / 4 * 2 ^ N)
      have : (oswLineIntercept L + 2 - 2 * oswLineSlope L) / 4 ≤ 2 := by linarith
      have := mul_le_mul_of_nonneg_right this hW.le
      have h3 : ((oswInterceptCell N (oswLineSlope L) (oswLineIntercept L) : ℤ) : ℝ) ≤
          ((2 * 2 ^ N : ℤ) : ℝ) := by
        push_cast
        unfold oswInterceptCell
        linarith
      exact_mod_cast h3

end

end Kolmogorov.PointToSet
