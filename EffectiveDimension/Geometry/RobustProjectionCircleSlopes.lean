/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionCellScaling
import Mathlib.Probability.ConditionalProbability

/-!
# From a measure on the circle to measures on slopes

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Theorem 1.3.

The cell theorem `robust_projection` is stated for measures `ν` on `[-1, 1]` and the projections
`p_t(x, y) = x + t y`.  A direction `θ` on the unit circle with `|θ₁| ≤ |θ₀|` is `θ₀` times the
direction `(1, t)` with slope `t = θ₁ / θ₀ ∈ [-1, 1]`; a direction with `|θ₀| < |θ₁|` is handled with
the roles of the coordinates exchanged.  The circle is covered by these two charts.  A chart carries
the conditional measure of the circle measure, pushed forward to slopes; the slope map is Lipschitz
inverse on each half of the chart, so the non-concentration of the circle measure passes to it with
a factor `τ⁻¹` for the mass `τ` of the chart.  The directions that are good in one of the charts have
large measure.
-/

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace Kolmogorov.PointToSet

theorem continuous_coord (i : Fin 2) : Continuous fun z : PlanePoint => z i := by
  fun_prop

theorem measurable_coord (i : Fin 2) : Measurable fun z : PlanePoint => z i :=
  (continuous_coord i).measurable

theorem chart1_ne {z : PlanePoint} (hz : |z 1| ≤ |z 0|) (hn : ‖z‖ = 1) : z 0 ≠ 0 := by
  intro h0
  have h := plane_norm_sq z
  have h1 : z 1 = 0 := by
    rw [h0, abs_zero] at hz
    exact abs_nonpos_iff.1 hz
  rw [hn, h0, h1] at h
  norm_num at h

theorem chart2_ne {z : PlanePoint} (hz : |z 0| < |z 1|) : z 1 ≠ 0 := by
  intro h1
  rw [h1, abs_zero] at hz
  exact absurd hz (not_lt.2 (abs_nonneg _))

/-- A chart of the unit circle by a slope: the part `A` of the circle, the slope `t`, and the
coordinate `c` of the direction used as the pivot. -/
structure SlopeChart where
  A : Set PlanePoint
  t : PlanePoint → ℝ
  c : PlanePoint → ℝ
  measurableSet : MeasurableSet A
  measurable_t : Measurable t
  c_ne : ∀ z ∈ A, ‖z‖ = 1 → c z ≠ 0
  bound : ∀ z ∈ A, ‖z‖ = 1 → |t z| ≤ 1
  lip : ∀ z ∈ A, ∀ z' ∈ A, ‖z‖ = 1 → ‖z'‖ = 1 → 0 < c z * c z' →
    ‖z - z'‖ ≤ 2 * |t z - t z'|

theorem chart_lip_core {a b a' b' : ℝ} (h : a ^ 2 + b ^ 2 = 1) (h' : a' ^ 2 + b' ^ 2 = 1)
    (hb : |b| ≤ |a|) (hb' : |b'| ≤ |a'|) (hpos : 0 < a * a') :
    (a - a') ^ 2 + (b - b') ^ 2 ≤ 2 * (b / a - b' / a') ^ 2 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hpos
  have ha' : a' ≠ 0 := by rintro rfl; simp at hpos
  have hb_eq : b = b / a * a := by field_simp
  have hb'_eq : b' = b' / a' * a' := by field_simp
  have ht1 : |b / a| ≤ 1 := by rw [abs_div, div_le_one (abs_pos.2 ha)]; exact hb
  have ht1' : |b' / a'| ≤ 1 := by rw [abs_div, div_le_one (abs_pos.2 ha')]; exact hb'
  generalize b / a = t at hb_eq ht1 ⊢
  generalize b' / a' = t' at hb'_eq ht1' ⊢
  have htt : |t * t'| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg t']
  have hc : 0 ≤ a * a' + b * b' := by
    have : a * a' + b * b' = (a * a') * (1 + t * t') := by rw [hb_eq, hb'_eq]; ring
    rw [this]
    exact mul_nonneg hpos.le (by linarith [neg_abs_le (t * t')])
  have hx : (a * b' - b * a') ^ 2 ≤ (t - t') ^ 2 := by
    have e : a * b' - b * a' = (a * a') * (t' - t) := by rw [hb_eq, hb'_eq]; ring
    have h1 : (a * a') ^ 2 ≤ 1 := by
      have e1 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
      have e2 : a' ^ 2 ≤ 1 := by nlinarith [sq_nonneg b']
      calc (a * a') ^ 2 = a ^ 2 * a' ^ 2 := by ring
        _ ≤ 1 * 1 := mul_le_mul e1 e2 (sq_nonneg _) zero_le_one
        _ = 1 := by norm_num
    rw [e, mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t' - t))]
  have hcx : (a * a' + b * b') ^ 2 + (a * b' - b * a') ^ 2 = 1 := by
    have : (a * a' + b * b') ^ 2 + (a * b' - b * a') ^ 2 = (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by
      ring
    rw [this, h, h']; norm_num
  have hc1 : a * a' + b * b' ≤ 1 := by nlinarith [sq_nonneg (a * b' - b * a')]
  have hL : (a - a') ^ 2 + (b - b') ^ 2 = 2 - 2 * (a * a' + b * b') := by nlinarith [h, h']
  nlinarith [mul_nonneg hc (sub_nonneg.2 hc1)]

/-- The chart `|z₁| ≤ |z₀|`, slope `z₁ / z₀`. -/
noncomputable def slopeChart1 : SlopeChart where
  A := {z | |z 1| ≤ |z 0|}
  t := fun z => z 1 / z 0
  c := fun z => z 0
  measurableSet := measurableSet_le (continuous_abs.comp (continuous_coord 1)).measurable
    (continuous_abs.comp (continuous_coord 0)).measurable
  measurable_t := (measurable_coord 1).div (measurable_coord 0)
  c_ne := fun z hz hn => chart1_ne hz hn
  bound := by
    intro z hz hn
    have h0 := chart1_ne hz hn
    show |z 1 / z 0| ≤ 1
    rw [abs_div, div_le_one (abs_pos.2 h0)]
    exact hz
  lip := by
    intro z hz z' hz' hn hn' hpos
    have h := plane_norm_sq z
    have h' := plane_norm_sq z'
    rw [hn] at h
    rw [hn'] at h'
    have key := chart_lip_core (a := z 0) (b := z 1) (a' := z' 0) (b' := z' 1)
      (by linarith) (by linarith) hz hz' hpos
    have hd := plane_norm_sq (z - z')
    simp only [PiLp.sub_apply] at hd
    apply le_of_sq_le' (by positivity)
    rw [hd]
    show _ ≤ (2 * |z 1 / z 0 - z' 1 / z' 0|) ^ 2
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (z 1 / z 0 - z' 1 / z' 0)]

/-- The chart `|z₀| < |z₁|`, slope `z₀ / z₁`. -/
noncomputable def slopeChart2 : SlopeChart where
  A := {z | |z 0| < |z 1|}
  t := fun z => z 0 / z 1
  c := fun z => z 1
  measurableSet := measurableSet_lt (continuous_abs.comp (continuous_coord 0)).measurable
    (continuous_abs.comp (continuous_coord 1)).measurable
  measurable_t := (measurable_coord 0).div (measurable_coord 1)
  c_ne := fun z hz _ => chart2_ne hz
  bound := by
    intro z hz hn
    have h1 := chart2_ne hz
    show |z 0 / z 1| ≤ 1
    rw [abs_div, div_le_one (abs_pos.2 h1)]
    exact hz.le
  lip := by
    intro z hz z' hz' hn hn' hpos
    have h := plane_norm_sq z
    have h' := plane_norm_sq z'
    rw [hn] at h
    rw [hn'] at h'
    have key := chart_lip_core (a := z 1) (b := z 0) (a' := z' 1) (b' := z' 0)
      (by linarith) (by linarith) (le_of_lt hz) (le_of_lt hz') hpos
    have hd := plane_norm_sq (z - z')
    simp only [PiLp.sub_apply] at hd
    apply le_of_sq_le' (by positivity)
    rw [hd]
    show _ ≤ (2 * |z 0 / z 1 - z' 0 / z' 1|) ^ 2
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (z 0 / z 1 - z' 0 / z' 1)]

theorem slopeChart_cover : slopeChart1.A ∪ slopeChart2.A = univ := by
  ext z
  simp only [mem_union, mem_univ, iff_true]
  change |z 1| ≤ |z 0| ∨ |z 0| < |z 1|
  exact le_or_gt _ _

theorem slopeChart1_coord {z : PlanePoint} (hz : z ∈ slopeChart1.A) (hn : ‖z‖ = 1) :
    1 / 2 ≤ |z 0| := by
  have h := plane_norm_sq z
  rw [hn] at h
  have hz' : |z 1| ≤ |z 0| := hz
  have h1 : z 1 ^ 2 ≤ z 0 ^ 2 := by
    rw [← sq_abs (z 1), ← sq_abs (z 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hz' 2
  by_contra hlt
  push Not at hlt
  have : z 0 ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
  nlinarith

theorem slopeChart2_coord {z : PlanePoint} (hz : z ∈ slopeChart2.A) (hn : ‖z‖ = 1) :
    1 / 2 ≤ |z 1| := by
  have h := plane_norm_sq z
  rw [hn] at h
  have hz' : |z 0| < |z 1| := hz
  have h1 : z 0 ^ 2 ≤ z 1 ^ 2 := by
    rw [← sq_abs (z 1), ← sq_abs (z 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hz'.le 2
  by_contra hlt
  push Not at hlt
  have : z 1 ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
  nlinarith

/-! ### Measures on slopes -/

/-- The conditional measure of the chart, pushed forward to slopes. -/
noncomputable def chartMeasure (ν : Measure PlanePoint) (ch : SlopeChart) : Measure ℝ :=
  (ProbabilityTheory.cond ν ch.A).map ch.t

theorem measure_le_of_diam {ν : Measure PlanePoint} {κ K : ℝ} (hν : oswCircleMeasure κ K ν)
    {S : Set PlanePoint} {D : ℝ} (hD : 0 < D)
    (hS : ∀ x ∈ S ∩ ν.support, ∀ y ∈ S ∩ ν.support, dist x y < D) :
    ν S ≤ ENNReal.ofReal (K * D ^ κ) := by
  have hsub : S ⊆ (S ∩ ν.support) ∪ ν.supportᶜ := by
    intro z hz
    by_cases h : z ∈ ν.support
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.measure_compl_support, add_zero]
  rcases (S ∩ ν.support).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, measure_empty]; exact bot_le
  · refine (measure_mono fun y hy => ?_).trans (hν.2.2 x hx.2 D hD)
    exact mem_ball.2 (hS y hy x hx)

theorem chartMeasure_apply {ν : Measure PlanePoint} (ch : SlopeChart) {B : Set ℝ}
    (hB : MeasurableSet B) :
    chartMeasure ν ch B = (ν ch.A)⁻¹ * ν (ch.A ∩ ch.t ⁻¹' B) := by
  rw [chartMeasure, Measure.map_apply ch.measurable_t hB, cond_apply ch.measurableSet]

theorem chartMeasure_isProbability {ν : Measure PlanePoint} [IsProbabilityMeasure ν]
    (ch : SlopeChart) (h0 : ν ch.A ≠ 0) : IsProbabilityMeasure (chartMeasure ν ch) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond ν ch.A) := cond_isProbabilityMeasure h0
  exact (Measure.isProbabilityMeasure_map_iff ch.measurable_t.aemeasurable).2 inferInstance

theorem chartMeasure_Icc {ν : Measure PlanePoint} {κ K : ℝ} (hν : oswCircleMeasure κ K ν)
    (ch : SlopeChart) : chartMeasure ν ch (Icc (-1) 1)ᶜ = 0 := by
  rw [chartMeasure_apply ch measurableSet_Icc.compl]
  have : ν (ch.A ∩ ch.t ⁻¹' (Icc (-1) 1)ᶜ) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (Measure.measure_compl_support (μ := ν))
    by_contra hs
    have hn : ‖z‖ = 1 := by
      have := hν.2.1 (not_not.1 hs)
      simpa using this
    exact hz.2 (abs_le.1 (ch.bound z hz.1 hn))
  rw [this, mul_zero]

theorem chartMeasure_ball_le {ν : Measure PlanePoint} {κ K τ : ℝ} (hν : oswCircleMeasure κ K ν)
    (hK : 0 ≤ K) (ch : SlopeChart) (hτ : 0 < τ) (hA : ENNReal.ofReal τ ≤ ν ch.A) (x : ℝ) {r : ℝ}
    (hr : 0 < r) :
    chartMeasure ν ch (ball x r) ≤ ENNReal.ofReal (τ⁻¹ * (2 * (K * (4 * r) ^ κ))) := by
  rw [chartMeasure_apply ch measurableSet_ball]
  have hinv : (ν ch.A)⁻¹ ≤ ENNReal.ofReal τ⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hτ]
    exact ENNReal.inv_le_inv.2 hA
  have hKr : 0 ≤ K * (4 * r) ^ κ := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  set S := ch.A ∩ ch.t ⁻¹' ball x r with hS
  have hdiam : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ν {z ∈ S | 0 < ε * ch.c z} ≤ ENNReal.ofReal (K * (4 * r) ^ κ) := by
    intro ε hε
    refine measure_le_of_diam hν (by positivity) ?_
    rintro y ⟨⟨⟨hyA, hyB⟩, hy0⟩, hys⟩ z ⟨⟨⟨hzA, hzB⟩, hz0⟩, hzs⟩
    have hyn : ‖y‖ = 1 := by simpa using hν.2.1 hys
    have hzn : ‖z‖ = 1 := by simpa using hν.2.1 hzs
    have hpos : 0 < ch.c y * ch.c z := by
      rcases hε with rfl | rfl
      · simp only [one_mul] at hy0 hz0; exact mul_pos hy0 hz0
      · have := mul_pos hy0 hz0
        nlinarith
    have h1 := ch.lip y hyA z hzA hyn hzn hpos
    have h2 : |ch.t y - ch.t z| < 2 * r := by
      have a1 := mem_ball.1 hyB
      have a2 := mem_ball.1 hzB
      rw [Real.dist_eq] at a1 a2
      calc |ch.t y - ch.t z| = |(ch.t y - x) - (ch.t z - x)| := by ring_nf
        _ ≤ |ch.t y - x| + |ch.t z - x| := abs_sub _ _
        _ < 2 * r := by linarith
    rw [dist_eq_norm]
    linarith
  have hsub : S ⊆ {z ∈ S | 0 < 1 * ch.c z} ∪ {z ∈ S | 0 < (-1) * ch.c z} ∪ ν.supportᶜ := by
    intro z hz
    by_cases hs : z ∈ ν.support
    · have hn : ‖z‖ = 1 := by simpa using hν.2.1 hs
      have hne := ch.c_ne z hz.1 hn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr ⟨hz, by linarith⟩)
      · exact Or.inl (Or.inl ⟨hz, by linarith⟩)
    · exact Or.inr hs
  have hS2 : ν S ≤ ENNReal.ofReal (2 * (K * (4 * r) ^ κ)) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.measure_compl_support, add_zero]
    refine (measure_union_le _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (K * (4 * r) ^ κ) + ENNReal.ofReal (K * (4 * r) ^ κ) :=
          add_le_add (hdiam 1 (Or.inl rfl)) (hdiam (-1) (Or.inr rfl))
      _ = ENNReal.ofReal (2 * (K * (4 * r) ^ κ)) := by
        rw [← two_mul, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]; simp
  calc (ν ch.A)⁻¹ * ν S ≤ ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (2 * (K * (4 * r) ^ κ)) :=
        mul_le_mul' hinv hS2
    _ = ENNReal.ofReal (τ⁻¹ * (2 * (K * (4 * r) ^ κ))) :=
        (ENNReal.ofReal_mul (inv_nonneg.2 hτ.le)).symm

theorem measure_chart_le_chartMeasure {ν : Measure PlanePoint} [IsProbabilityMeasure ν]
    (ch : SlopeChart) (h0 : ν ch.A ≠ 0) {B : Set ℝ} (hB : MeasurableSet B) :
    ν (ch.A ∩ ch.t ⁻¹' B) ≤ chartMeasure ν ch B := by
  rw [chartMeasure_apply ch hB]
  have hne : ν ch.A ≠ ⊤ := measure_ne_top ν _
  calc ν (ch.A ∩ ch.t ⁻¹' B) = ν ch.A * ((ν ch.A)⁻¹ * ν (ch.A ∩ ch.t ⁻¹' B)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hne, one_mul]
    _ ≤ 1 * ((ν ch.A)⁻¹ * ν (ch.A ∩ ch.t ⁻¹' B)) := by gcongr; exact prob_le_one
    _ = _ := one_mul _

/-- The directions that are good in one of the two charts have large measure. -/
theorem exists_good_directions {ν : Measure PlanePoint} (B₁ B₂ : Set ℝ) {b : ℝ≥0∞}
    (h₁ : ν (slopeChart1.A ∩ slopeChart1.t ⁻¹' B₁) ≤ b)
    (h₂ : ν (slopeChart2.A ∩ slopeChart2.t ⁻¹' B₂) ≤ b) :
    ∃ Θ : Set PlanePoint, Θ ⊆ ν.support ∧ ν Θᶜ ≤ b + b ∧
      ∀ θ ∈ Θ, (θ ∈ slopeChart1.A ∧ slopeChart1.t θ ∉ B₁) ∨
        (θ ∈ slopeChart2.A ∧ slopeChart2.t θ ∉ B₂) := by
  refine ⟨ν.support ∩ ((slopeChart1.A ∩ slopeChart1.t ⁻¹' B₁ᶜ) ∪
    (slopeChart2.A ∩ slopeChart2.t ⁻¹' B₂ᶜ)), inter_subset_left, ?_, ?_⟩
  · have hsub : (ν.support ∩ ((slopeChart1.A ∩ slopeChart1.t ⁻¹' B₁ᶜ) ∪
        (slopeChart2.A ∩ slopeChart2.t ⁻¹' B₂ᶜ)))ᶜ ⊆
        ν.supportᶜ ∪ ((slopeChart1.A ∩ slopeChart1.t ⁻¹' B₁) ∪
          (slopeChart2.A ∩ slopeChart2.t ⁻¹' B₂)) := by
      intro z hz
      by_cases hs : z ∈ ν.support
      · right
        have hcov : z ∈ slopeChart1.A ∪ slopeChart2.A := by rw [slopeChart_cover]; trivial
        rcases hcov with h1 | h2
        · left
          refine ⟨h1, ?_⟩
          by_contra hn
          exact hz ⟨hs, Or.inl ⟨h1, hn⟩⟩
        · right
          refine ⟨h2, ?_⟩
          by_contra hn
          exact hz ⟨hs, Or.inr ⟨h2, hn⟩⟩
      · exact Or.inl hs
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.measure_compl_support, zero_add]
    exact (measure_union_le _ _).trans (add_le_add h₁ h₂)
  · rintro θ ⟨_, h | h⟩
    · exact Or.inl ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.1, h.2⟩

end Kolmogorov.PointToSet
