/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWSlopeTail
import EffectiveDimension.Distance.OSWFourierResolution

/-! # Line-spectrum energy on a weighted slope shell -/

namespace EffectiveDimension

open Set MeasureTheory Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

private theorem charFun_chart_scale (ν : Measure (ℝ × ℝ)) (t a : ℝ) :
    (∫ x : ℝ × ℝ, lineFrequencyPhase (-t/(2*Real.pi)) (x.2-(-a)*x.1) ∂ν) =
      charFun (ν.map oswBandPlane) (oswBandPlane (t*a,t)) := by
  rw [integral_lineFrequencyPhase_eq_charFun]
  have hn : (2*Real.pi) ≠ 0 := by positivity
  have h₁ : 2*Real.pi*((-t/(2*Real.pi))*(-a)) = t*a := by field_simp
  have h₂ : -(2*Real.pi*(-t/(2*Real.pi))) = t := by field_simp
  rw [h₁, h₂]

private theorem profile_energy_eq (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) (t a : ℝ) :
      ENNReal.ofReal (‖lineFrequencyHorizontalProfile m K ν (-t/(2*Real.pi)) (-a)‖^2) =
        (ENNReal.ofReal (‖m (-t/(2*Real.pi))‖^2) * ENNReal.ofReal (‖(𝓕⁻ K : 𝓢(ℝ, ℂ)) (-a)‖^2)) *
          ENNReal.ofReal (‖charFun (ν.map oswBandPlane) (oswBandPlane (t*a,t))‖^2) := by
  rw [lineFrequencyHorizontalProfile, charFun_chart_scale, norm_mul, norm_mul,
      mul_pow, mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

private theorem cutoff_bound (G : 𝓢(ℝ, ℂ)) (N : ℕ) {L a : ℝ} (hL : 0 < L)
    (ha : L ≤ |a|) :
    ENNReal.ofReal (‖G (-a)‖^2) ≤
      ENNReal.ofReal ((SchwartzMap.seminorm ℝ N 0 G / L^N)^2) := by
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (le_div_iff₀ (pow_pos hL _)).2
    have hh : L ≤ ‖-a‖ := by
      rw [norm_neg, Real.norm_eq_abs]
      exact ha
    calc
      ‖G (-a)‖ * L^N ≤ ‖G (-a)‖ * ‖-a‖^N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hh N) (norm_nonneg _)
      _ ≤ _ := (mul_comm _ _).trans_le (SchwartzMap.norm_pow_mul_le_seminorm ℝ G N (-a))

private theorem lintegral_chart_mul (F : PlanePoint → ℝ≥0∞) (hF : Measurable F)
    (W T : Set ℝ) (c : ℝ≥0∞) :
    (∫⁻ t in T, ∫⁻ a in W, c * F (oswBandPlane (t*a,t))) =
      c * ∫⁻ t in T, ∫⁻ a in W, F (oswBandPlane (t*a,t)) := by
  have hJ : Measurable (fun p : ℝ × ℝ => F (oswBandPlane (p.2*p.1,p.2))) :=
    (hF.comp oswBandPlane.measurable).comp
      ((measurable_snd.mul measurable_fst).prodMk measurable_snd)
  have hh (t : ℝ) : (∫⁻ a in W, c * F (oswBandPlane (t*a,t))) =
      c * ∫⁻ a in W, F (oswBandPlane (t*a,t)) :=
    lintegral_const_mul c (hJ.comp (measurable_id.prodMk (measurable_const (a := t))))
  simp only [hh]
  exact lintegral_const_mul c (hJ.lintegral_prod_left' (μ := volume.restrict W))

/-- The slope shell estimate in characteristic-function coordinates:
(t=-2π τ), with slope coordinate reflected. This form leaves the outer
frequency change-of-variables factor to the subsequent assembly. -/
theorem lintegral_sq_norm_lineFrequencyHorizontalProfile_shell_le
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {D B : ℝ≥0∞} {γ d R L A : ℝ} (N : ℕ)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R) (hL : 0 < L) (hA : 0 ≤ A)
    (hB : ∀ t, R ≤ |t| → ENNReal.ofReal (‖m (-t/(2*Real.pi))‖^2) ≤ B)
    (hcor : ∀ r : ℝ, d ≤ r →
      ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ D * (ENNReal.ofReal r)^γ) :
    let Q := 4*(A+1)*R
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R},
      ∫⁻ a : ℝ in (Icc (-A) A ∩ {a | L ≤ |a|}),
        ENNReal.ofReal (‖lineFrequencyHorizontalProfile m K ν (-t/(2*Real.pi)) (-a)‖^2)) ≤
      (B * ENNReal.ofReal ((SchwartzMap.seminorm ℝ N 0 (𝓕⁻ K : 𝓢(ℝ, ℂ)) / L^N)^2)) *
        ((ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal (27*Real.exp 1*Real.pi) * D *
          ENNReal.ofReal (Q^2) * (ENNReal.ofReal (max d Q⁻¹))^γ)) := by
  dsimp only
  let Q := 4*(A+1)*R
  let W := Icc (-A) A ∩ {a : ℝ | L ≤ |a|}
  let T : Set ℝ := {t | R ≤ |t| ∧ |t| ≤ 2*R}
  let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
  let C := ENNReal.ofReal ((SchwartzMap.seminorm ℝ N 0 G / L^N)^2)
  let φ := charFun (ν.map oswBandPlane)
  let F := fun z : PlanePoint => ENNReal.ofReal (‖φ z‖^2)
  have hF : Measurable F := (measurable_charFun.norm.pow_const 2).ennreal_ofReal
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hW : MeasurableSet W :=
    measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
  calc
    _ ≤ ∫⁻ t in T, ∫⁻ a in W, (B*C) * F (oswBandPlane (t*a,t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT] with t ht
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hW] with a ha
      rw [profile_energy_eq]
      exact mul_le_mul' (mul_le_mul' (hB t ht.1) (cutoff_bound G N hL ha.2)) le_rfl
    _ = (B*C) * ∫⁻ t in T, ∫⁻ a in W, F (oswBandPlane (t*a,t)) :=
      lintegral_chart_mul F hF W T (B*C)
    _ ≤ (B*C) * ((ENNReal.ofReal R)⁻¹ * ∫⁻ z : PlanePoint in ball 0 Q, F z) := by
      apply mul_le_mul' le_rfl
      refine (lintegral_mono fun t => lintegral_mono_set inter_subset_left).trans ?_
      exact lintegral_oswSlopeBand_le F hF hR hA
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      refine (lintegral_mono_set ball_subset_closedBall).trans ?_
      exact planar_lintegral_charFun_sq_closedBall_le_atResolution
        (ν.map oswBandPlane) hγ hγ₂ (by dsimp [Q]; positivity) hcor

/-- The unweighted chart window costs at most a quadratic factor in its width.
The bound is uniform across windows and uses the same vertical clamp throughout. -/
theorem lintegral_oswSlopeBand_charFun_sq_le_atResolution
    (ν : Measure PlanePoint) [IsFiniteMeasure ν] {D : ℝ≥0∞} {γ d R A : ℝ}
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R) (hA : 1 ≤ A)
    (hcor : ∀ r : ℝ, d ≤ r →
      (ν.prod ν) {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ D * (ENNReal.ofReal r)^γ) :
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R}, ∫⁻ a : ℝ in Icc (-A) A,
      ENNReal.ofReal (‖charFun ν (oswBandPlane (t*a,t))‖^2)) ≤
      (ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * D * ENNReal.ofReal R *
        (ENNReal.ofReal (max d R⁻¹))^γ) * ENNReal.ofReal (A^2) := by
  let Q := 4*(A+1)*R
  let F := fun z : PlanePoint => ENNReal.ofReal (‖charFun ν z‖^2)
  let C := 27*Real.exp 1*Real.pi
  have hA0 : 0 ≤ A := by linarith
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQR : R ≤ Q := by dsimp [Q]; nlinarith [mul_nonneg (sub_nonneg.mpr hA) hR.le]
  have hQ8 : Q ≤ 8*A*R := by dsimp [Q]; nlinarith [mul_nonneg (sub_nonneg.mpr hA) hR.le]
  have hbound := (lintegral_oswSlopeBand_le F
    ((measurable_charFun.norm.pow_const 2).ennreal_ofReal) hR hA0).trans
    (mul_le_mul' le_rfl ((lintegral_mono_set ball_subset_closedBall).trans
      (planar_lintegral_charFun_sq_closedBall_le_atResolution ν hγ hγ₂ hQ hcor)))
  refine hbound.trans ?_
  have hclamp : (ENNReal.ofReal (max d Q⁻¹))^γ ≤ (ENNReal.ofReal (max d R⁻¹))^γ :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (max_le_max le_rfl (inv_anti₀ hR hQR))) hγ
  have hgeom : (ENNReal.ofReal R)⁻¹ * ENNReal.ofReal (Q^2) ≤
      ENNReal.ofReal 64 * ENNReal.ofReal R * ENNReal.ofReal (A^2) := by
    rw [ENNReal.ofReal_inv_of_pos hR |>.symm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 64 * R)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div, div_le_iff₀ hR]
    calc
      Q^2 ≤ (8*A*R)^2 := pow_le_pow_left₀ hQ.le hQ8 2
      _ = _ := by ring
  calc
    _ = (ENNReal.ofReal R)⁻¹ * ENNReal.ofReal (Q^2) *
        ((ENNReal.ofReal C * D) * (ENNReal.ofReal (max d Q⁻¹))^γ) := by
      change (ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal C * D * ENNReal.ofReal (Q^2) *
        (ENNReal.ofReal (max d Q⁻¹))^γ) = _
      ac_rfl
    _ ≤ (ENNReal.ofReal 64 * ENNReal.ofReal R * ENNReal.ofReal (A^2)) *
        ((ENNReal.ofReal C * D) * (ENNReal.ofReal (max d R⁻¹))^γ) :=
      mul_le_mul' hgeom (mul_le_mul' le_rfl hclamp)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]; dsimp [C]; ac_rfl

end EffectiveDimension
