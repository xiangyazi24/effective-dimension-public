/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import EffectiveDimension.Distance.RadialFourierSlice
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Strict angular-duality estimate for the planar Orponen proof. Angular
Lebesgue measure is the fixed reference measure; the resulting constant is
uniform over all dual test densities of norm at most one. -/
namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

private theorem angularBall_preimage_singleChart (x : PlanePoint) (r : ℝ)
    (I : Set ℝ) (hI : ∀ a ∈ I, ∀ b ∈ I, |a - b| ≤ Real.pi) :
    volume (angularDirection ⁻¹' Metric.ball x r ∩ I) ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  let S : Set ℝ := angularDirection ⁻¹' Metric.ball x r ∩ I
  rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
  · change volume S ≤ _
    simp [hS]
  have hsub : S ⊆ Metric.ball a (Real.pi * r) := by
    intro b hb
    change angularDirection a ∈ Metric.ball x r ∧ a ∈ I at ha
    change angularDirection b ∈ Metric.ball x r ∧ b ∈ I at hb
    have hdist : dist (angularDirection b) (angularDirection a) < 2 * r := by
      have h₁ := Metric.mem_ball.mp hb.1
      have h₂ := Metric.mem_ball.mp ha.1
      linarith [dist_triangle (angularDirection b) x (angularDirection a),
        dist_comm x (angularDirection a)]
    apply Metric.mem_ball.mpr
    refine (angularDist_lower (hI b hb.2 a ha.2)).trans_lt ?_
    nlinarith [mul_lt_mul_of_pos_left hdist (half_pos Real.pi_pos)]
  exact (measure_mono hsub).trans_eq (by rw [Real.volume_ball]; congr 1; ring)

private theorem angularSplit :
    Ioc (-Real.pi) 0 ∪ Ioo 0 Real.pi = Ioo (-Real.pi) Real.pi := by
  ext θ
  simp only [mem_union, mem_Ioc, mem_Ioo]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], h'⟩
  · intro h
    rcases le_or_gt θ 0 with hh | hh
    · exact Or.inl ⟨h.1, hh⟩
    · exact Or.inr ⟨hh, h.2⟩

/-- The arc parametrization gives a uniform linear ball bound, including
balls not centred on the circle. The constant here need not be sharp. -/
theorem radialAngularMeasure_frostman : FrostmanBallBound radialAngularMeasure 1 (4 * Real.pi) := by
  refine ⟨by norm_num, by positivity, ?_⟩
  intro x r _hr
  rw [radialAngularMeasure, Measure.map_apply continuous_angularDirection.measurable
    Metric.isOpen_ball.measurableSet, Measure.restrict_apply (continuous_angularDirection.measurable
    Metric.isOpen_ball.measurableSet), ← angularSplit, inter_union_distrib_left]
  have hneg := angularBall_preimage_singleChart x r (Ioc (-Real.pi) 0) (by
    intro a ha b hb
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have hpos := angularBall_preimage_singleChart x r (Ioo 0 Real.pi) (by
    intro a ha b hb
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  refine (measure_union_le _ _).trans ((add_le_add hneg hpos).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp
  ring

instance radialAngularMeasure_isFiniteMeasure : IsFiniteMeasure radialAngularMeasure := by
  constructor
  rw [radialAngularMeasure, Measure.map_apply continuous_angularDirection.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

theorem radialAngularMeasure_sphere_compl :
    radialAngularMeasure (Metric.sphere (0 : PlanePoint) 1)ᶜ = 0 := by
  rw [radialAngularMeasure, Measure.map_apply continuous_angularDirection.measurable
    Metric.isClosed_sphere.measurableSet.compl]
  have h : angularDirection ⁻¹' (Metric.sphere (0 : PlanePoint) 1)ᶜ = ∅ := by
    ext θ
    simp [norm_angularDirection]
  simp [h]

/-- Uniform angular kernel estimate against a normalized dual density.
The singularity is integrable after Hölder exactly in the strict range
`β / (2-p) < 1`; the endpoint is intentionally absent. -/
theorem exists_angular_dual_kernel_bound (p β : ℝ)
    (hp₁ : 1 < p) (hp₂ : p < 2) (hβ : 0 < β) (hstrict : β < 2 - p) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (f : PlanePoint → ℝ≥0∞), Measurable f →
      (∫⁻ e, f e ^ (p / (p - 1)) ∂radialAngularMeasure) ≤ 1 →
      ∀ v : PlanePoint,
        (∫⁻ e, f e ^ p * (ENNReal.ofReal |⟪radialRightAngle e, v⟫_ℝ|) ^ (-β)
          ∂radialAngularMeasure) ≤ A * (ENNReal.ofReal ‖v‖) ^ (-β) := by
  let a : ℝ := 2 - p
  let b : ℝ := p - 1
  have ha : 0 < a := sub_pos.mpr hp₂
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b < 1 := by dsimp [b]; linarith
  have hab : b + a = 1 := by dsimp [a,b]; ring
  have hconj : b⁻¹.HolderConjugate a⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hb).mpr hb', by simpa using hab⟩
  have hγ : 0 < β / a := div_pos hβ ha
  have hγ₁ : β/a < (1 : ℝ) := (div_lt_iff₀ ha).mpr (by simpa [a] using hstrict)
  obtain ⟨B, _, hB, hker⟩ :=
    exists_angular_inverse_power_bound radialAngularMeasure radialAngularMeasure_sphere_compl
      radialAngularMeasure_frostman hγ (by simpa using hγ₁)
  refine ⟨B ^ a, ENNReal.rpow_lt_top_of_nonneg ha.le hB.ne, ?_⟩
  intro f hf hfq v
  let k : PlanePoint → ℝ≥0∞ := fun e => ENNReal.ofReal |⟪radialRightAngle e, v⟫_ℝ|
  have hk : Measurable k := ENNReal.measurable_ofReal.comp
    (continuous_radialRightAngle.inner continuous_const).abs.measurable
  have hp_b : p * b⁻¹ = p / (p - 1) := by rw [div_eq_mul_inv]
  have hβ_a : -β * a⁻¹ = -(β / a) := by rw [div_eq_mul_inv, neg_mul]
  have hback : -(β / a) * a = -β := by
    rw [neg_mul, div_mul_cancel₀ _ ha.ne']
  have hnorm : (∫⁻ e, (k e ^ (-β)) ^ a⁻¹ ∂radialAngularMeasure) ≤
      B * (ENNReal.ofReal ‖v‖) ^ (-(β/a)) := by
    simp_rw [← ENNReal.rpow_mul, hβ_a]
    simpa only [k, abs_inner_radialRightAngle_swap, norm_radialRightAngle]
      using hker (radialRightAngle v)
  have hdual : (∫⁻ e, (f e ^ p) ^ b⁻¹ ∂radialAngularMeasure) ≤ 1 := by
    simpa only [← ENNReal.rpow_mul, hp_b] using hfq
  have hf' : Measurable (fun e => f e ^ p) := ENNReal.continuous_rpow_const.measurable.comp hf
  have hk' : Measurable (fun e => k e ^ (-β)) := ENNReal.continuous_rpow_const.measurable.comp hk
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq radialAngularMeasure hconj hf'.aemeasurable
    hk'.aemeasurable
  simp only [one_div, inv_inv] at hh
  change (∫⁻ e, f e ^ p * k e ^ (-β) ∂radialAngularMeasure) ≤ _
  refine hh.trans ?_
  calc
    _ ≤ 1 * (B * (ENNReal.ofReal ‖v‖) ^ (-(β/a))) ^ a :=
      mul_le_mul' (ENNReal.rpow_le_one hdual hb.le)
        (ENNReal.rpow_le_rpow hnorm ha.le)
    _ = B ^ a * (ENNReal.ofReal ‖v‖) ^ (-β) := by
      rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul, hback]

end Kolmogorov.PointToSet

