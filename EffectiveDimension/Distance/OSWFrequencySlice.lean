/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWFrequencyKernel

/-! # Horizontal inversion for the translated line kernel -/

namespace EffectiveDimension

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

private theorem lineFrequencyPhase_shift (ξ τ a u v : ℝ) :
    lineFrequencyPhase (ξ + τ*u) (-a) * lineFrequencyPhase τ v =
      lineFrequencyPhase ξ (-a) * lineFrequencyPhase τ (v-a*u) := by
  unfold lineFrequencyPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private noncomputable def lineSliceIntegrand (K : 𝓢(ℝ, ℂ)) (τ a : ℝ)
    (x : ℝ × ℝ) (ξ : ℝ) : ℂ :=
  lineFrequencyPhase ξ (-a) * (K (ξ-τ*x.1) * lineFrequencyPhase τ x.2)

private theorem continuous_lineSliceIntegrand (K : 𝓢(ℝ, ℂ)) (τ a : ℝ) :
    Continuous (Function.uncurry (lineSliceIntegrand K τ a)) := by
  unfold Function.uncurry lineSliceIntegrand lineFrequencyPhase
  have h : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 - τ*p.1.1) := by fun_prop
  have hK := K.continuous.comp h
  fun_prop

private theorem norm_lineSliceIntegrand (K : 𝓢(ℝ, ℂ)) (τ a : ℝ)
    (x : ℝ × ℝ) (ξ : ℝ) :
    ‖lineSliceIntegrand K τ a x ξ‖ = ‖K (ξ-τ*x.1)‖ := by
  simp only [lineSliceIntegrand, norm_mul, norm_lineFrequencyPhase, mul_one, one_mul]

private theorem integrable_lineSliceIntegrand (K : 𝓢(ℝ, ℂ))
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ a : ℝ) :
    Integrable (Function.uncurry (lineSliceIntegrand K τ a)) (ν.prod volume) := by
  refine (integrable_prod_iff (continuous_lineSliceIntegrand K τ a).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x => ?_), ?_⟩
  · have hK : Integrable (fun ξ : ℝ => ‖K (ξ-τ*x.1)‖) := by
      have hKn : Integrable (fun y : ℝ => ‖K y‖) volume := K.integrable.norm
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-(τ*x.1))).integrable_comp_of_integrable hKn
    refine hK.mono' ?_ (ae_of_all _ fun ξ => (norm_lineSliceIntegrand K τ a x ξ).le)
    exact ((continuous_lineSliceIntegrand K τ a).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · simp only [Function.uncurry_apply_pair, norm_lineSliceIntegrand, sub_eq_add_neg]
    have hconst (x : ℝ × ℝ) :
        (∫ y : ℝ, ‖K (y + -(τ*x.1))‖) = ∫ y : ℝ, ‖K y‖ :=
      integral_add_right_eq_self (fun y : ℝ => ‖K y‖) _
    simp only [hconst, integrable_const]

private theorem integral_lineSliceIntegrand (K : 𝓢(ℝ, ℂ)) (τ a : ℝ) (x : ℝ × ℝ) :
    (∫ ξ : ℝ, lineSliceIntegrand K τ a x ξ) =
      (𝓕⁻ K : 𝓢(ℝ, ℂ)) a * lineFrequencyPhase τ (x.2-a*x.1) := by
  rw [inverse_schwartz_real_eq_integral_exp, ← integral_mul_const]
  rw [← integral_add_right_eq_self (lineSliceIntegrand K τ a x) (τ*x.1)]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold lineSliceIntegrand
  rw [add_sub_cancel_right, ← mul_assoc, mul_comm (lineFrequencyPhase (ξ + τ*x.1) (-a)),
    mul_assoc, lineFrequencyPhase_shift, ← mul_assoc,
    mul_comm (K ξ) (lineFrequencyPhase ξ (-a))]
  congr 2
  unfold lineFrequencyPhase
  congr 1
  push_cast
  ring

/-- Inverting the horizontal variable exactly gives the spatial slope
window times the line-coordinate phase average. This identity uses
Bochner Fubini and the Schwartz inverse cutoff formula. -/
theorem integral_lineFrequencyKernel_horizontalInverse
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ a : ℝ) :
    (∫ ξ : ℝ, lineFrequencyPhase ξ (-a) * lineFrequencyKernel m K ν (ξ,τ)) =
      m τ * (𝓕⁻ K : 𝓢(ℝ, ℂ)) a *
        ∫ x : ℝ × ℝ, lineFrequencyPhase τ (x.2-a*x.1) ∂ν := by
  calc
    _ = m τ * ∫ ξ : ℝ, ∫ x : ℝ × ℝ, lineSliceIntegrand K τ a x ξ ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [lineFrequencyKernel, mul_left_comm, ← integral_const_mul]
      rfl
    _ = m τ * ∫ x : ℝ × ℝ, ∫ ξ : ℝ, lineSliceIntegrand K τ a x ξ ∂volume ∂ν := by
      rw [integral_integral_swap (integrable_lineSliceIntegrand K ν τ a)]
    _ = _ := by
      simp only [integral_lineSliceIntegrand, integral_const_mul, mul_assoc]

theorem integrable_lineFrequencyKernel_slice
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    Integrable (fun ξ : ℝ => lineFrequencyKernel m K ν (ξ,τ)) := by
  have h := (integrable_lineSliceIntegrand K ν τ 0).integral_prod_right
  have hzero (ξ : ℝ) : lineFrequencyPhase ξ (-0) = 1 := by
    simp [lineFrequencyPhase]
  simp only [Function.uncurry_apply_pair, lineSliceIntegrand, hzero, one_mul] at h
  exact h.const_mul (m τ)

/-- Pairing the horizontal frequency slice with a finite point spectrum
is precisely a spatial average of the line phase and slope window. -/
theorem integral_lineFrequencyKernel_pointSpectrum
    (m K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (τ : ℝ) :
    (∫ ξ : ℝ, lineFrequencyKernel m K ν (ξ,τ) *
      ∫ p : ℝ × ℝ, lineFrequencyPhase ξ (-p.1) * lineFrequencyPhase τ (-p.2) ∂μ) =
      ∫ p : ℝ × ℝ, lineFrequencyPhase τ (-p.2) *
        (m τ * (𝓕⁻ K : 𝓢(ℝ, ℂ)) p.1 *
          ∫ x : ℝ × ℝ, lineFrequencyPhase τ (x.2 - p.1*x.1) ∂ν) ∂μ := by
  let F (p : ℝ × ℝ) (ξ : ℝ) :=
    (lineFrequencyPhase ξ (-p.1) * lineFrequencyPhase τ (-p.2)) *
      lineFrequencyKernel m K ν (ξ,τ)
  have hF : Measurable (Function.uncurry F) := by
    have hc : Continuous (fun z : (ℝ × ℝ) × ℝ =>
        lineFrequencyPhase z.2 (-z.1.1) * lineFrequencyPhase τ (-z.1.2)) := by
      unfold lineFrequencyPhase
      fun_prop
    have hk : Measurable (fun z : (ℝ × ℝ) × ℝ => lineFrequencyKernel m K ν (z.2,τ)) :=
      (measurable_lineFrequencyKernel m K ν).comp (measurable_snd.prodMk measurable_const)
    exact hc.measurable.mul hk
  have hnorm (p : ℝ × ℝ) (ξ : ℝ) : ‖F p ξ‖ = ‖lineFrequencyKernel m K ν (ξ,τ)‖ := by
    simp only [F, norm_mul, norm_lineFrequencyPhase, one_mul]
  have hfi : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun p => ?_), ?_⟩
    · exact (integrable_lineFrequencyKernel_slice m K ν τ).norm.mono'
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun ξ => (hnorm p ξ).le)
    · simp only [Function.uncurry_apply_pair, hnorm, integrable_const]
  calc
    _ = ∫ ξ : ℝ, ∫ p : ℝ × ℝ, F p ξ ∂μ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      exact mul_comm _ _
    _ = ∫ p : ℝ × ℝ, ∫ ξ : ℝ, F p ξ ∂volume ∂μ :=
      (integral_integral_swap hfi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      have hswap (ξ : ℝ) : F p ξ =
          lineFrequencyPhase τ (-p.2) *
            (lineFrequencyPhase ξ (-p.1) * lineFrequencyKernel m K ν (ξ,τ)) := by
        unfold F
        ac_rfl
      simp only [hswap, integral_const_mul, integral_lineFrequencyKernel_horizontalInverse]

end EffectiveDimension
