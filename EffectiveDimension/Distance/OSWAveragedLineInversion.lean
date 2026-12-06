/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWLineInversion

/-! # Inverting the averaged line kernel at a point -/

namespace EffectiveDimension

open MeasureTheory
open scoped SchwartzMap FourierTransform

private noncomputable def verticalIntegrand (H : 𝓢(ℝ, ℂ)) (δ a b : ℝ)
    (x : ℝ × ℝ) (τ : ℝ) : ℂ :=
  lineFrequencyPhase τ (-(b+a*x.1-x.2)) * H (δ*τ)

private theorem continuous_verticalIntegrand (H : 𝓢(ℝ, ℂ)) (δ a b : ℝ) :
    Continuous (Function.uncurry (verticalIntegrand H δ a b)) := by
  unfold Function.uncurry verticalIntegrand lineFrequencyPhase
  have hh := H.continuous.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ =>
    δ*z.2) by fun_prop)
  fun_prop

private theorem integrable_verticalIntegrand (H : 𝓢(ℝ, ℂ))
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    Integrable (Function.uncurry (verticalIntegrand H δ a b)) (ν.prod volume) := by
  refine (integrable_prod_iff (continuous_verticalIntegrand H δ a b).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x => ?_), ?_⟩
  · exact integrable_lineFrequencyPhase_scaled H hδ.ne' (b+a*x.1-x.2)
  · simp only [Function.uncurry_apply_pair, verticalIntegrand, norm_mul, norm_lineFrequencyPhase,
      one_mul]
    exact integrable_const _

/-- For a finite line measure, the iterated inverse transform of the
frequency kernel is the corresponding average of spatial residual profiles.
The multiplier (m) is supplied as a Schwartz map whose values are those of
the stated dilation of (H). -/
theorem integral_lineFrequencyKernel_scaledInverse
    (m H K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ τ : ℝ, m τ = H (δ*τ)) (a b : ℝ) :
    (∫ τ : ℝ, lineFrequencyPhase τ (-b) *
      ∫ ξ : ℝ, lineFrequencyPhase ξ (-a) * lineFrequencyKernel m K ν (ξ,τ)) =
      (𝓕⁻ K : 𝓢(ℝ, ℂ)) a *
        ∫ x : ℝ × ℝ, δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) ((b+a*x.1-x.2)/δ) ∂ν := by
  let F := verticalIntegrand H δ a b
  have hFi := integrable_verticalIntegrand H ν hδ a b
  have hp (τ : ℝ) (x : ℝ × ℝ) :
      lineFrequencyPhase τ (-b) * lineFrequencyPhase τ (x.2-a*x.1) =
        lineFrequencyPhase τ (-(b+a*x.1-x.2)) := by
    unfold lineFrequencyPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (𝓕⁻ K : 𝓢(ℝ, ℂ)) a * ∫ τ : ℝ, ∫ x : ℝ × ℝ, F x τ ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with τ
      rw [integral_lineFrequencyKernel_horizontalInverse, hm,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      calc
        _ = (𝓕⁻ K : 𝓢(ℝ, ℂ)) a *
            ((lineFrequencyPhase τ (-b) * lineFrequencyPhase τ (x.2-a*x.1)) *
              H (δ*τ)) := by ac_rfl
        _ = _ := by rw [hp]; rfl
    _ = _ := by
      rw [← integral_integral_swap hFi]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      exact integral_lineFrequencyPhase_scaled H hδ _

/-- Dilation of a Schwartz multiplier by a nonzero real factor. -/
noncomputable def lineSchwartzDilation (H : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : δ ≠ 0) :
    𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℝ δ hδ).toContinuousLinearEquiv H

@[simp] theorem lineSchwartzDilation_apply (H : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : δ ≠ 0) (τ : ℝ) :
    lineSchwartzDilation H hδ τ = H (δ*τ) := rfl

/-- The averaged spatial profile for the canonical Schwartz dilation. -/
theorem integral_lineFrequencyKernel_dilatedInverse
    (H K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    (∫ τ : ℝ, lineFrequencyPhase τ (-b) *
      ∫ ξ : ℝ, lineFrequencyPhase ξ (-a) *
        lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν (ξ,τ)) =
      (𝓕⁻ K : 𝓢(ℝ, ℂ)) a *
        ∫ x : ℝ × ℝ, δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) ((b+a*x.1-x.2)/δ) ∂ν :=
  integral_lineFrequencyKernel_scaledInverse _ H K ν hδ
    (lineSchwartzDilation_apply H hδ.ne') a b

end EffectiveDimension
