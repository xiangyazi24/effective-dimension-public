/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWKernelL1
import EffectiveDimension.Distance.OSWAveragedLineInversion

/-! # Pairing the spatial inverse of a translated kernel with a finite point measure -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

/-- The positive phase used to pair a frequency vector with a spatial point. -/
noncomputable def lineKernelInversePhase (f p : ℝ × ℝ) : ℂ :=
  lineFrequencyPhase f.1 (-p.1) * lineFrequencyPhase f.2 (-p.2)

/-- The unnormalized positive-phase spectrum of the point measure. -/
noncomputable def lineKernelPointSpectrum (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ) : ℂ :=
  ∫ p, lineKernelInversePhase f p ∂μ

private theorem continuous_lineKernelInversePhase :
    Continuous (Function.uncurry lineKernelInversePhase) := by
  unfold Function.uncurry lineKernelInversePhase lineFrequencyPhase
  fun_prop

private theorem norm_lineKernelInversePhase (f p : ℝ × ℝ) :
    ‖lineKernelInversePhase f p‖ = 1 := by
  simp [lineKernelInversePhase, norm_lineFrequencyPhase]

/-- The frequency-space pairing equals the average of the inverse kernel on point space. -/
theorem integral_lineFrequencyKernel_pointSpectrum_full
    (m K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ f, lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f) =
      ∫ p, ∫ f, lineKernelInversePhase f p * lineFrequencyKernel m K ν f ∂volume ∂μ := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z =>
    lineKernelInversePhase z.2 z.1 * lineFrequencyKernel m K ν z.2
  have hF : Measurable F :=
    (continuous_lineKernelInversePhase.comp continuous_swap).measurable.mul
      ((measurable_lineFrequencyKernel m K ν).comp measurable_snd)
  have hn (p f : ℝ × ℝ) : ‖F (p,f)‖ = ‖lineFrequencyKernel m K ν f‖ := by
    simp [F, norm_lineKernelInversePhase]
  have hFi : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun p => (integrable_lineFrequencyKernel m K ν).norm.mono'
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun f => (hn p f).le)
    · simp only [hn, integrable_const]
  calc
    _ = ∫ f, ∫ p, F (p,f) ∂μ := by
      apply integral_congr_ae
      filter_upwards with f
      rw [lineKernelPointSpectrum, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      exact mul_comm _ _
    _ = _ := (integral_integral_swap hFi).symm

/-- The spatial inverse can be computed by integrating the horizontal inverse in the
vertical frequency. The order uses absolute integrability on the product. -/
theorem integral_lineFrequencyKernel_inverse_iterated
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (p : ℝ × ℝ) :
    (∫ f, lineKernelInversePhase f p * lineFrequencyKernel m K ν f) =
      ∫ τ : ℝ, lineFrequencyPhase τ (-p.2) *
        (∫ ξ : ℝ, lineFrequencyPhase ξ (-p.1) * lineFrequencyKernel m K ν (ξ,τ)) := by
  have hp : Continuous (fun f : ℝ × ℝ => lineKernelInversePhase f p) :=
    continuous_lineKernelInversePhase.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun f => lineKernelInversePhase f p * lineFrequencyKernel m K ν f) :=
    (integrable_lineFrequencyKernel m K ν).norm.mono'
      (hp.measurable.mul (measurable_lineFrequencyKernel m K ν)).aestronglyMeasurable
      (ae_of_all _ fun f => by simp [norm_lineKernelInversePhase])
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with τ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold lineKernelInversePhase
  rw [mul_assoc]
  exact mul_left_comm (lineFrequencyPhase ξ (-p.1)) (lineFrequencyPhase τ (-p.2)) _

/-- Exact paired inverse: the two-frequency spectrum pairs with the product of the
horizontal window and the averaged vertical residual profile. -/
theorem integral_lineFrequencyKernel_pointSpectrum_scaledInverse
    (m H K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (hδ : 0 < δ) (hm : ∀ τ : ℝ, m τ = H (δ*τ)) :
    (∫ f, lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f) =
      ∫ p : ℝ × ℝ, (𝓕⁻ K : 𝓢(ℝ, ℂ)) p.1 *
        ∫ x : ℝ × ℝ, δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) ((p.2+p.1*x.1-x.2)/δ) ∂ν ∂μ := by
  rw [integral_lineFrequencyKernel_pointSpectrum_full]
  apply integral_congr_ae
  filter_upwards with p
  rw [integral_lineFrequencyKernel_inverse_iterated]
  exact integral_lineFrequencyKernel_scaledInverse m H K ν hδ hm p.1 p.2

/-- The same exact pairing for the canonical nonzero Schwartz dilation. -/
theorem integral_lineFrequencyKernel_pointSpectrum_dilatedInverse
    (H K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    (∫ f, lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f *
      lineKernelPointSpectrum μ f) =
      ∫ p : ℝ × ℝ, (𝓕⁻ K : 𝓢(ℝ, ℂ)) p.1 *
        ∫ x : ℝ × ℝ, δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) ((p.2+p.1*x.1-x.2)/δ) ∂ν ∂μ :=
  integral_lineFrequencyKernel_pointSpectrum_scaledInverse _ H K μ ν hδ
    (lineSchwartzDilation_apply H hδ.ne')

end EffectiveDimension
