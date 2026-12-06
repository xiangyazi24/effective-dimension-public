/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWSliceEnergy

/-! # Exact horizontal Plancherel identity via L¹ duality -/

namespace EffectiveDimension

open Set MeasureTheory
open scoped ENNReal SchwartzMap FourierTransform InnerProductSpace RealInnerProductSpace

/-- The explicit inverse profile is integrable by the Schwartz cutoff. -/
theorem integrable_lineFrequencyHorizontalProfile
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    Integrable (lineFrequencyHorizontalProfile m K ν τ) := by
  apply ((𝓕⁻ K : 𝓢(ℝ, ℂ)).integrable.norm.const_mul (‖m τ‖ * ν.real univ)).mono'
    (measurable_lineFrequencyHorizontalProfile m K ν τ).aestronglyMeasurable
  exact ae_of_all _ (norm_lineFrequencyHorizontalProfile_le m K ν τ)

/-- The horizontal kernel is continuous by dominated convergence for the
finite transverse measure, without support or moment restrictions. -/
theorem continuous_lineFrequencyKernel_slice
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    Continuous (fun ξ : ℝ => lineFrequencyKernel m K ν (ξ,τ)) := by
  let F (ξ : ℝ) (x : ℝ × ℝ) := K (ξ - τ*x.1) * lineFrequencyPhase τ x.2
  have hm (ξ : ℝ) : Continuous (F ξ) := by
    dsimp [F, lineFrequencyPhase]
    fun_prop
  have hc : Continuous (fun ξ : ℝ => ∫ x, F ξ x ∂ν) :=
    continuous_of_dominated (bound := fun _ => SchwartzMap.seminorm ℝ 0 0 K)
      (fun ξ => (hm ξ).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun x => by
        simp only [F, norm_mul, norm_lineFrequencyPhase, mul_one]
        simpa using (SchwartzMap.le_seminorm ℝ 0 0 K (ξ - τ*x.1)))
      (integrable_const _)
      (ae_of_all _ fun x => by
        dsimp [F]
        fun_prop)
  change Continuous (fun ξ : ℝ => m τ * ∫ x, F ξ x ∂ν)
  exact continuous_const.mul hc

/-- The inverse transform of the translated horizontal slice is pointwise
the explicit slope-coordinate profile. -/
theorem fourierInv_lineFrequencyKernel_slice
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    𝓕⁻ (fun ξ : ℝ => lineFrequencyKernel m K ν (ξ,τ)) =
      lineFrequencyHorizontalProfile m K ν τ := by
  funext a
  rw [Real.fourierInv_eq', lineFrequencyHorizontalProfile]
  convert integral_lineFrequencyKernel_horizontalInverse m K ν τ a using 1
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul]
  congr 2
  rw [Real.inner_apply]
  congr 1
  push_cast
  ring

private theorem fourier_slice_duality {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ : ℝ, ⟪(𝓕 f) ξ, g ξ⟫_ℂ) = ∫ x : ℝ, ⟪f x, (𝓕⁻ g) x⟫_ℂ := by
  have symm : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm x y
  have ff (u : ℝ) : (𝓕 f) u =
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f u := rfl
  have fi (u : ℝ) : (𝓕⁻ g) u =
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) g u := rfl
  simpa only [symm, innerSL_apply_apply, ff, fi] using
    (VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
      (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner hf hg)

/-- Exact equality of the unweighted horizontal energies, in the existing
(2π) Fourier convention, via L¹ inversion and sesquilinear duality. -/
theorem integral_sq_norm_lineFrequencyKernel_slice
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    (∫ ξ : ℝ, ‖lineFrequencyKernel m K ν (ξ,τ)‖ ^ 2) =
      ∫ a : ℝ, ‖lineFrequencyHorizontalProfile m K ν τ a‖ ^ 2 := by
  let f (ξ : ℝ) := lineFrequencyKernel m K ν (ξ,τ)
  let g := lineFrequencyHorizontalProfile m K ν τ
  have hf : Integrable f := integrable_lineFrequencyKernel_slice m K ν τ
  have hg : Integrable g := integrable_lineFrequencyHorizontalProfile m K ν τ
  have hinv : 𝓕⁻ f = g := fourierInv_lineFrequencyKernel_slice m K ν τ
  have hneg : Integrable (fun a => g (-a)) := hg.comp_neg
  have hfwdI : Integrable (𝓕 f) := by
    convert hneg using 1
    funext a
    rw [← hinv, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hfwd : 𝓕 g = f := by
    rw [← hinv]
    exact (continuous_lineFrequencyKernel_slice m K ν τ).fourier_fourierInv_eq hf hfwdI
  have h := fourier_slice_duality hg hf
  rw [hfwd, hinv] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- The nonnegative-integral form is convenient for subsequent Tonelli
steps in the vertical frequency variable. -/
theorem lintegral_sq_norm_lineFrequencyKernel_slice
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖lineFrequencyKernel m K ν (ξ,τ)‖ ^ 2)) =
      ∫⁻ a : ℝ, ENNReal.ofReal (‖lineFrequencyHorizontalProfile m K ν τ a‖ ^ 2) := by
  have hf := lineFrequencyKernel_slice_memLp_two m K ν τ
  have hg := lineFrequencyHorizontalProfile_memLp_two m K ν τ
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _),
    integral_sq_norm_lineFrequencyKernel_slice]

end EffectiveDimension
