/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWFrequencySlice

/-! # An absolute-integrability bound for the translated line kernel -/

namespace EffectiveDimension

open Set MeasureTheory
open scoped SchwartzMap

private theorem integrable_shifted_norm (K : 𝓢(ℝ, ℂ)) (c : ℝ) :
    Integrable (fun ξ : ℝ => ‖K (ξ-c)‖) volume := by
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_right volume (-c)).integrable_comp_of_integrable
    K.integrable.norm

/-- Uniform horizontal slice bound, regardless of the slopes and intercepts of ν. -/
theorem integral_norm_lineFrequencyKernel_slice_le
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    (∫ ξ : ℝ, ‖lineFrequencyKernel m K ν (ξ,τ)‖) ≤
      ‖m τ‖ * (ν.real univ * ∫ ξ : ℝ, ‖K ξ‖) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z => ‖K (z.2-τ*z.1.1)‖
  have hF : Continuous F := by
    unfold F
    exact (K.continuous.comp (by fun_prop)).norm
  have hFt (x : ℝ × ℝ) :
      (∫ ξ : ℝ, F (x,ξ)) = ∫ ξ : ℝ, ‖K ξ‖ :=
    integral_sub_right_eq_self (fun ξ : ℝ => ‖K ξ‖) (τ*x.1)
  have hFi : Integrable F (ν.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun x => integrable_shifted_norm K (τ*x.1)
    · have hFnon (x : (ℝ × ℝ) × ℝ) : 0 ≤ F x := norm_nonneg _
      simp only [Real.norm_eq_abs, abs_of_nonneg (hFnon _), hFt, integrable_const]
  calc
    _ ≤ ∫ ξ : ℝ, ‖m τ‖ * ∫ x : ℝ × ℝ, F (x,ξ) ∂ν := by
      refine integral_mono (integrable_lineFrequencyKernel_slice m K ν τ).norm
        (hFi.integral_prod_right.const_mul _) (fun ξ => ?_)
      rw [lineFrequencyKernel, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa only [F, norm_mul, norm_lineFrequencyPhase, mul_one] using
        (norm_integral_le_integral_norm (μ := ν)
          (fun x : ℝ × ℝ => K (ξ-τ*x.1) * lineFrequencyPhase τ x.2))
    _ = _ := by
      rw [integral_const_mul, ← integral_integral_swap hFi, integral_congr_ae (ae_of_all _ hFt),
        integral_const, smul_eq_mul]

/-- The kernel is in L¹ without any support or moment assumption on the finite line measure. -/
theorem integrable_lineFrequencyKernel
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Integrable (lineFrequencyKernel m K ν) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff' (measurable_lineFrequencyKernel m K ν).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (integrable_lineFrequencyKernel_slice m K ν), ?_⟩
  refine (m.integrable.norm.mul_const (ν.real univ * ∫ ξ : ℝ, ‖K ξ‖)).mono' ?_ ?_
  · exact (measurable_lineFrequencyKernel m K ν).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  · exact ae_of_all _ fun τ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact integral_norm_lineFrequencyKernel_slice_le m K ν τ

/-- Total L¹ bound with the horizontal translation removed before averaging. -/
theorem integral_norm_lineFrequencyKernel_le
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    (∫ p : ℝ × ℝ, ‖lineFrequencyKernel m K ν p‖) ≤
      (∫ τ : ℝ, ‖m τ‖) * (ν.real univ * ∫ ξ : ℝ, ‖K ξ‖) := by
  have hG := (integrable_lineFrequencyKernel m K ν).norm
  rw [Measure.volume_eq_prod] at hG ⊢
  rw [integral_prod_symm _ hG, ← integral_mul_const]
  apply integral_mono hG.swap.integral_prod_left
    (m.integrable.norm.mul_const _)
  exact integral_norm_lineFrequencyKernel_slice_le m K ν

end EffectiveDimension
