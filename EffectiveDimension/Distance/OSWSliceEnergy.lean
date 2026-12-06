/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWFrequencySlice
import Mathlib.MeasureTheory.Function.L2Space

/-! # Energy of the horizontal kernel slice -/

namespace EffectiveDimension

open Set MeasureTheory
open scoped ENNReal SchwartzMap FourierTransform

/-- The horizontal slice of the translated kernel belongs to (L^2) for
every vertical frequency. Compact support and bounded slopes are not needed. -/
theorem lineFrequencyKernel_slice_memLp_two
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    MemLp (fun ξ : ℝ => lineFrequencyKernel m K ν (ξ,τ)) 2 volume := by
  have hI := integrable_lineFrequencyKernel_slice m K ν τ
  let B : ℝ := (SchwartzMap.seminorm ℝ 0 0) m *
    ((SchwartzMap.seminorm ℝ 0 0) K * ν.real univ)
  refine (memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable).2 ?_
  refine (hI.norm.const_mul B).mono' (hI.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with ξ
  have hB := norm_lineFrequencyKernel_le m K ν (ξ,τ)
  change ‖‖lineFrequencyKernel m K ν (ξ, τ)‖ ^ 2‖ ≤
    B * ‖lineFrequencyKernel m K ν (ξ, τ)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)

/-- The explicit horizontal inverse profile, expressed in slope coordinates. -/
noncomputable def lineFrequencyHorizontalProfile
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) (τ a : ℝ) : ℂ :=
  m τ * (𝓕⁻ K : 𝓢(ℝ, ℂ)) a *
    ∫ x : ℝ × ℝ, lineFrequencyPhase τ (x.2-a*x.1) ∂ν

/-- The horizontal inverse profile is bounded by the total mass of `ν` times the size of the
inverse Fourier transform of `K` at the slope `a`. -/
theorem norm_lineFrequencyHorizontalProfile_le
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ a : ℝ) :
    ‖lineFrequencyHorizontalProfile m K ν τ a‖ ≤
      (‖m τ‖ * ν.real univ) * ‖(𝓕⁻ K : 𝓢(ℝ, ℂ)) a‖ := by
  have h : ‖∫ x : ℝ × ℝ, lineFrequencyPhase τ (x.2-a*x.1) ∂ν‖ ≤ ν.real univ := by
    simpa only [one_mul] using
      (norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
        (ae_of_all _ fun x : ℝ × ℝ => (norm_lineFrequencyPhase τ (x.2-a*x.1)).le))
  unfold lineFrequencyHorizontalProfile
  rw [norm_mul, norm_mul, mul_assoc]
  calc
    _ ≤ ‖m τ‖ * (‖(𝓕⁻ K : 𝓢(ℝ, ℂ)) a‖ * ν.real univ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- For a fixed frequency, the horizontal inverse profile is a measurable function of the slope. -/
theorem measurable_lineFrequencyHorizontalProfile
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    Measurable (lineFrequencyHorizontalProfile m K ν τ) := by
  have h : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      lineFrequencyPhase τ (p.2.2-p.1*p.2.1)) := by
    unfold lineFrequencyPhase
    fun_prop
  exact (measurable_const.mul (𝓕⁻ K : 𝓢(ℝ, ℂ)).continuous.measurable).mul
    h.stronglyMeasurable.integral_prod_right'.measurable

/-- The inverse profile lies in (L^2), by the Schwartz cutoff and
the uniform mass bound on the phase average. -/
theorem lineFrequencyHorizontalProfile_memLp_two
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    MemLp (lineFrequencyHorizontalProfile m K ν τ) 2 volume := by
  have hcut : MemLp (𝓕⁻ K : 𝓢(ℝ, ℂ)) 2 volume := (𝓕⁻ K : 𝓢(ℝ, ℂ)).memLp 2 volume
  apply (hcut.norm.const_mul (‖m τ‖ * ν.real univ)).mono'
    (measurable_lineFrequencyHorizontalProfile m K ν τ).aestronglyMeasurable
  exact ae_of_all _ (norm_lineFrequencyHorizontalProfile_le m K ν τ)

end EffectiveDimension
