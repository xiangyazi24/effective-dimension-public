/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWKernelPairing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The low vertical-frequency band of the point-line pairing -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped ENNReal SchwartzMap

/-- The point spectrum at any frequency is bounded in norm by the total mass of the point measure. -/
theorem norm_lineKernelPointSpectrum_le_mass (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] (f : ℝ × ℝ) :
    ‖lineKernelPointSpectrum μ f‖ ≤ μ.real univ := by
  unfold lineKernelPointSpectrum
  simpa only [one_mul] using norm_integral_le_of_norm_le_const
    (μ := μ) (C := 1) (ae_of_all μ fun p => by
      simp [lineKernelInversePhase, norm_lineFrequencyPhase])

/-- The point spectrum of a finite measure is a measurable function of the frequency. -/
theorem measurable_lineKernelPointSpectrum (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] : Measurable (lineKernelPointSpectrum μ) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineKernelInversePhase z.1 z.2) := by
    unfold lineKernelInversePhase lineFrequencyPhase
    fun_prop
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The central vertical band is bounded directly by horizontal slice
integrability and the finite masses, without any pair-correlation or
frequency-support hypotheses. -/
theorem lintegral_norm_lineFrequencyPairing_lowBand_le
    (m K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : ℝ} :
    (∫⁻ f : ℝ × ℝ in {f | |f.2| ≤ S},
      ENNReal.ofReal ‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖) ≤
      ENNReal.ofReal (2*S) *
        ENNReal.ofReal (μ.real univ * (SchwartzMap.seminorm ℝ 0 0) m *
          (ν.real univ * ∫ ξ : ℝ, ‖K ξ‖)) := by
  let J := fun f : ℝ × ℝ =>
    ENNReal.ofReal ‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖
  have hJ : Measurable J := ((measurable_lineFrequencyKernel m K ν).mul
    (measurable_lineKernelPointSpectrum μ)).norm.ennreal_ofReal
  let M := μ.real univ * (SchwartzMap.seminorm ℝ 0 0) m *
    (ν.real univ * ∫ ξ : ℝ, ‖K ξ‖)
  have hrect : {f : ℝ × ℝ | |f.2| ≤ S} =
      (univ : Set ℝ) ×ˢ Icc (-S) S := by
    ext f; simp [abs_le]
  change (∫⁻ f : ℝ × ℝ in {f | |f.2| ≤ S}, J f) ≤ _
  rw [hrect, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm' _ hJ]
  calc
    _ ≤ ∫⁻ _ : ℝ in Icc (-S) S, ENNReal.ofReal M := by
      apply lintegral_mono
      intro τ
      have hGi := (integrable_lineFrequencyKernel_slice m K ν τ).norm
      have hGn : ∀ ξ : ℝ, 0 ≤ ‖lineFrequencyKernel m K ν (ξ,τ)‖ :=
        fun _ => norm_nonneg _
      have hni : 0 ≤ ∫ ξ : ℝ, ‖K ξ‖ := integral_nonneg fun _ => norm_nonneg _
      calc
        _ ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal (μ.real univ *
              ‖lineFrequencyKernel m K ν (ξ,τ)‖) := by
          apply lintegral_mono
          intro ξ
          dsimp only [J]
          rw [norm_mul, mul_comm]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (norm_lineKernelPointSpectrum_le_mass μ _) (norm_nonneg _))
        _ = ENNReal.ofReal (μ.real univ *
              ∫ ξ : ℝ, ‖lineFrequencyKernel m K ν (ξ,τ)‖) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hGi.const_mul _) (ae_of_all _ fun ξ =>
            mul_nonneg measureReal_nonneg (hGn ξ)), integral_const_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          unfold M
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
          exact (integral_norm_lineFrequencyKernel_slice_le m K ν τ).trans
            (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ m τ)
              (mul_nonneg measureReal_nonneg hni))
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, sub_neg_eq_add, ← two_mul, mul_comm]

end EffectiveDimension
