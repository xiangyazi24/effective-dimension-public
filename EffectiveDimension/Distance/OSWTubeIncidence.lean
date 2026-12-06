/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWKernelPairing
import EffectiveDimension.Distance.BandlimitedCutoff

/-! # Bounding the mass of a point–line tube by the frequency pairing -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

/-- A point–line pair lies in the tube when its horizontal coordinate is in the
window and its vertical residual is at most the scale in absolute value.
The line coordinates are (slope, intercept). -/
def lineTubeEvent (A δ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | |z.1.1| ≤ A ∧ |z.1.2 + z.1.1*z.2.1 - z.2.2| ≤ δ}

/-- The point–line tube event is a measurable set. -/
theorem measurableSet_lineTubeEvent (A δ : ℝ) :
    MeasurableSet (lineTubeEvent A δ) := by
  have ha : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.1|) := by fun_prop
  have hr : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    |z.1.2 + z.1.1*z.2.1 - z.2.2|) := by fun_prop
  exact (measurableSet_le ha.measurable measurable_const).inter
    (measurableSet_le hr.measurable measurable_const)

private noncomputable def spatialProfile (H K : 𝓢(ℝ, ℂ)) (δ : ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (𝓕⁻ K : 𝓢(ℝ, ℂ)) z.1.1 *
    (δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) ((z.1.2 + z.1.1*z.2.1 - z.2.2)/δ))

private theorem integrable_spatialProfile (H K : 𝓢(ℝ, ℂ)) (δ : ℝ)
    (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (spatialProfile H K δ) (μ.prod ν) := by
  let iK : 𝓢(ℝ, ℂ) := 𝓕⁻ K
  let iH : 𝓢(ℝ, ℂ) := 𝓕⁻ H
  let C := (SchwartzMap.seminorm ℝ 0 0) iK *
    (‖δ⁻¹‖ * (SchwartzMap.seminorm ℝ 0 0) iH)
  have hc : Continuous (spatialProfile H K δ) := by
    have hK := iK.continuous.comp (continuous_fst.fst (X := (ℝ × ℝ) × (ℝ × ℝ)))
    have hH := iH.continuous.comp (show Continuous
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2 + z.1.1*z.2.1 - z.2.2)/δ) by fun_prop)
    exact hK.mul (hH.const_smul δ⁻¹)
  refine (integrable_const C).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [spatialProfile, norm_mul, norm_smul]
  exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ iK _)
    (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ iH _) (norm_nonneg _))
    (by positivity) (apply_nonneg _ _)

/-- Closed tube incidence bound with an exact factor δ. The horizontal and
vertical inverse windows are real nonnegative majorants of one on the
horizontal window and on the unit residual interval, respectively. -/
theorem lineTubeEvent_measureReal_le_frequencyPairing
    (H K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A δ : ℝ} (hδ : 0 < δ)
    (hKim : ∀ a : ℝ, ((𝓕⁻ K : 𝓢(ℝ, ℂ)) a).im = 0)
    (hKpos : ∀ a : ℝ, 0 ≤ ((𝓕⁻ K : 𝓢(ℝ, ℂ)) a).re)
    (hKone : ∀ a : ℝ, |a| ≤ A → 1 ≤ ((𝓕⁻ K : 𝓢(ℝ, ℂ)) a).re)
    (hHpos : ∀ r : ℝ, 0 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) r).re)
    (hHone : ∀ r : ℝ, |r| ≤ 1 → 1 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) r).re) :
    (μ.prod ν).real (lineTubeEvent A δ) ≤
      δ * ∫ f, ‖lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f *
        lineKernelPointSpectrum μ f‖ := by
  let F := spatialProfile H K δ
  have hFi : Integrable F (μ.prod ν) := integrable_spatialProfile H K δ μ ν
  have hprod (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      δ * (F z).re = ((𝓕⁻ K : 𝓢(ℝ, ℂ)) z.1.1).re *
        ((𝓕⁻ H : 𝓢(ℝ, ℂ)) ((z.1.2 + z.1.1*z.2.1 - z.2.2)/δ)).re := by
    simp only [F, spatialProfile, Complex.mul_re, hKim, zero_mul, sub_zero, Complex.smul_re, smul_eq_mul]
    field_simp
  have hb (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      (lineTubeEvent A δ).indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) z ≤ δ * (F z).re := by
    rw [hprod]
    by_cases hz : z ∈ lineTubeEvent A δ
    · rw [indicator_of_mem hz]
      obtain ⟨ha, hr⟩ := hz
      have hr' : |(z.1.2 + z.1.1*z.2.1 - z.2.2)/δ| ≤ 1 := by
        rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
        exact hr
      simpa only [Pi.one_apply, one_mul] using
        (mul_le_mul (hKone _ ha) (hHone _ hr') zero_le_one (hKpos _))
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (hKpos _) (hHpos _)
  have hp : (∫ z, F z ∂(μ.prod ν)) =
      ∫ f, lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f *
        lineKernelPointSpectrum μ f := by
    rw [integral_prod _ hFi, integral_lineFrequencyKernel_pointSpectrum_dilatedInverse H K μ ν hδ]
    simp only [F, spatialProfile, integral_const_mul]
  calc
    _ = ∫ z, (lineTubeEvent A δ).indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) z ∂(μ.prod ν) :=
      (integral_indicator_one (measurableSet_lineTubeEvent A δ)).symm
    _ ≤ ∫ z, δ * (F z).re ∂(μ.prod ν) :=
      integral_mono (integrable_const _ |>.indicator (measurableSet_lineTubeEvent A δ))
        (hFi.re.const_mul δ) hb
    _ = δ * (∫ z, F z ∂(μ.prod ν)).re := by
      rw [integral_const_mul]
      congr 1
      exact integral_re hFi
    _ ≤ _ := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)) hδ.le

/-- For every horizontal window, choose both bandlimited majorants independently
of the measures and scale. The incidence estimate then holds at every positive scale. -/
theorem exists_bandlimited_lineTubeEvent_bound (A : ℝ) :
    ∃ H K : 𝓢(ℝ, ℂ), ∃ RH RK : ℝ, 0 < RH ∧ 0 < RK ∧
      (∀ τ : ℝ, RH ≤ |τ| → H τ = 0) ∧
      (∀ ξ : ℝ, RK ≤ |ξ| → K ξ = 0) ∧
      ∀ (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        {δ : ℝ} (hδ : 0 < δ),
        (μ.prod ν).real (lineTubeEvent A δ) ≤
          δ * ∫ f, ‖lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f *
            lineKernelPointSpectrum μ f‖ := by
  obtain ⟨H, RH, hRH, hHsupport, _, hHpos, hHone⟩ :=
    exists_bandlimited_interval_majorant 1
  obtain ⟨K, RK, hRK, hKsupport, hKim, hKpos, hKone⟩ :=
    exists_bandlimited_interval_majorant A
  exact ⟨H, K, RH, RK, hRH, hRK, hHsupport, hKsupport, fun μ ν _ _ _ hδ =>
    lineTubeEvent_measureReal_le_frequencyPairing H K μ ν hδ hKim hKpos hKone hHpos hHone⟩

end EffectiveDimension
