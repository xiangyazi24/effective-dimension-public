/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWFrequencySlice
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scaled inverse transform on a fixed line -/

namespace EffectiveDimension

open MeasureTheory
open scoped SchwartzMap FourierTransform

private theorem lineFrequencyPhase_mul_same (τ z w : ℝ) :
    lineFrequencyPhase τ z * lineFrequencyPhase τ w = lineFrequencyPhase τ (z+w) := by
  unfold lineFrequencyPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The scaled vertical integrand is absolutely integrable for nonzero scale. -/
theorem integrable_lineFrequencyPhase_scaled (H : 𝓢(ℝ, ℂ)) {δ : ℝ}
    (hδ : δ ≠ 0) (z : ℝ) :
    Integrable (fun τ : ℝ => lineFrequencyPhase τ (-z) * H (δ*τ)) := by
  have hH : Integrable (fun τ : ℝ => H (δ*τ)) :=
    (integrable_comp_mul_left_iff (fun τ : ℝ => H τ) hδ).mpr H.integrable
  refine hH.norm.mono' ?_ (ae_of_all _ fun τ => ?_)
  · have hphase : Continuous (fun τ : ℝ => lineFrequencyPhase τ (-z)) := by
      unfold lineFrequencyPhase
      fun_prop
    exact (hphase.mul (H.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · simp [norm_lineFrequencyPhase]

/-- Vertical inversion of a frequency multiplier dilated by a positive scale. -/
theorem integral_lineFrequencyPhase_scaled (H : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    (∫ τ : ℝ, lineFrequencyPhase τ (-z) * H (δ*τ)) =
      δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) (z/δ) := by
  let g : ℝ → ℂ := fun h => lineFrequencyPhase h (-(z/δ)) * H h
  have hphase (τ : ℝ) : lineFrequencyPhase (δ*τ) (-(z/δ)) = lineFrequencyPhase τ (-z) := by
    unfold lineFrequencyPhase
    congr 1
    push_cast
    have hne : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    field_simp [hne]
  calc
    _ = ∫ τ : ℝ, g (δ*τ) := by simp only [g, hphase]
    _ = δ⁻¹ • ∫ h : ℝ, g h := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hδ)]
    _ = _ := by
      congr 1
      rw [inverse_schwartz_real_eq_integral_exp]
      apply integral_congr_ae
      filter_upwards with τ
      unfold g lineFrequencyPhase
      congr 2
      push_cast
      ring

private theorem integral_atLine_horizontal (K : 𝓢(ℝ, ℂ)) (τ a u v : ℝ) :
    (∫ ξ : ℝ, lineFrequencyPhase ξ (-a) *
      (K (ξ-τ*u) * lineFrequencyPhase τ v)) =
      (𝓕⁻ K : 𝓢(ℝ, ℂ)) a * lineFrequencyPhase τ (v-a*u) := by
  let f : ℝ → ℂ := fun ξ => lineFrequencyPhase ξ (-a) *
    (K (ξ-τ*u) * lineFrequencyPhase τ v)
  change (∫ ξ : ℝ, f ξ) = _
  rw [inverse_schwartz_real_eq_integral_exp, ← integral_mul_const,
    ← integral_add_right_eq_self f (τ*u)]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold f
  rw [add_sub_cancel_right]
  have hp : lineFrequencyPhase (ξ+τ*u) (-a) * lineFrequencyPhase τ v =
      Complex.exp (↑(2 * Real.pi * ξ * a) * Complex.I) * lineFrequencyPhase τ (v-a*u) := by
    unfold lineFrequencyPhase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = K ξ * (lineFrequencyPhase (ξ+τ*u) (-a) * lineFrequencyPhase τ v) := by ac_rfl
    _ = _ := by rw [hp]; ac_rfl

/-- The iterated inverse transform for a fixed line with slope and intercept
`u,v`, evaluated at `a,b`. The vertical residual is `b+a*u-v`. -/
theorem integral_atLine_scaledInverse (H K : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (a b u v : ℝ) :
    (∫ τ : ℝ, lineFrequencyPhase τ (-b) * (H (δ*τ) *
      ∫ ξ : ℝ, lineFrequencyPhase ξ (-a) *
        (K (ξ-τ*u) * lineFrequencyPhase τ v))) =
      (𝓕⁻ K : 𝓢(ℝ, ℂ)) a * (δ⁻¹ • (𝓕⁻ H : 𝓢(ℝ, ℂ)) ((b+a*u-v)/δ)) := by
  simp_rw [integral_atLine_horizontal]
  rw [← integral_lineFrequencyPhase_scaled H hδ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with τ
  calc
    _ = (𝓕⁻ K : 𝓢(ℝ, ℂ)) a *
        ((lineFrequencyPhase τ (-b) * lineFrequencyPhase τ (v-a*u)) * H (δ*τ)) := by ac_rfl
    _ = _ := by
      rw [lineFrequencyPhase_mul_same, show -b + (v-a*u) = -(b+a*u-v) by ring]

end EffectiveDimension
