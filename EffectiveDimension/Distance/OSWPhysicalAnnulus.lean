/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWSlopeAnnulus

/-! # The scalar Fourier chart Jacobian and annular kernel energy -/

namespace EffectiveDimension

open MeasureTheory Set Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

private theorem abs_fourierChart (τ : ℝ) :
    |-(2*Real.pi)*τ| = (2*Real.pi)*|τ| := by
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2*Real.pi)]

/-- Exact substitution on an absolute-value annulus in the vertical
frequency variable. The characteristic-function coordinate is t = −2πτ. -/
theorem lintegral_fourierChart_annulus
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (S : ℝ) :
    (∫⁻ τ : ℝ in {τ | S ≤ |τ| ∧ |τ| ≤ 2*S}, F τ) =
      ENNReal.ofReal ((2*Real.pi)⁻¹) *
        ∫⁻ t : ℝ in {t | 2*Real.pi*S ≤ |t| ∧ |t| ≤ 2*(2*Real.pi*S)},
          F (-t/(2*Real.pi)) := by
  let c : ℝ := -(2*Real.pi)
  let U : Set ℝ := {τ | S ≤ |τ| ∧ |τ| ≤ 2*S}
  let V : Set ℝ := {t | 2*Real.pi*S ≤ |t| ∧ |t| ≤ 2*(2*Real.pi*S)}
  have hp : 0 < 2*Real.pi := by positivity
  have hc : c ≠ 0 := neg_ne_zero.mpr hp.ne'
  have hU : MeasurableSet U :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  let G := V.indicator (fun t => F (-t/(2*Real.pi)))
  have hg : Measurable G :=
    (hF.comp (measurable_id.neg.div_const _)).indicator hV
  have hscale (τ : ℝ) : -(c*τ)/(2*Real.pi) = τ := by
    dsimp [c]
    field_simp
  have hmem (τ : ℝ) : c*τ ∈ V ↔ τ ∈ U := by
    change (2*Real.pi*S ≤ |c*τ| ∧ |c*τ| ≤ 2*(2*Real.pi*S)) ↔
      (S ≤ |τ| ∧ |τ| ≤ 2*S)
    rw [show |c*τ| = (2*Real.pi)*|τ| from abs_fourierChart τ,
      show 2*(2*Real.pi*S) = (2*Real.pi)*(2*S) by ring,
      mul_le_mul_iff_right₀ hp, mul_le_mul_iff_right₀ hp]
  calc
    _ = ∫⁻ τ : ℝ, G (c*τ) := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr
      intro τ
      by_cases ht : τ ∈ U
      · rw [indicator_of_mem ht]
        unfold G
        rw [indicator_of_mem ((hmem τ).2 ht), hscale]
      · rw [indicator_of_notMem ht]
        unfold G
        rw [indicator_of_notMem (mt (hmem τ).1 ht)]
    _ = ∫⁻ t, G t ∂Measure.map (fun τ : ℝ => c • τ) volume := by
      simpa only [smul_eq_mul] using
        (lintegral_map hg (show Measurable (fun τ : ℝ => c*τ) from
          (continuous_const.mul continuous_id).measurable)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume hc, lintegral_smul_measure]
      simp only [Module.finrank_self, pow_one, smul_eq_mul, c, inv_neg, abs_neg,
        abs_of_pos (inv_pos.mpr hp)]
      rw [lintegral_indicator hV]

/-- Physical-frequency energy on S ≤ |τ| ≤ 2S. The scalar Jacobian is
explicit and the clamped Fourier-ball radius is in chart units. -/
theorem lintegral_sq_norm_lineFrequencyKernel_physicalAnnulus_le_atResolution
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {D B : ℝ≥0∞} {γ d S : ℝ} (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hS : 0 < S)
    (hB : ∀ τ, S ≤ |τ| → ENNReal.ofReal (‖m τ‖^2) ≤ B)
    (hcor : ∀ r : ℝ, d ≤ r →
      ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ D * (ENNReal.ofReal r)^γ) :
    let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
    let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
      ((SchwartzMap.seminorm ℝ 2 0) G))^2)
    (∫⁻ τ : ℝ in {τ | S ≤ |τ| ∧ |τ| ≤ 2*S}, ∫⁻ ξ : ℝ,
      ENNReal.ofReal (‖lineFrequencyKernel m K ν (ξ,τ)‖^2)) ≤
      ENNReal.ofReal ((2*Real.pi)⁻¹) * (B * (32 * C *
        (ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * D *
          ENNReal.ofReal (2*Real.pi*S) * (ENNReal.ofReal (max d (2*Real.pi*S)⁻¹))^γ))) := by
  dsimp only
  have hF : Measurable (fun τ : ℝ => ∫⁻ ξ : ℝ,
      ENNReal.ofReal (‖lineFrequencyKernel m K ν (ξ,τ)‖^2)) :=
    ((measurable_lineFrequencyKernel m K ν).norm.pow_const 2).ennreal_ofReal.lintegral_prod_left'
  rw [lintegral_fourierChart_annulus _ hF S]
  apply mul_le_mul' le_rfl
  apply lintegral_sq_norm_lineFrequencyKernel_annulus_le_atResolution m K ν
    hγ hγ₂ (by positivity : 0 < 2*Real.pi*S) _ hcor
  intro t ht
  apply hB
  have hp : 0 < 2*Real.pi := by positivity
  rw [abs_div, abs_neg, abs_of_pos hp, le_div_iff₀ hp, mul_comm S]
  exact ht

end EffectiveDimension
