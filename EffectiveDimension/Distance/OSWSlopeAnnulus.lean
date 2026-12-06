/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWSlopeSummation
import EffectiveDimension.Distance.OSWSlopeShell

/-! # Full-slope energy on a vertical Fourier annulus -/

namespace EffectiveDimension

open MeasureTheory Set Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

/-- Full horizontal energy on a nonzero vertical annulus, expressed in
characteristic-function coordinates t = −2πτ. The remaining change
from dt to dτ is a scalar Lebesgue substitution. -/
theorem lintegral_sq_norm_lineFrequencyKernel_annulus_le_atResolution
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {D B : ℝ≥0∞} {γ d R : ℝ} (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R)
    (hB : ∀ t, R ≤ |t| → ENNReal.ofReal (‖m (-t/(2*Real.pi))‖^2) ≤ B)
    (hcor : ∀ r : ℝ, d ≤ r →
      ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ D * (ENNReal.ofReal r)^γ) :
    let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
    let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
      ((SchwartzMap.seminorm ℝ 2 0) G))^2)
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R}, ∫⁻ ξ : ℝ,
      ENNReal.ofReal (‖lineFrequencyKernel m K ν (ξ,-t/(2*Real.pi))‖^2)) ≤
      B * (32 * C * (ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * D *
        ENNReal.ofReal R * (ENNReal.ofReal (max d R⁻¹))^γ)) := by
  dsimp only
  let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
  let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
    ((SchwartzMap.seminorm ℝ 2 0) G))^2)
  let J := ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * D *
    ENNReal.ofReal R * (ENNReal.ofReal (max d R⁻¹))^γ
  let T : Set ℝ := {t | R ≤ |t| ∧ |t| ≤ 2*R}
  let F (p : ℝ × ℝ) := ENNReal.ofReal (‖charFun (ν.map oswBandPlane)
    (oswBandPlane (p.2*p.1,p.2))‖^2)
  let w (p : ℝ × ℝ) := ENNReal.ofReal (‖G (-p.1)‖^2)
  have hF : Measurable F := by
    unfold F
    exact ((measurable_charFun.comp (oswBandPlane.measurable.comp
      ((measurable_snd.mul measurable_fst).prodMk measurable_snd))).norm.pow_const 2).ennreal_ofReal
  have hw : Measurable w := by
    unfold w
    exact ((G.continuous.measurable.comp measurable_fst.neg).norm.pow_const 2).ennreal_ofReal
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hwin (A : ℝ) (hA : 1 ≤ A) :
      (∫⁻ p : ℝ × ℝ in {p | |p.1| ≤ A}, F p ∂(volume.prod (volume.restrict T))) ≤
        J * ENNReal.ofReal (A^2) := by
    have hrect : {p : ℝ × ℝ | |p.1| ≤ A} = Icc (-A) A ×ˢ (univ : Set ℝ) := by
      ext p; simp [abs_le]
    rw [hrect, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm' _ hF]
    exact lintegral_oswSlopeBand_charFun_sq_le_atResolution
      (ν.map oswBandPlane) hγ hγ₂ hR hA hcor
  have hsum := lintegral_mul_le_of_slopeWindow (volume.prod (volume.restrict T))
    Prod.fst measurable_fst F hF w J C (fun p => by
      simpa only [w, abs_neg] using ofReal_sq_norm_schwartz_le_slopeWeight G (-p.1)) hwin
  change _ ≤ B * (32 * C * J)
  calc
    _ ≤ ∫⁻ t in T, ∫⁻ a : ℝ, B * (w (a,t) * F (a,t)) := by
      refine lintegral_mono_ae ((ae_restrict_iff' hT).2 (ae_of_all _ fun t ht => ?_))
      rw [lintegral_sq_norm_lineFrequencyKernel_slice_eq_charFun,
        ← lintegral_neg_eq_self]
      apply lintegral_mono
      intro a
      have hπ : (2*Real.pi) ≠ 0 := by positivity
      have h₁ : 2*Real.pi*((-t/(2*Real.pi))*(-a)) = t*a := by field_simp
      have h₂ : -(2*Real.pi*(-t/(2*Real.pi))) = t := by field_simp
      dsimp only
      rw [h₁, h₂, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (‖m (-t/(2*Real.pi))‖^2) * w (a,t) * F (a,t) ≤
        B * (w (a,t) * F (a,t))
      rw [mul_assoc]
      exact mul_le_mul' (hB t ht.1) le_rfl
    _ = ∫⁻ p : ℝ × ℝ, B * (w p * F p) ∂(volume.prod (volume.restrict T)) :=
      (lintegral_prod_symm' _ (measurable_const.mul (hw.mul hF))).symm
    _ ≤ _ := by
      rw [lintegral_const_mul B (f := fun p => w p * F p) (hw.mul hF)]
      exact mul_le_mul' le_rfl hsum

end EffectiveDimension
