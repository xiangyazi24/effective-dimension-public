/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWKernelPairing
import EffectiveDimension.Distance.OSWSlopeBand
import EffectiveDimension.Distance.OSWFourierResolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # The point spectrum in the Euclidean chart -/

namespace Kolmogorov.PointToSet

open MeasureTheory EffectiveDimension Metric Set
open scoped RealInnerProductSpace ENNReal

/-- The spectrum of the point measure in pair coordinates agrees with the
Euclidean characteristic function at frequency multiplied by (2pi). -/
theorem lineKernelPointSpectrum_eq_charFun
    (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ) :
    lineKernelPointSpectrum μ f =
      charFun (Measure.map oswBandPlane μ) ((2 * Real.pi) • oswBandPlane f) := by
  rw [lineKernelPointSpectrum, charFun_apply,
    integral_map oswBandPlane.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with p
  have hi : ⟪oswBandPlane p, oswBandPlane f⟫ = p.1 * f.1 + p.2 * f.2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change ⟪p.1, f.1⟫ + ⟪p.2, f.2⟫ = _
    simp [mul_comm]
  rw [real_inner_smul_right, hi, lineKernelInversePhase, lineFrequencyPhase,
    lineFrequencyPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem chart_preserving : MeasurePreserving oswBandPlane volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

/-- The pullback of a frequency ball through the positive-phase conversion has
an exact squared-spectrum energy with the two-dimensional Jacobian. -/
theorem lintegral_lineKernelPointSpectrum_sq_onBall
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (R : ℝ) :
    (∫⁻ f : ℝ × ℝ in (fun f => (2*Real.pi) • oswBandPlane f) ⁻¹' closedBall 0 R,
      ENNReal.ofReal (‖lineKernelPointSpectrum μ f‖^2)) =
      ENNReal.ofReal (|(2*Real.pi)⁻¹|^2) *
        ∫⁻ z : PlanePoint in closedBall 0 R,
          ENNReal.ofReal (‖charFun (μ.map oswBandPlane) z‖^2) := by
  let F := fun z : PlanePoint => ENNReal.ofReal (‖charFun (μ.map oswBandPlane) z‖^2)
  let A := closedBall (0 : PlanePoint) R
  let S := fun z : PlanePoint => (2*Real.pi) • z
  have hA : MeasurableSet A := isClosed_closedBall.measurableSet
  have hS : Measurable S := by unfold S; fun_prop
  have hF : Measurable F := (measurable_charFun.norm.pow_const 2).ennreal_ofReal
  have hH : Measurable (A.indicator F) := hF.indicator hA
  have hπ : 2*Real.pi ≠ 0 := by positivity
  simp only [lineKernelPointSpectrum_eq_charFun]
  change (∫⁻ f : ℝ × ℝ in (S ∘ oswBandPlane) ⁻¹' A, F (S (oswBandPlane f))) = _
  rw [← lintegral_indicator ((hS.comp oswBandPlane.measurable) hA)]
  calc
    _ = ∫⁻ f : ℝ × ℝ, (A.indicator F) (S (oswBandPlane f)) := by
      apply lintegral_congr
      intro f
      by_cases hf : S (oswBandPlane f) ∈ A <;> simp [hf]
    _ = ∫⁻ z : PlanePoint, (A.indicator F) (S z) := by
      have he := lintegral_map (hH.comp hS) oswBandPlane.measurable (μ := volume)
      rw [chart_preserving.map_eq] at he
      exact he.symm
    _ = ∫⁻ z : PlanePoint, A.indicator F z ∂Measure.map S volume :=
      (lintegral_map hH hS).symm
    _ = _ := by
      rw [show S = (fun z : PlanePoint => (2*Real.pi) • z) from rfl,
        Measure.map_addHaar_smul volume hπ, lintegral_smul_measure,
        lintegral_indicator hA]
      simp [PlanePoint, ← inv_pow, A, F]

/-- The physical point spectrum on the same frequency ball is bounded by the
finite-resolution pair constant with its actual frequency Jacobian. -/
theorem lintegral_lineKernelPointSpectrum_sq_onBall_le_atResolution
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {D : ℝ≥0∞} {γ d R : ℝ}
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R)
    (hcor : ∀ r : ℝ, d ≤ r →
      ((μ.map oswBandPlane).prod (μ.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ D * (ENNReal.ofReal r)^γ) :
    (∫⁻ f : ℝ × ℝ in (fun f => (2*Real.pi) • oswBandPlane f) ⁻¹' closedBall 0 R,
      ENNReal.ofReal (‖lineKernelPointSpectrum μ f‖^2)) ≤
      ENNReal.ofReal (|(2*Real.pi)⁻¹|^2) *
        (ENNReal.ofReal (27 * Real.exp 1 * Real.pi) * D * ENNReal.ofReal (R^2) *
          (ENNReal.ofReal (max d R⁻¹))^γ) := by
  rw [lintegral_lineKernelPointSpectrum_sq_onBall]
  exact mul_le_mul' le_rfl
    (planar_lintegral_charFun_sq_closedBall_le_atResolution
      (μ.map oswBandPlane) hγ hγ₂ hR hcor)

end Kolmogorov.PointToSet
