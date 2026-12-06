/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWFourierPairBound

/-! # Fourier ball estimates with a spatial resolution threshold -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-- A pair-distance estimate above resolution d suffices at every positive
Fourier radius. Beyond d⁻¹ the pair factor uses d, while the ambient
frequency ball retains its actual radius. -/
theorem planar_lintegral_charFun_sq_closedBall_le_atResolution
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] {D : ℝ≥0∞} {γ d R : ℝ}
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R)
    (hcor : ∀ r : ℝ, d ≤ r →
      (μ.prod μ) {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤
        D * (ENNReal.ofReal r)^γ) :
    (∫⁻ ξ : PlanePoint in closedBall 0 R, ENNReal.ofReal (‖charFun μ ξ‖^2)) ≤
      ENNReal.ofReal (27 * Real.exp 1 * Real.pi) * D * ENNReal.ofReal (R^2) *
        (ENNReal.ofReal (max d R⁻¹))^γ := by
  let q := max d R⁻¹
  have hq : 0 < q := (inv_pos.mpr hR).trans_le (le_max_right _ _)
  have hqR : q⁻¹ ≤ R := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hR)
      (le_max_right d R⁻¹)
  have htail := gaussianQuarterPairEnergy_le_of_correlation μ D γ d q⁻¹ hγ hγ₂
    (inv_pos.mpr hq) (by simpa only [inv_inv] using le_max_left d R⁻¹) hcor
  simp only [inv_inv, dist_eq_norm] at htail
  refine (planar_lintegral_charFun_sq_closedBall_le_gaussian μ hR).trans ?_
  have hmono :
      (∫⁻ p : PlanePoint × PlanePoint,
        ENNReal.ofReal (Real.exp (-(R^2 * ‖p.1-p.2‖^2) / 4)) ∂(μ.prod μ)) ≤
      ∫⁻ p : PlanePoint × PlanePoint,
        ENNReal.ofReal (Real.exp (-(q⁻¹^2 * ‖p.1-p.2‖^2) / 4)) ∂(μ.prod μ) := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hs := pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hqR 2
    have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖p.1-p.2‖)
    linarith
  refine (mul_le_mul' le_rfl (hmono.trans htail)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp 1 * Real.pi),
    show 27 * Real.exp 1 * Real.pi = 27 * (Real.exp 1 * Real.pi) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 27)]
  rw [show ENNReal.ofReal 27 = (27 : ℝ≥0∞) by norm_num]
  ac_rfl

end Kolmogorov.PointToSet
