/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenConvDensity
import EffectiveDimension.Distance.OrponenProjectedRegularity
import EffectiveDimension.Distance.OrponenSchwartzDecay
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal Topology FourierTransform BoundedContinuousFunction ContDiff
/-- For every positive radius we realize a normalized compact bump, its
continuous compactly supported convolution density and all projected
Fourier representatives. -/
theorem exists_prob_bump_marginal_regularity
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (r : ℝ) (hr : 0 < r) :
    ∃ (κ : ProbabilityMeasure PlanePoint) (f : PlanePoint → ℝ≥0∞),
      (∀ᵐ z ∂(κ : Measure PlanePoint), ‖z‖ ≤ r) ∧ Measurable f ∧
      μ ∗ (κ : Measure PlanePoint) = (volume : Measure PlanePoint).withDensity f ∧
      (∀ (e : PlanePoint), ‖e‖ = 1 →
        ∃ h : ℝ →ᵇ ℝ, (∀ t : ℝ, 0 ≤ h t) ∧
          (∀ t, ENNReal.ofReal (h t) = radialProjectedDensity e f t) ∧
          Integrable (fun t => (h t : ℂ)) ∧ Integrable (𝓕 (fun t => (h t : ℂ)))) := by
  let φ : ContDiffBump (0 : PlanePoint) := ⟨r/2, r, half_pos hr, by linarith⟩
  let a : PlanePoint → ℝ := φ.normed volume
  have hane (x : PlanePoint) : 0 ≤ a x := φ.nonneg_normed x
  have hact : Continuous a := φ.continuous_normed
  have hav (x : PlanePoint) (hx : r ≤ ‖x‖) : a x = 0 := by
    by_contra hn
    have hm : x ∈ Function.support a := hn
    rw [show a = φ.normed volume from rfl, φ.support_normed_eq] at hm
    exact not_lt_of_ge hx (by simpa [Metric.mem_ball, dist_zero_right, φ] using hm)
  let b : PlanePoint →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup a hact
    (∫ x : PlanePoint, φ x)⁻¹ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hane x)]
      change φ x / _ ≤ _
      rw [← one_div]
      exact div_le_div_of_nonneg_right φ.le_one φ.integral_pos.le)
  let m : Measure PlanePoint := (volume : Measure PlanePoint).withDensity (fun x => ENNReal.ofReal (a x))
  have hm : IsProbabilityMeasure m := by
    constructor
    dsimp only [m]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (Filter.Eventually.of_forall hane),
      φ.integral_normed, ENNReal.ofReal_one]
  let κ : ProbabilityMeasure PlanePoint := ⟨m, hm⟩
  have hk : ∀ᵐ z ∂(κ : Measure PlanePoint), ‖z‖ ≤ r := by
    change ∀ᵐ z ∂m, ‖z‖ ≤ r
    rw [ae_iff]
    change ((volume : Measure PlanePoint).withDensity (fun x => ENNReal.ofReal (a x)))
      {z | ¬‖z‖ ≤ r} = 0
    have hs : MeasurableSet {z : PlanePoint | ¬‖z‖ ≤ r} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [withDensity_apply _ hs]
    apply setLIntegral_eq_zero hs
    intro z hz
    simp [hav z (lt_of_not_ge hz).le]
  obtain ⟨h, hhn, hh, hconv⟩ := exists_measure_conv_continuous_density μ b hane
  have hconv' : μ ∗ (κ : Measure PlanePoint) =
      (volume : Measure PlanePoint).withDensity (fun z => ENNReal.ofReal (h z)) := hconv
  refine ⟨κ, fun z => ENNReal.ofReal (h z), hk, ENNReal.measurable_ofReal.comp h.continuous.measurable,
    hconv', ?_⟩
  have hsup (z : PlanePoint) (hz : R+r ≤ ‖z‖) : h z = 0 := by
    rw [hh]
    apply integral_eq_zero_of_ae
    filter_upwards [hμ] with y hy
    have hineq := norm_add_le (z-y) y
    rw [sub_add_cancel] at hineq
    exact hav (z-y) (by linarith)
  obtain ⟨A, hAn, hA⟩ := exists_charFun_decay_of_smooth_density a hane φ.contDiff_normed
    φ.hasCompactSupport_normed
  have hfq (w : PlanePoint) :
      ‖charFun (μ ∗ (κ : Measure PlanePoint)) w‖ ≤
        (μ.real univ * A) * (1+‖w‖^2)⁻¹ := by
    rw [charFun_conv, norm_mul, mul_assoc]
    exact mul_le_mul (norm_charFun_le w) (hA w) (norm_nonneg _)
      (by simp [measureReal_def])
  intro e he
  exact projected_fourier_regularity_of_charFun_decay h hhn (R+r) (by positivity) hsup
    (μ ∗ (κ : Measure PlanePoint)) hconv' _ (by positivity) hfq e he
end Kolmogorov.PointToSet
