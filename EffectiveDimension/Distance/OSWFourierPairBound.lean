/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.GaussianFourierBall
import EffectiveDimension.Distance.GaussianPairCorrelation

/-! # A finite-scale Fourier moment from pair concentration -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- A planar measure with a pair bound of exponent γ at radii at least δ
has Fourier squared mass in its frequency R-ball bounded by a universal
constant times D times R^(2−γ), whenever δ ≤ 1/R. This covers both the
point measure and the averaged line-coordinate measure in the weighted
thin-tube incidence estimate. Fourier frequency is in characteristic-
function normalization. -/
theorem planar_lintegral_charFun_sq_closedBall_le_of_pairCorrelation
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] {D : ℝ≥0∞} {γ δ R : ℝ}
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R) (hδ : δ ≤ R⁻¹)
    (hcor : ∀ r : ℝ, δ ≤ r →
      (μ.prod μ) {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤
        D * (ENNReal.ofReal r)^γ) :
    (∫⁻ ξ : PlanePoint in closedBall 0 R, ENNReal.ofReal (‖charFun μ ξ‖^2)) ≤
      ENNReal.ofReal (27 * Real.exp 1 * Real.pi) * D * (ENNReal.ofReal R)^(2-γ) := by
  have htail := gaussianQuarterPairEnergy_le_of_correlation μ D γ δ R hγ hγ₂ hR hδ hcor
  have htail' : (∫⁻ p : PlanePoint × PlanePoint,
      ENNReal.ofReal (Real.exp (-(R ^ 2 * ‖p.1-p.2‖ ^ 2) / 4)) ∂(μ.prod μ)) ≤
      27 * D * (ENNReal.ofReal R⁻¹)^γ := by
    simpa only [dist_eq_norm] using htail
  refine (planar_lintegral_charFun_sq_closedBall_le_gaussian μ hR).trans
    ((mul_le_mul' le_rfl htail').trans_eq ?_)
  have hrpow : ENNReal.ofReal (R^2) * (ENNReal.ofReal R⁻¹)^γ =
      (ENNReal.ofReal R)^(2-γ) := by
    rw [ENNReal.ofReal_pow hR.le, ENNReal.ofReal_inv_of_pos hR,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_two,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top]
    congr 1
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg 1) Real.pi_pos.le), ← hrpow,
    show 27 * Real.exp 1 * Real.pi = 27 * (Real.exp 1 * Real.pi) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 27)]
  rw [show ENNReal.ofReal 27 = (27 : ℝ≥0∞) by norm_num]
  ac_rfl

/-- A Frostman ball bound gives a pair-distance tail without any
spatial discretization or a regularity assumption on the support. -/
theorem FrostmanBallBound.pairDistance_le
    {μ : Measure PlanePoint} [IsFiniteMeasure μ]
    {p : ℝ≥0} {C : ℝ} (hμ : FrostmanBallBound μ p C)
    {r : ℝ} (hr : 0 < r) :
    (μ.prod μ) {z : PlanePoint × PlanePoint | dist z.1 z.2 ≤ r} ≤
      (ENNReal.ofReal (C * (2:ℝ)^(p:ℝ)) * μ univ) * (ENNReal.ofReal r)^(p:ℝ) := by
  let A : Set (PlanePoint × PlanePoint) := {z | dist z.1 z.2 ≤ r}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  rw [Measure.prod_apply hA]
  calc
    _ ≤ ∫⁻ _ : PlanePoint, ENNReal.ofReal (C * (2*r)^(p:ℝ)) ∂μ := by
      apply lintegral_mono
      intro x
      have hsub : Prod.mk x ⁻¹' A ⊆ ball x (2*r) := by
        intro y hy
        have h : dist x y ≤ r := hy
        exact mem_ball.mpr (by rw [dist_comm]; linarith)
      exact (measure_mono hsub).trans (hμ.bound x (2*r) (by positivity))
    _ = _ := by
      rw [lintegral_const, Real.mul_rpow (by norm_num) hr.le, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg hμ.constant_pos.le (Real.rpow_nonneg (by norm_num) _)),
        ← ENNReal.ofReal_rpow_of_pos hr]
      ac_rfl

/-- The planar Fourier mass of a p-Frostman measure in a frequency ball
grows at most as R^(2−p) in characteristic-function normalization. -/
theorem FrostmanBallBound.charFun_sq_closedBall_le
    {μ : Measure PlanePoint} [IsFiniteMeasure μ]
    {p : ℝ≥0} {C : ℝ} (hμ : FrostmanBallBound μ p C)
    (hp : (p:ℝ) ≤ 2) {R : ℝ} (hR : 0 < R) :
    (∫⁻ ξ : PlanePoint in closedBall 0 R, ENNReal.ofReal (‖charFun μ ξ‖^2)) ≤
      ENNReal.ofReal (27 * Real.exp 1 * Real.pi) *
        (ENNReal.ofReal (C*(2:ℝ)^(p:ℝ)) * μ univ) * (ENNReal.ofReal R)^(2-(p:ℝ)) :=
  planar_lintegral_charFun_sq_closedBall_le_of_pairCorrelation μ p.coe_nonneg hp hR le_rfl
    (fun _ hs => hμ.pairDistance_le ((inv_pos.mpr hR).trans_le hs))

end Kolmogorov.PointToSet
