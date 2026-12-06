/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAnnularDensity
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Pairing with a planar line-coordinate spectrum -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric
open scoped ENNReal NNReal

private theorem oswBandPlane_volume_preserving :
    MeasurePreserving oswBandPlane volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

/-- Frequency mass on any chart subset of a planar ball is bounded
by the corresponding planar mass. -/
theorem lintegral_oswBandPlane_restrict_le
    (F : PlanePoint → ℝ≥0∞) (hF : Measurable F)
    {S : Set (ℝ × ℝ)} {R : ℝ}
    (hS : S ⊆ oswBandPlane ⁻¹' closedBall 0 R) :
    (∫⁻ p : ℝ × ℝ in S, F (oswBandPlane p)) ≤
      ∫⁻ z : PlanePoint in closedBall 0 R, F z := by
  let C : Set PlanePoint := closedBall 0 R
  have hC : MeasurableSet C := isClosed_closedBall.measurableSet
  refine (lintegral_mono_set hS).trans_eq ?_
  rw [← lintegral_indicator (oswBandPlane.measurable hC)]
  calc
    _ = ∫⁻ p : ℝ × ℝ, C.indicator F (oswBandPlane p) := by
      apply lintegral_congr
      intro p
      by_cases hp : oswBandPlane p ∈ C
      · exact (indicator_of_mem hp _).trans (indicator_of_mem hp _).symm
      · exact (indicator_of_notMem hp _).trans (indicator_of_notMem hp _).symm
    _ = _ := by
      rw [oswBandPlane_volume_preserving.lintegral_comp (hF.indicator hC),
        lintegral_indicator hC]

theorem lintegral_oswBandPlane_charFun_sq_le_of_pairCorrelation
    (ν : Measure PlanePoint) [IsFiniteMeasure ν] {D : ℝ≥0∞} {γ d R : ℝ}
    {S : Set (ℝ × ℝ)} (hS : S ⊆ oswBandPlane ⁻¹' closedBall 0 R)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R) (hd : d ≤ R⁻¹)
    (hcor : ∀ r : ℝ, d ≤ r →
      (ν.prod ν) {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤
        D * (ENNReal.ofReal r)^γ) :
    (∫⁻ p : ℝ × ℝ in S, ENNReal.ofReal (‖charFun ν (oswBandPlane p)‖^2)) ≤
      ENNReal.ofReal (27 * Real.exp 1 * Real.pi) * D * (ENNReal.ofReal R)^(2-γ) := by
  have hν : Measurable (fun z : PlanePoint => ENNReal.ofReal (‖charFun ν z‖^2)) :=
    (measurable_charFun.norm.pow_const 2).ennreal_ofReal
  exact (lintegral_oswBandPlane_restrict_le _ hν hS).trans
    (planar_lintegral_charFun_sq_closedBall_le_of_pairCorrelation ν hγ hγ₂ hR hd hcor)

/-- Cauchy–Schwarz against the line-coordinate spectrum, with the
line factor estimated directly by pair correlation. The input spectrum
can be any measurable nonnegative amplitude. -/
theorem lintegral_oswLineSpectrum_mul_le
    (ν : Measure PlanePoint) [IsFiniteMeasure ν]
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) {D : ℝ≥0∞} {γ d R : ℝ}
    {S : Set (ℝ × ℝ)} (hS : S ⊆ oswBandPlane ⁻¹' closedBall 0 R)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hR : 0 < R) (hd : d ≤ R⁻¹)
    (hcor : ∀ r : ℝ, d ≤ r →
      (ν.prod ν) {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤
        D * (ENNReal.ofReal r)^γ) :
    (∫⁻ p : ℝ × ℝ in S, F p * ENNReal.ofReal ‖charFun ν (oswBandPlane p)‖) ≤
      (∫⁻ p : ℝ × ℝ in S, (F p)^2) ^ (1/2 : ℝ) *
        (ENNReal.ofReal (27 * Real.exp 1 * Real.pi) * D *
          (ENNReal.ofReal R)^(2-γ)) ^ (1/2 : ℝ) := by
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ‖charFun ν (oswBandPlane p)‖
  have hG : Measurable G :=
    (measurable_charFun.comp oswBandPlane.measurable).norm.ennreal_ofReal
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
    Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hHolder
  refine hHolder.trans (mul_le_mul' le_rfl ?_)
  have hpow (p : ℝ × ℝ) : G p ^ 2 =
      ENNReal.ofReal (‖charFun ν (oswBandPlane p)‖^2) := by
    exact (ENNReal.ofReal_pow (norm_nonneg _) _).symm
  simp only [hpow]
  exact ENNReal.rpow_le_rpow
    (lintegral_oswBandPlane_charFun_sq_le_of_pairCorrelation ν hS hγ hγ₂ hR hd hcor)
    (by norm_num)

end Kolmogorov.PointToSet
