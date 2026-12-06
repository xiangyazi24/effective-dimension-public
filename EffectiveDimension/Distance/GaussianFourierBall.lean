/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RieszGaussianPairing
import EffectiveDimension.Distance.Frostman

/-! Gaussian energy bounds for the Fourier mass in a frequency ball. -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- The planar Gaussian Fourier identity in characteristic-function
normalization. In this convention the radial cutoff is
`exp (-‖ξ‖²/R²)` and its spatial kernel has exponent `-R²‖x-y‖²/4`. -/
theorem planar_lintegral_gaussian_frequencyScale (μ : Measure PlanePoint)
    [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    (∫⁻ ξ : PlanePoint, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2 / R ^ 2) *
        ‖charFun μ ξ‖ ^ 2)) =
      ENNReal.ofReal (Real.pi * R ^ 2) *
        (∫⁻ p : PlanePoint × PlanePoint,
          ENNReal.ofReal (Real.exp (-(R ^ 2 * ‖p.1-p.2‖ ^ 2) / 4)) ∂(μ.prod μ)) := by
  have hpair := lintegral_gaussian_pair_energy μ (R ^ 2)⁻¹ (by positivity)
  have hcoef :
      (Real.pi / (R ^ 2)⁻¹) ^ ((Module.finrank ℝ PlanePoint : ℝ) / 2) =
        Real.pi * R ^ 2 := by
    simp [PlanePoint, div_inv_eq_mul]
  rw [hcoef] at hpair
  have hfreq (ξ : PlanePoint) : -(R ^ 2)⁻¹ * ‖ξ‖ ^ 2 = -‖ξ‖ ^ 2 / R ^ 2 := by
    rw [div_eq_mul_inv]
    ring
  have hspace (p : PlanePoint × PlanePoint) :
      -‖p.1-p.2‖ ^ 2 / (4 * (R ^ 2)⁻¹) = -(R ^ 2 * ‖p.1-p.2‖ ^ 2) / 4 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  simpa only [hfreq, hspace] using hpair.symm

/-- The Fourier mass of a planar finite measure in the closed
characteristic-function frequency ball of radius R is controlled by
the Gaussian pair energy at that scale. -/
theorem planar_lintegral_charFun_sq_closedBall_le_gaussian
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    (∫⁻ ξ : PlanePoint in Metric.closedBall (0 : PlanePoint) R,
        ENNReal.ofReal (‖charFun μ ξ‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp 1 * Real.pi * R ^ 2) *
        (∫⁻ p : PlanePoint × PlanePoint,
          ENNReal.ofReal (Real.exp (-(R ^ 2 * ‖p.1-p.2‖ ^ 2) / 4)) ∂(μ.prod μ)) := by
  let B := Metric.closedBall (0 : PlanePoint) R
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_indicator hB]
  calc
    _ ≤ ∫⁻ ξ : PlanePoint, ENNReal.ofReal (Real.exp 1) *
        ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2 / R ^ 2) * ‖charFun μ ξ‖ ^ 2) := by
      apply lintegral_mono
      intro ξ
      by_cases hξ : ξ ∈ B
      · dsimp only
        rw [Set.indicator_of_mem hξ,
          ← ENNReal.ofReal_mul (Real.exp_nonneg 1)]
        apply ENNReal.ofReal_le_ofReal
        have hξR : ‖ξ‖ ≤ R := by simpa [B] using hξ
        have hs : ‖ξ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξR 2
        have hs' : ‖ξ‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hs)
        rw [← mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_left (by positivity)
          (Real.one_le_exp_iff.mpr (by simpa only [neg_div, sub_eq_add_neg] using sub_nonneg.mpr hs'))
      · rw [Set.indicator_of_notMem hξ]
        exact bot_le
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        planar_lintegral_gaussian_frequencyScale μ hR, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_nonneg 1)]
      congr 2
      ring

end Kolmogorov.PointToSet
