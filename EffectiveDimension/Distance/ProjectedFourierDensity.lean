/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
namespace Kolmogorov.PointToSet
open MeasureTheory Complex
open scoped ENNReal FourierTransform BoundedContinuousFunction
theorem fourier_of_nonnegative_density_eq_charFun
    (h : ℝ →ᵇ ℝ) (hn : ∀ x, 0 ≤ h x) (ξ : ℝ) :
    (𝓕 (fun x => (h x : ℂ))) ξ =
    charFun ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (h x))) (-(2 * Real.pi * ξ)) := by
  rw [charFun_apply_real, Real.fourier_eq']
  have hm : Measurable (fun x => Real.toNNReal (h x)) := h.continuous.measurable.real_toNNReal
  change _ = ∫ x : ℝ, _ ∂(volume : Measure ℝ).withDensity (fun x => ↑(Real.toNNReal (h x)))
  rw [integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Real.toNNReal_of_nonneg (hn x), Algebra.smul_def]
  change Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) : ℂ) * I) * (h x : ℂ) =
    (h x : ℂ) * Complex.exp ((↑(-(2 * Real.pi * ξ)) : ℂ) * ↑x * I)
  rw [mul_comm (h x : ℂ)]
  congr 2
  simp
  ring
end Kolmogorov.PointToSet
