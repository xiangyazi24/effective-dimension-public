/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The Gaussian pairing that connects finite-measure Riesz energy with the
squared characteristic function. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem int_gauss_char (b : ℝ) (hb : 0 < b) (z : V) :
    (∫ ξ : V, (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (⟪z, ξ⟫_ℝ * Complex.I)) =
    ((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (4*b)) : ℝ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (by positivity)]
  push_cast
  simp_rw [← Complex.exp_add]
  convert GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) (by simpa using hb) Complex.I z using 2
  · funext ξ
    rw [mul_comm (Complex.I) _]
  · simp [Complex.I_sq]

omit [BorelSpace V] in
private theorem charFun_conj_product (μ : Measure V) [IsFiniteMeasure μ] (ξ : V) :
    (∫ p : V × V, Complex.exp (⟪p.1-p.2, ξ⟫_ℝ * Complex.I) ∂(μ.prod μ)) =
      (‖charFun μ ξ‖ ^ 2 : ℝ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← charFun_neg]
  simp_rw [charFun_apply, ← integral_prod_mul, inner_sub_left]
  congr 1
  funext p
  rw [← Complex.exp_add, inner_neg_right]
  push_cast
  ring_nf

/-- Fourier pairing for one Gaussian scale, in the characteristic-function
normalization. It holds for every finite Borel measure, including atomic ones. -/
theorem integral_gaussian_pair_energy (μ : Measure V) [IsFiniteMeasure μ]
    (b : ℝ) (hb : 0 < b) :
    ((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2)) *
        (∫ p : V × V, Real.exp (-‖p.1-p.2‖ ^ 2 / (4*b)) ∂(μ.prod μ)) =
      ∫ ξ : V, Real.exp (-b * ‖ξ‖ ^ 2) * ‖charFun μ ξ‖ ^ 2 := by
  let F : (V × V) × V → ℂ := fun q =>
    (Real.exp (-b * ‖q.2‖ ^ 2) : ℂ) *
      Complex.exp (⟪q.1.1-q.1.2, q.2⟫_ℝ * Complex.I)
  have hG : Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (b : ℂ)) (by simpa using hb) 0 (0 : V)
    convert h.norm using 1
    funext ξ
    simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdom : Integrable (fun q : (V × V) × V => (1 : ℝ) *
      Real.exp (-b * ‖q.2‖ ^ 2)) ((μ.prod μ).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hG
  have hF : Integrable F ((μ.prod μ).prod volume) := by
    apply hdom.mono'
    · exact (show Continuous F by fun_prop).aestronglyMeasurable
    · refine ae_of_all _ fun q => ?_
      rw [show F q = (Real.exp (-b * ‖q.2‖ ^ 2) : ℂ) *
        Complex.exp (⟪q.1.1-q.1.2, q.2⟫_ℝ * Complex.I) from rfl]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_exp, Complex.mul_re]
      simp
  have hs := integral_integral_swap (f := fun (p : V × V) (ξ : V) => F (p,ξ)) hF
  simp only [F] at hs
  conv at hs =>
    lhs
    arg 2
    ext p
    rw [int_gauss_char b hb]
  conv at hs =>
    rhs
    arg 2
    ext ξ
    rw [integral_const_mul, charFun_conj_product]
  rw [← integral_const_mul]
  apply Complex.ofReal_injective
  simp only [← Complex.ofReal_mul] at hs
  exact (integral_ofReal (𝕜 := ℂ)).symm.trans (hs.trans (integral_ofReal (𝕜 := ℂ)))

/-- Nonnegative-integral form of the Gaussian pairing, suitable for Tonelli. -/
theorem lintegral_gaussian_pair_energy (μ : Measure V) [IsFiniteMeasure μ]
    (b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal ((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2)) *
        (∫⁻ p : V × V, ENNReal.ofReal (Real.exp (-‖p.1-p.2‖ ^ 2 / (4*b))) ∂(μ.prod μ)) =
      ∫⁻ ξ : V, ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2) * ‖charFun μ ξ‖ ^ 2) := by
  have hc : 0 ≤ (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) := by positivity
  have hp : Integrable (fun p : V × V => Real.exp (-‖p.1-p.2‖ ^ 2 / (4*b))) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hG : Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (b : ℂ)) (by simpa using hb) 0 (0 : V)
    convert h.norm using 1
    funext ξ
    simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hspec : Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖ ^ 2) * ‖charFun μ ξ‖ ^ 2) :=
    (hG.mul_const ((μ.real Set.univ)^2)).mono
      (by fun_prop) (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
        exact norm_charFun_le ξ)
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul hc, integral_gaussian_pair_energy μ b hb,
    ofReal_integral_eq_lintegral_ofReal hspec (ae_of_all _ fun _ => by positivity)]


end
end Kolmogorov.PointToSet


