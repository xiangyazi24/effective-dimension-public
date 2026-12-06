/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RieszGaussianPairing

/-!
# The Gaussian high–low splitting for a pair of finite measures

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 2.6 (text l. 252–330). The paper splits a smooth
tube bump `f = f^h + f^l` with a frequency cutoff `ψ_B`. Here both the incidence kernel and the cutoff are Gaussian,
so every step is an explicit identity:

* `integral_gaussian_pair_bilinear`: for finite measures `μ, ν` on a finite-dimensional real inner product space,
  `(π/b)^{d/2} ∫∫ e^{-|x-y|²/(4b)} dμ dν = ∫ e^{-b|ξ|²} μ̂(ξ) conj(ν̂(ξ)) dξ` (characteristic-function normalization).
* `gaussian_high_low`: for `0 < b₁ ≤ b₂` and every `t > 0`,
  `G(b₁) - G(b₂) ≤ (t/2) ∫ W |μ̂|² + (1/(2t)) ∫ W |ν̂|²` with `G(b) = (π/b)^{d/2} ∫∫ e^{-|x-y|²/(4b)} dμ dν` and the
  nonnegative weight `W = e^{-b₁|ξ|²} - e^{-b₂|ξ|²}`. The `G(b₂)` term is the low-frequency part, the right side the
  high-frequency part.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : V)
  convert h.norm using 1
  funext ξ
  simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

private theorem int_gauss_char' (b : ℝ) (hb : 0 < b) (z : V) :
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
private theorem charFun_mul_conj (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : V) :
    (∫ p : V × V, Complex.exp (⟪p.1-p.2, ξ⟫_ℝ * Complex.I) ∂(μ.prod ν)) =
      charFun μ ξ * conj (charFun ν ξ) := by
  rw [← charFun_neg]
  simp_rw [charFun_apply, ← integral_prod_mul, inner_sub_left]
  congr 1
  funext p
  rw [← Complex.exp_add, inner_neg_right]
  push_cast
  ring_nf

/-- **Bilinear Gaussian pairing.** -/
theorem integral_gaussian_pair_bilinear (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : ℝ) (hb : 0 < b) :
    (((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        ∫ p : V × V, Real.exp (-‖p.1-p.2‖ ^ 2 / (4*b)) ∂(μ.prod ν) : ℝ) : ℂ) =
      ∫ ξ : V, (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * (charFun μ ξ * conj (charFun ν ξ)) := by
  let F : (V × V) × V → ℂ := fun q =>
    (Real.exp (-b * ‖q.2‖ ^ 2) : ℂ) * Complex.exp (⟪q.1.1-q.1.2, q.2⟫_ℝ * Complex.I)
  have hG := integrable_exp_neg_mul_norm_sq (V := V) hb
  have hdom : Integrable (fun q : (V × V) × V => (1 : ℝ) *
      Real.exp (-b * ‖q.2‖ ^ 2)) ((μ.prod ν).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hG
  have hF : Integrable F ((μ.prod ν).prod volume) := by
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
    rw [int_gauss_char' b hb]
  conv at hs =>
    rhs
    arg 2
    ext ξ
    rw [integral_const_mul, charFun_mul_conj]
  rw [← hs, ← integral_const_mul]
  exact integral_ofReal.symm

/-- The real Gaussian pair functional `G(b) = (π/b)^{d/2} ∫∫ e^{-|x-y|²/(4b)} dμ dν`. -/
def gaussPair (μ ν : Measure V) (b : ℝ) : ℝ :=
  (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
    ∫ p : V × V, Real.exp (-‖p.1-p.2‖ ^ 2 / (4*b)) ∂(μ.prod ν)

theorem integrable_gauss_charFun_mul (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * (charFun μ ξ * conj (charFun ν ξ))) := by
  refine ((integrable_exp_neg_mul_norm_sq (V := V) hb).mul_const
    (μ.real Set.univ * ν.real Set.univ)).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj]
  gcongr
  · exact norm_charFun_le ξ
  · exact norm_charFun_le ξ

theorem integrable_gauss_charFun_mul_re (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖ ^ 2) * (charFun μ ξ * conj (charFun ν ξ)).re) := by
  have := (integrable_gauss_charFun_mul μ ν hb).re
  convert this using 1
  funext ξ
  exact (Complex.re_ofReal_mul _ _).symm

theorem gaussPair_eq_re (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b : ℝ} (hb : 0 < b) :
    gaussPair μ ν b =
      ∫ ξ : V, Real.exp (-b * ‖ξ‖ ^ 2) * (charFun μ ξ * conj (charFun ν ξ)).re := by
  have h := congrArg Complex.re (integral_gaussian_pair_bilinear μ ν b hb)
  rw [Complex.ofReal_re] at h
  rw [gaussPair, h]
  calc _ = ∫ ξ : V, ((Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) * (charFun μ ξ * conj (charFun ν ξ))).re :=
        (integral_re (integrable_gauss_charFun_mul μ ν hb)).symm
    _ = _ := by congr 1; funext ξ; exact Complex.re_ofReal_mul _ _

/-- **The Gaussian high–low inequality.** -/
theorem gaussian_high_low (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) {t : ℝ} (ht : 0 < t) :
    gaussPair μ ν b₁ - gaussPair μ ν b₂ ≤
      t / 2 * (∫ ξ : V, (Real.exp (-b₁ * ‖ξ‖ ^ 2) - Real.exp (-b₂ * ‖ξ‖ ^ 2)) * ‖charFun μ ξ‖ ^ 2) +
      1 / (2 * t) * ∫ ξ : V, (Real.exp (-b₁ * ‖ξ‖ ^ 2) - Real.exp (-b₂ * ‖ξ‖ ^ 2)) * ‖charFun ν ξ‖ ^ 2 := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb₁₂
  set W : V → ℝ := fun ξ => Real.exp (-b₁ * ‖ξ‖ ^ 2) - Real.exp (-b₂ * ‖ξ‖ ^ 2) with hW
  have hW0 : ∀ ξ, 0 ≤ W ξ := fun ξ => by
    simp only [hW, sub_nonneg]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖ξ‖])
  have hG1 := integrable_exp_neg_mul_norm_sq (V := V) hb₁
  have hG2 := integrable_exp_neg_mul_norm_sq (V := V) hb₂
  have hWi : Integrable W := hG1.sub hG2
  have hbd : ∀ (ρ : Measure V) [IsFiniteMeasure ρ],
      Integrable (fun ξ => W ξ * ‖charFun ρ ξ‖ ^ 2) := fun ρ _ =>
    (hWi.mul_const ((ρ.real Set.univ) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 ξ) (sq_nonneg _))]
      gcongr
      · exact hW0 ξ
      · exact norm_charFun_le ξ)
  have hre : ∀ {b : ℝ}, 0 < b →
      Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖ ^ 2) * (charFun μ ξ * conj (charFun ν ξ)).re) :=
    fun hb => integrable_gauss_charFun_mul_re μ ν hb
  rw [gaussPair_eq_re μ ν hb₁, gaussPair_eq_re μ ν hb₂, ← integral_sub (hre hb₁) (hre hb₂),
    ← integral_const_mul, ← integral_const_mul, ← integral_add ((hbd μ).const_mul _)
      ((hbd ν).const_mul _)]
  refine integral_mono ((hre hb₁).sub (hre hb₂))
    (((hbd μ).const_mul _).add ((hbd ν).const_mul _)) fun ξ => ?_
  simp only
  rw [← sub_mul]
  change W ξ * _ ≤ t / 2 * (W ξ * _) + 1 / (2 * t) * (W ξ * _)
  set x := ‖charFun μ ξ‖
  set y := ‖charFun ν ξ‖
  have hre_le : (charFun μ ξ * conj (charFun ν ξ)).re ≤ x * y := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj]
  have hamgm : x * y ≤ t / 2 * x ^ 2 + 1 / (2 * t) * y ^ 2 := by
    have h := sq_nonneg (t * x - y)
    have : t / 2 * x ^ 2 + 1 / (2 * t) * y ^ 2 - x * y = (t * x - y) ^ 2 / (2 * t) := by
      field_simp; ring
    nlinarith [div_nonneg h (by positivity : (0 : ℝ) ≤ 2 * t)]
  calc W ξ * (charFun μ ξ * conj (charFun ν ξ)).re ≤ W ξ * (t / 2 * x ^ 2 + 1 / (2 * t) * y ^ 2) :=
        mul_le_mul_of_nonneg_left (hre_le.trans hamgm) (hW0 ξ)
    _ = _ := by ring

end

end Kolmogorov.PointToSet
