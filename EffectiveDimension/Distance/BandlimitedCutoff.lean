/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory Set
open scoped FourierTransform SchwartzMap Convolution

namespace EffectiveDimension

private noncomputable def freqBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def freqSchwartz : 𝓢(ℝ, ℂ) := by
  refine HasCompactSupport.toSchwartzMap (f := fun x : ℝ => (freqBump x : ℂ)) ?_ ?_
  · exact freqBump.hasCompactSupport.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  · exact Complex.ofRealCLM.contDiff.comp freqBump.contDiff

private theorem freqSchwartz_apply (x : ℝ) : freqSchwartz x = (freqBump x : ℂ) := rfl

private noncomputable def spatialSchwartz : 𝓢(ℝ, ℂ) := 𝓕⁻ freqSchwartz

private theorem spatialSchwartz_zero : spatialSchwartz 0 =
    ((∫ x : ℝ, freqBump x) : ℂ) := by
  rw [spatialSchwartz, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp [freqSchwartz_apply, integral_complex_ofReal]

private theorem spatialSchwartz_zero_pos : 0 < (spatialSchwartz 0).re := by
  rw [spatialSchwartz_zero, integral_complex_ofReal, Complex.ofReal_re]
  exact freqBump.integral_pos

private theorem exists_scale_spatialSchwartz (L : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : ℝ, |x| ≤ L →
      (spatialSchwartz 0).re / 2 ≤ (spatialSchwartz (s*x)).re := by
  have hc : Continuous (fun x : ℝ => (spatialSchwartz x).re) :=
    Complex.continuous_re.comp spatialSchwartz.continuous
  obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt
    ((spatialSchwartz 0).re / 2) (half_pos spatialSchwartz_zero_pos)
  let s := d / (2 * (max L 0 + 1))
  have hs : 0 < s := div_pos hd (by positivity)
  refine ⟨s, hs, fun x hx => ?_⟩
  have hsx : dist (s*x) 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hs]
    dsimp [s]
    have hp : 0 < 2 * (max L 0 + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    have : |x| ≤ max L 0 := hx.trans (le_max_left _ _)
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr this)]
  have hh := hball hsx
  rw [Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).1]


private theorem conj_spatialSchwartz (x : ℝ) :
    star (spatialSchwartz x) = (𝓕 freqSchwartz : 𝓢(ℝ, ℂ)) x := by
  rw [spatialSchwartz, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    Real.fourierInv_eq', Real.fourier_real_eq_integral_exp_smul]
  have h : star (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) •
      freqSchwartz v) =
      ∫ v : ℝ, star (Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) •
        freqSchwartz v) :=
    (integral_conj (𝕜 := ℂ)).symm
  rw [h]
  apply integral_congr_ae
  filter_upwards with v
  rw [freqSchwartz_apply, smul_eq_mul, smul_eq_mul, star_mul'
    ]
  change (starRingEnd ℂ) (Complex.exp _) * (starRingEnd ℂ) (↑(freqBump v)) = _
  rw [Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Real.inner_apply]
  congr 2
  push_cast
  ring

private noncomputable def reflectedFreq : 𝓢(ℝ, ℂ) :=
  𝓕 (𝓕 freqSchwartz : 𝓢(ℝ, ℂ))

private theorem reflectedFreq_apply (v : ℝ) :
    reflectedFreq v = freqSchwartz (-v) := by
  rw [reflectedFreq, SchwartzMap.fourier_coe]
  calc
    𝓕 (⇑(𝓕 freqSchwartz : 𝓢(ℝ, ℂ))) v = 𝓕⁻ (⇑(𝓕 freqSchwartz : 𝓢(ℝ, ℂ))) (-v) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = freqSchwartz (-v) := by
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

private noncomputable def freqPower : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) freqSchwartz reflectedFreq

private theorem freqPower_eq_zero {v : ℝ} (hv : 4 ≤ |v|) : freqPower v = 0 := by
  unfold freqPower
  rw [SchwartzMap.convolution_apply]
  change (∫ y : ℝ, freqSchwartz y * reflectedFreq (v-y)) = 0
  rw [← integral_zero]
  apply integral_congr_ae
  filter_upwards with y
  have hz (x : ℝ) (hx : 2 ≤ |x|) : freqSchwartz x = 0 := by
    rw [freqSchwartz_apply, freqBump.zero_of_le_dist]
    · simp
    · simpa [freqBump, Real.dist_eq] using hx
  by_cases hy : 2 ≤ |y|
  · simp [hz y hy]
  · have ht : 2 ≤ |v-y| := by
      have hs := abs_add_le y (v-y)
      rw [show y + (v-y) = v by ring] at hs
      linarith [lt_of_not_ge hy]
    rw [reflectedFreq_apply, hz (-(v-y)) (by rwa [abs_neg]), mul_zero]

private theorem inv_freqPower (x : ℝ) :
    (𝓕⁻ freqPower : 𝓢(ℝ, ℂ)) x = (‖spatialSchwartz x‖ ^ 2 : ℝ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe]
  unfold freqPower
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  have h₁ : (𝓕 freqSchwartz : 𝓢(ℝ, ℂ)) (-x) = spatialSchwartz x := by
    rw [spatialSchwartz, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg]
  have h₂ : (𝓕 reflectedFreq : 𝓢(ℝ, ℂ)) (-x) = (𝓕 freqSchwartz : 𝓢(ℝ, ℂ)) x :=
    by
      rw [show (𝓕 reflectedFreq : 𝓢(ℝ, ℂ)) = 
          (𝓕 (𝓕 (𝓕 freqSchwartz : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) by rfl]
      rw [SchwartzMap.fourier_coe]
      rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
  rw [h₁, h₂]
  change spatialSchwartz x * (𝓕 freqSchwartz : 𝓢(ℝ, ℂ)) x = _
  rw [← conj_spatialSchwartz, Complex.star_def, Complex.sq_norm]
  exact Complex.mul_conj _

/-- A smooth compactly supported frequency density whose inverse transform, after a positive
rescaling of its input, is real, nonnegative, and at least one on the prescribed interval. -/
theorem exists_bandlimited_positive_cutoff (L : ℝ) :
    ∃ H : 𝓢(ℝ, ℂ), ∃ s : ℝ, 0 < s ∧
      (∀ ξ : ℝ, 4 ≤ |ξ| → H ξ = 0) ∧
      (∀ x : ℝ, ((𝓕⁻ H : 𝓢(ℝ, ℂ)) (s*x)).im = 0) ∧
      (∀ x : ℝ, 0 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) (s*x)).re) ∧
      (∀ x : ℝ, |x| ≤ L → 1 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) (s*x)).re) := by
  obtain ⟨s, hs, hb⟩ := exists_scale_spatialSchwartz L
  let c : ℝ := (spatialSchwartz 0).re / 2
  have hc : 0 < c := half_pos spatialSchwartz_zero_pos
  refine ⟨((c ^ 2)⁻¹ : ℂ) • freqPower, s, hs, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    simp [freqPower_eq_zero hξ]
  · intro x
    simp only [FourierTransform.fourierInv_smul, smul_apply, inv_freqPower, smul_eq_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro x
    simp only [FourierTransform.fourierInv_smul, smul_apply, inv_freqPower,
      smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    positivity
  · intro x hx
    simp only [FourierTransform.fourierInv_smul, smul_apply, inv_freqPower,
      smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hn : c ≤ ‖spatialSchwartz (s*x)‖ :=
      (hb x hx).trans (Complex.re_le_norm _)
    rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc), one_mul]
    gcongr


/-- An inverse Schwartz transform on the real line written as a scalar character integral. -/
theorem inverse_schwartz_real_eq_integral_exp (H : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕⁻ H : 𝓢(ℝ, ℂ)) x =
      ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * H ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [Real.inner_apply, smul_eq_mul, mul_assoc (2 * Real.pi)]

/-- There is a compactly supported Schwartz density whose inverse transform is a nonnegative
real majorant of one on an arbitrary bounded interval, with no rescaling in its evaluation. -/
theorem exists_bandlimited_interval_majorant (L : ℝ) :
    ∃ H : 𝓢(ℝ, ℂ), ∃ R > (0 : ℝ),
      (∀ ξ : ℝ, R ≤ |ξ| → H ξ = 0) ∧
      (∀ x : ℝ, ((𝓕⁻ H : 𝓢(ℝ, ℂ)) x).im = 0) ∧
      (∀ x : ℝ, 0 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) x).re) ∧
      (∀ x : ℝ, |x| ≤ L → 1 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) x).re) := by
  obtain ⟨H, s, hs, hH, hIm, hNonneg, hOne⟩ := exists_bandlimited_positive_cutoff L
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 s⁻¹ (inv_ne_zero hs.ne'))
  have he (x : ℝ) : e x = s⁻¹ * x := by
    change x * s⁻¹ = s⁻¹ * x
    exact mul_comm _ _
  let J : 𝓢(ℝ, ℂ) := s⁻¹ • (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e) H
  have hJ (x : ℝ) : J x = s⁻¹ • H (s⁻¹ * x) := by
    simp [J, he]
  have hEval (x : ℝ) : (𝓕⁻ J : 𝓢(ℝ, ℂ)) x = (𝓕⁻ H : 𝓢(ℝ, ℂ)) (s*x) := by
    simp only [inverse_schwartz_real_eq_integral_exp, hJ]
    let g := fun ξ : ℝ => Complex.exp (↑(2 * Real.pi * ξ * (s*x)) * Complex.I) * H ξ
    have hg (ξ : ℝ) :
        Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * (s⁻¹ • H (s⁻¹ * ξ)) =
          s⁻¹ • g (s⁻¹ * ξ) := by
      rw [mul_smul_comm]
      have harg : 2 * Real.pi * (s⁻¹ * ξ) * (s*x) = 2 * Real.pi * ξ * x := by
        field_simp
      simp only [g, harg]
    simp only [hg, integral_smul]
    change s⁻¹ • (∫ ξ : ℝ, g (s⁻¹ * ξ)) = ∫ ξ : ℝ, g ξ
    rw [Measure.integral_comp_inv_mul_left, abs_of_pos hs, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨J, 4*s, by positivity, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · intro ξ hξ
    rw [hJ, hH, smul_zero]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div, le_div_iff₀ hs]
    exact hξ
  · rw [hEval]
    exact hIm x
  · rw [hEval]
    exact hNonneg x
  · rw [hEval]
    exact hOne x hx

end EffectiveDimension
