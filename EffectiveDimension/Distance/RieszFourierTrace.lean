/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RieszFourierEnergy
import EffectiveDimension.Distance.RadialFourierSlice
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! One-dimensional Fourier-inversion trace estimate for continuous functions
with integrable Fourier transform and finite Borel test measures. -/
namespace Kolmogorov.PointToSet

open Complex MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace

noncomputable section

/-- Fourier inversion followed by Fubini against a finite test measure. -/
theorem integral_eq_fourier_charFun (f : ℝ → ℂ) (hf : Continuous f)
    (hfi : Integrable f) (hft : Integrable (𝓕 f)) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (∫ x, f x ∂ν) =
      ∫ ξ : ℝ, (𝓕 f) ξ * charFun ν (2 * Real.pi * ξ) := by
  let F : ℝ × ℝ → ℂ := fun z =>
    Complex.exp ((↑(2 * Real.pi * (z.2 * z.1)) : ℂ) * Complex.I) * (𝓕 f) z.2
  have hdom : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * ‖(𝓕 f) z.2‖) (ν.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hft.norm
  have hm : AEStronglyMeasurable F (ν.prod volume) := by
    have hcv : Continuous (fun z : ℝ × ℝ =>
      Complex.exp ((↑(2 * Real.pi * (z.2 * z.1)) : ℂ) * Complex.I)) := by fun_prop
    exact hcv.aestronglyMeasurable.mul hft.aestronglyMeasurable.comp_snd
  have hF := hdom.mono' hm (ae_of_all _ fun z => by
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp)
  have hi (x : ℝ) :
      (∫ ξ, F (x,ξ)) = f x := by
    rw [← hfi.fourierInv_fourier_eq hft hf.continuousAt, Real.fourierInv_eq']
    simp [F, smul_eq_mul, mul_comm]
  have hs := integral_integral_swap (f := fun (x ξ : ℝ) => F (x,ξ)) hF
  simp_rw [hi] at hs
  rw [hs]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  dsimp only [F]
  rw [integral_mul_const, mul_comm, charFun_apply_real]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  push_cast
  congr 1
  ring

/-- Weighted Cauchy–Schwarz in the trace estimate, in the precise
characteristic-function convention of the Riesz pairing. -/
theorem enorm_integral_le_spectral_trace (f : ℝ → ℂ) (hf : Continuous f)
    (hfi : Integrable f) (hft : Integrable (𝓕 f)) (ν : Measure ℝ) [IsFiniteMeasure ν] (s : ℝ) :
    ‖∫ x, f x ∂ν‖ₑ ≤
      (∫⁻ ξ : ℝ, ‖(𝓕 f) ξ‖ₑ ^ (2 : ℕ) *
        (ENNReal.ofReal |ξ|) ^ (1-s)) ^ (1/2 : ℝ) *
      (∫⁻ ξ : ℝ, ‖charFun ν (2 * Real.pi * ξ)‖ₑ ^ (2 : ℕ) *
        (ENNReal.ofReal |ξ|) ^ (s-1)) ^ (1/2 : ℝ) := by
  let p : ℝ → ℝ≥0∞ := fun ξ => ‖(𝓕 f) ξ‖ₑ * (ENNReal.ofReal |ξ|) ^ ((1-s)/2)
  let q : ℝ → ℝ≥0∞ := fun ξ => ‖charFun ν (2 * Real.pi * ξ)‖ₑ *
    (ENNReal.ofReal |ξ|) ^ ((s-1)/2)
  have hp : AEMeasurable p volume := by
    dsimp only [p]
    exact hft.aestronglyMeasurable.aemeasurable.enorm.mul
      (ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp
        continuous_abs.measurable)).aemeasurable
  have hqm : Measurable (fun ξ : ℝ => charFun ν (2 * Real.pi * ξ)) :=
    measurable_charFun.comp (by fun_prop)
  have hq : AEMeasurable q volume := by
    dsimp only [q]
    exact (hqm.enorm.mul (ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable))).aemeasurable
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2 hp hq
  have hz : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 0 := by
    rw [ae_iff]
    simp
  rw [integral_eq_fourier_charFun f hf hfi hft ν]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hcancel :
      (∫⁻ ξ : ℝ, ‖(𝓕 f) ξ * charFun ν (2 * Real.pi * ξ)‖ₑ) = ∫⁻ ξ, (p*q) ξ := by
    apply lintegral_congr_ae
    filter_upwards [hz] with ξ hx
    have hξ := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)).ne'
    simp only [p, q, Pi.mul_apply, enorm_mul]
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hξ ENNReal.ofReal_ne_top,
      show (1-s)/2 + (s-1)/2 = 0 by ring, ENNReal.rpow_zero, mul_one]
  rw [hcancel]
  have hpow (m x : ℝ≥0∞) (c : ℝ) : (m * x ^ c) ^ (2 : ℝ) = m ^ (2 : ℕ) * x ^ (c*2) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  simp_rw [p, q, hpow, show ((1-s)/2)*2 = 1-s by ring,
    show ((s-1)/2)*2 = s-1 by ring] at hh
  exact hh

/-- The finite-measure trace bound implied by Riesz energy. This has the
homogeneous Sobolev weight and is in Mathlib's ordinary Fourier convention. -/
theorem exists_riesz_fourier_trace_bound (s : ℝ) (hs : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : ℝ → ℂ), Continuous f → Integrable f →
      Integrable (𝓕 f) → ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      ‖∫ x, f x ∂ν‖ₑ ≤
        (∫⁻ ξ : ℝ, ‖(𝓕 f) ξ‖ₑ ^ (2 : ℕ) * (ENNReal.ofReal |ξ|) ^ (1-s)) ^ (1/2 : ℝ) *
        (C * scalarInversePowerPairIntegral s ν) ^ (1/2 : ℝ) := by
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let A := ENNReal.ofReal (Real.pi ^ (1/2 : ℝ) * Real.Gamma (s/2) * 4^(s/2))
  let B := ENNReal.ofReal (Real.Gamma ((1-s)/2))
  let M := (ENNReal.ofReal k) ^ (-s)
  have hB₀ : B ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hs₁)))).ne'
  have hBtop : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : M < ⊤ := by
    dsimp only [M]
    rw [ENNReal.ofReal_rpow_of_pos hk]
    exact ENNReal.ofReal_lt_top
  refine ⟨B⁻¹ * (A*M), ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hB₀))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM), ?_⟩
  intro f hf hfi hft ν _
  let d : ℝ → ℝ := fun x => k*x
  have hd : Measurable d := measurable_const.mul measurable_id
  have : IsFiniteMeasure (ν.map d) := Measure.isFiniteMeasure_map ν d
  have hscale :
      (∫⁻ z : ℝ × ℝ, (ENNReal.ofReal ‖z.1-z.2‖) ^ (-s) ∂((ν.map d).prod (ν.map d))) =
        M * scalarInversePowerPairIntegral s ν := by
    have hm : Measurable (fun z : ℝ × ℝ => (ENNReal.ofReal ‖z.1-z.2‖) ^ (-s)) := by
      apply ENNReal.continuous_rpow_const.measurable.comp
      exact ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).norm.measurable
    rw [Measure.map_prod_map ν ν hd hd, lintegral_map hm (hd.prodMap hd)]
    unfold scalarInversePowerPairIntegral
    rw [← lintegral_const_mul' _ _ hM.ne]
    apply lintegral_congr
    intro z
    change (ENNReal.ofReal ‖k*z.1-k*z.2‖) ^ (-s) = M * (ENNReal.ofReal |z.1-z.2|) ^ (-s)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hk, ENNReal.ofReal_mul hk.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  have hidentity := rieszPairEnergy_charFun_identity (ν.map d) s hs (by simpa using hs₁)
  simp only [Module.finrank_self, Nat.cast_one] at hidentity
  rw [hscale] at hidentity
  have hspec :
      B * (∫⁻ ξ : ℝ, ‖charFun ν (k*ξ)‖ₑ ^ (2 : ℕ) * (ENNReal.ofReal |ξ|) ^ (s-1)) =
        A * (M * scalarInversePowerPairIntegral s ν) := by
    symm
    convert hidentity using 2
    apply lintegral_congr
    intro ξ
    rw [Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    change _ = ‖charFun (ν.map (k * ·)) ξ‖ₑ ^ _ * _
    rw [charFun_map_mul]
  have hspect := congrArg (fun v : ℝ≥0∞ => B⁻¹ * v) hspec
  rw [← mul_assoc, ENNReal.inv_mul_cancel hB₀ hBtop, one_mul, ← mul_assoc A M] at hspect
  exact (enorm_integral_le_spectral_trace f hf hfi hft ν s).trans_eq (by rw [hspect, ← mul_assoc (B⁻¹)])


end
end Kolmogorov.PointToSet


