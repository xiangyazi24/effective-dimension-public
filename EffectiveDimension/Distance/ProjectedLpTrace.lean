/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RieszFourierTrace
import EffectiveDimension.Distance.RieszWeightedEnergy
import EffectiveDimension.Distance.PositiveLpDual

namespace Kolmogorov.PointToSet
open MeasureTheory Complex Set
open scoped ENNReal FourierTransform BoundedContinuousFunction
theorem exists_projected_lp_trace_bound (p q s : ℝ)
    (hpq : p.HolderConjugate q) (hs : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (h : ℝ →ᵇ ℝ), (∀ x, 0 ≤ h x) →
      Integrable (fun x => (h x : ℂ)) →
      Integrable (𝓕 (fun x => (h x : ℂ))) →
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∫⁻ x, ENNReal.ofReal (h x) ^ p ∂ν) ^ (1/p) ≤
        C * (∫⁻ ξ : ℝ, ‖(𝓕 (fun x => (h x : ℂ))) ξ‖ₑ ^ (2 : ℕ) *
          (ENNReal.ofReal |ξ|) ^ (1-s)) ^ (1/2 : ℝ) *
        scalarInversePowerPairIntegral (s*p) ν ^ (1/(2*p)) := by
  obtain ⟨C, hC, ht⟩ := exists_riesz_fourier_trace_bound s hs hs₁
  refine ⟨C ^ (1/2 : ℝ), ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne, ?_⟩
  intro h hh hi hfi ν _
  let hc : ℝ → ℂ := fun x => (h x : ℂ)
  let J := ∫⁻ ξ : ℝ, ‖(𝓕 hc) ξ‖ₑ ^ (2 : ℕ) * (ENNReal.ofReal |ξ|) ^ (1-s)
  let K := C ^ (1/2 : ℝ) * J ^ (1/2 : ℝ) *
    scalarInversePowerPairIntegral (s*p) ν ^ (1/(2*p))
  have hm : Measurable (fun x => ENNReal.ofReal (h x)) :=
    ENNReal.measurable_ofReal.comp h.continuous.measurable
  change (∫⁻ x, ENNReal.ofReal (h x) ^ p ∂ν) ^ (1/p) ≤ K
  have hdual : (∫⁻ x, ENNReal.ofReal (h x) ^ p ∂ν) ≤ K ^ p := by
    apply lintegral_rpow_le_of_normalized_dual ν hpq _ hm K
    intro f hf hfq
    have : IsFiniteMeasure (ν.withDensity f) := by
      apply isFiniteMeasure_withDensity
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm hf.aemeasurable
        (measurable_const.aemeasurable : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) ν)
      simp only [Pi.mul_def, mul_one, ENNReal.one_rpow, lintegral_one] at hhold
      have hle := hhold.trans (mul_le_mul' (ENNReal.rpow_le_one hfq (one_div_nonneg.mpr hpq.symm.nonneg)) le_rfl)
      rw [one_mul] at hle
      exact (hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg)
        (measure_lt_top ν univ).ne)).ne
    have h_int : Integrable h (ν.withDensity f) :=
      Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖
        (Filter.Eventually.of_forall h.norm_coe_le_norm)
    have he :
        (∫⁻ x, ENNReal.ofReal (h x) * f x ∂ν) = ‖∫ x, hc x ∂ν.withDensity f‖ₑ := by
      have hcint : (∫ x, hc x ∂ν.withDensity f) = (↑(∫ x, h x ∂ν.withDensity f) : ℂ) :=
        integral_complex_ofReal
      rw [hcint, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg hh),
        ofReal_integral_eq_lintegral_ofReal h_int (Filter.Eventually.of_forall hh),
        lintegral_withDensity_eq_lintegral_mul _ hf hm]
      exact lintegral_congr fun x => mul_comm _ _
    rw [he]
    have htr := ht hc (Complex.continuous_ofReal.comp h.continuous) hi hfi (ν.withDensity f)
    change _ ≤ J ^ (1/2 : ℝ) * (C * scalarInversePowerPairIntegral s (ν.withDensity f)) ^ (1/2 : ℝ) at htr
    refine htr.trans ?_
    have hW := scalarInversePowerPairIntegral_withDensity_le ν hpq f hf hfq (s := s)
    have hh' := ENNReal.rpow_le_rpow (mul_le_mul' (le_refl C) hW) (by norm_num : (0 : ℝ) ≤ 1/2)
    refine (mul_le_mul' (le_refl (J ^ (1/2 : ℝ))) hh').trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    have hexp : 1 / p * (1/2) = 1/(2*p) := by field_simp [hpq.ne_zero]
    rw [hexp]
    dsimp only [K]
    ac_rfl
  have ht' := ENNReal.rpow_le_rpow hdual (one_div_nonneg.mpr hpq.nonneg)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hpq.ne_zero, ENNReal.rpow_one] at ht'
end Kolmogorov.PointToSet
