/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PositiveLpDual
namespace Kolmogorov.PointToSet
open Set MeasureTheory
open scoped ENNReal
theorem lintegral_projected_lp_of_angular_controls
    {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (T J E : X → ℝ≥0∞) (hT : Measurable T) (hJ : Measurable J) (hE : Measurable E)
    (C A : ℝ≥0∞) (hC : C ≠ ⊤)
    (hTrace : ∀ᵐ x ∂σ, T x ≤ C * J x ^ (1/2 : ℝ) * E x ^ (1/(2*p)))
    (hEnergy : ∀ g : X → ℝ≥0∞, Measurable g → (∫⁻ x, g x ^ q ∂σ) ≤ 1 →
       (∫⁻ x, g x ^ p * E x ∂σ) ≤ A) :
    (∫⁻ x, T x ^ p ∂σ) ≤
      (C * (∫⁻ x, J x ∂σ) ^ (1/2 : ℝ) * A ^ (1/(2*p))) ^ p := by
  apply lintegral_rpow_le_of_normalized_dual σ hpq T hT
  intro g hg hgn
  let a : X → ℝ≥0∞ := fun x => J x ^ (1/2 : ℝ)
  let b : X → ℝ≥0∞ := fun x => E x ^ (1/(2*p)) * g x
  let d : X → ℝ≥0∞ := fun x => (g x ^ p * E x) ^ (1/p)
  have ha : Measurable a := ENNReal.continuous_rpow_const.measurable.comp hJ
  have hb : Measurable b := (ENNReal.continuous_rpow_const.measurable.comp hE).mul hg
  have hd : Measurable d :=
    ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hg).mul hE)
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq σ h2 ha.aemeasurable hb.aemeasurable
  have hhh := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hpq hd.aemeasurable hg.aemeasurable
  have hAp : (∫⁻ x, (d*g) x ∂σ) ≤ A ^ (1/p) := by
    have hpback : (1 / p) * p = 1 := one_div_mul_cancel hpq.ne_zero
    simp only [d, ← ENNReal.rpow_mul, hpback, ENNReal.rpow_one] at hhh
    refine hhh.trans ?_
    apply (mul_le_mul' (ENNReal.rpow_le_rpow (hEnergy g hg hgn) (one_div_nonneg.mpr hpq.nonneg))
      (ENNReal.rpow_le_one hgn (one_div_nonneg.mpr hpq.symm.nonneg))).trans_eq
    rw [mul_one]
  have hbEnergy : (∫⁻ x, b x ^ (2 : ℝ) ∂σ) ≤ A ^ (1/p) := by
    convert hAp using 1
    apply lintegral_congr
    intro x
    dsimp only [b,d,Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpq.nonneg), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpq.ne_zero, ENNReal.rpow_one]
    have hpow : 1/(2*p)*2 = 1/p := by field_simp [hpq.ne_zero]
    rw [hpow, ENNReal.rpow_two, pow_two]
    ac_rfl
  have hCauchy : (∫⁻ x, (a*b) x ∂σ) ≤
      (∫⁻ x, J x ∂σ) ^ (1/2 : ℝ) * A ^ (1/(2*p)) := by
    have hpback : (1/2 : ℝ) * 2 = 1 := by norm_num
    simp only [a, ← ENNReal.rpow_mul, hpback, ENNReal.rpow_one] at hh
    refine hh.trans ?_
    refine (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow hbEnergy (by norm_num : (0 : ℝ) ≤ 1/2))).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    rw [show 1 / p * (1/2 : ℝ) = 1/(2*p) by field_simp [hpq.ne_zero]]
  calc
    (∫⁻ x, T x * g x ∂σ) ≤ ∫⁻ x, C * (a*b) x ∂σ := by
      apply lintegral_mono_ae
      filter_upwards [hTrace] with x hx
      exact (mul_le_mul' hx le_rfl).trans_eq (by dsimp [a,b]; ac_rfl)
    _ = C * ∫⁻ x, (a*b) x ∂σ := lintegral_const_mul' _ _ hC
    _ ≤ C * ((∫⁻ x, J x ∂σ) ^ (1/2 : ℝ) * A ^ (1/(2*p))) :=
      mul_le_mul' le_rfl hCauchy
    _ = _ := by rw [mul_assoc]
end Kolmogorov.PointToSet
