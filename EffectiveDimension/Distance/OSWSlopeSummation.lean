/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # Summing the slope windows of a weighted Fourier integral -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped ENNReal SchwartzMap

private def dyadicSlopeShell {X : Type*} (a : X → ℝ) (n : ℕ) : Set X :=
  {x | |a x| ≤ (2 : ℝ)^n ∧ (2 : ℝ)^n ≤ 2 * max 1 |a x|}

private theorem iUnion_dyadicSlopeShell {X : Type*} (a : X → ℝ) :
    (⋃ n : ℕ, dyadicSlopeShell a n) = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : |a x| ≤ 1
  · exact mem_iUnion.mpr ⟨0, by simp [dyadicSlopeShell, hx]⟩
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (le_of_not_ge hx) (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨n+1, ⟨hn'.le, by
      rw [pow_succ, mul_comm, max_eq_right (le_of_not_ge hx)]
      exact mul_le_mul_of_nonneg_left hn (by norm_num)⟩⟩

/-- Quadratic growth of the unweighted slope windows and fourth-order decay
of the weight imply a full weighted bound. The measure may already include
a vertical-frequency restriction. -/
theorem lintegral_mul_le_of_slopeWindow
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X → ℝ) (ha : Measurable a)
    (F : X → ℝ≥0∞) (hF : Measurable F) (w : X → ℝ≥0∞) (B C : ℝ≥0∞)
    (hw : ∀ x, w x ≤ C * ENNReal.ofReal ((max 1 |a x|)⁻¹ ^ (4 : ℕ)))
    (hB : ∀ A : ℝ, 1 ≤ A →
      (∫⁻ x in {x | |a x| ≤ A}, F x ∂μ) ≤ B * ENNReal.ofReal (A^2)) :
    (∫⁻ x, w x * F x ∂μ) ≤ 32 * C * B := by
  have hs (n : ℕ) : MeasurableSet (dyadicSlopeShell a n) :=
    (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul (measurable_const.max (continuous_abs.measurable.comp ha))))
  have hwin (n : ℕ) : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hwt (n : ℕ) (x : X) (hx : x ∈ dyadicSlopeShell a n) :
      w x ≤ C * ENNReal.ofReal ((2 / (2 : ℝ)^n)^4) := by
    apply (hw x).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _)))
    have hp : 0 < (2 : ℝ)^n := by positivity
    rw [le_div_iff₀ hp, ← div_eq_inv_mul, div_le_iff₀ (show 0 < max 1 |a x| by positivity)]
    exact hx.2
  have hpiece (n : ℕ) :
      (∫⁻ x in dyadicSlopeShell a n, w x * F x ∂μ) ≤
        16 * C * B * (2⁻¹ : ℝ≥0∞)^n := by
    calc
      _ ≤ ∫⁻ x in dyadicSlopeShell a n, (C * ENNReal.ofReal ((2 / (2 : ℝ)^n)^4)) * F x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hs n)] with x hx
        exact mul_le_mul' (hwt n x hx) le_rfl
      _ ≤ (C * ENNReal.ofReal ((2 / (2 : ℝ)^n)^4)) * (B * ENNReal.ofReal (((2 : ℝ)^n)^2)) := by
        rw [lintegral_const_mul _ hF]
        apply mul_le_mul' le_rfl
        exact (lintegral_mono_set (fun _ hx => hx.1)).trans (hB _ (hwin n))
      _ = 16 * C * B * ((2⁻¹ : ℝ≥0∞)^n)^2 := by
        have h : ENNReal.ofReal ((2 / (2 : ℝ)^n)^4) * ENNReal.ofReal (((2 : ℝ)^n)^2) =
            16 * ((2⁻¹ : ℝ≥0∞)^n)^2 := by
          have hpow : ENNReal.ofReal ((((2:ℝ)⁻¹)^n)^2) =
              ((2⁻¹ : ℝ≥0∞)^n)^2 := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ))]
            norm_num
          rw [← hpow, ← ENNReal.ofReal_ofNat (n := 16),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [inv_pow]
          field_simp
          norm_num
        calc
          _ = C * B * (ENNReal.ofReal ((2 / (2 : ℝ)^n)^4) * ENNReal.ofReal (((2 : ℝ)^n)^2)) := by ac_rfl
          _ = _ := by rw [h]; ac_rfl
      _ ≤ _ := by
        apply mul_le_mul' le_rfl
        have hle : (2⁻¹ : ℝ≥0∞)^n ≤ 1 := pow_le_one₀ (by simp) (by norm_num)
        rw [pow_two]
        exact (mul_le_mul' le_rfl hle).trans_eq (mul_one _)
  calc
    _ = ∫⁻ x in ⋃ n : ℕ, dyadicSlopeShell a n, w x * F x ∂μ := by simp [iUnion_dyadicSlopeShell]
    _ ≤ ∑' n : ℕ, ∫⁻ x in dyadicSlopeShell a n, w x * F x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, 16 * C * B * (2⁻¹ : ℝ≥0∞)^n := ENNReal.tsum_le_tsum hpiece
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]; norm_num [mul_assoc, mul_left_comm, mul_comm]

/-- A Schwartz slope window satisfies the required fourth-order bound for its
squared norm using only seminorms of orders zero and two. -/
theorem ofReal_sq_norm_schwartz_le_slopeWeight (g : 𝓢(ℝ, ℂ)) (a : ℝ) :
    ENNReal.ofReal (‖g a‖^2) ≤
      ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) g)
        ((SchwartzMap.seminorm ℝ 2 0) g))^2) *
        ENNReal.ofReal ((max 1 |a|)⁻¹ ^ (4 : ℕ)) := by
  let C := max ((SchwartzMap.seminorm ℝ 0 0) g) ((SchwartzMap.seminorm ℝ 2 0) g)
  have hC : 0 ≤ C := (apply_nonneg _ _).trans (le_max_left _ _)
  have h : ‖g a‖ ≤ C * (max 1 |a|)⁻¹ ^ (2 : ℕ) := by
    by_cases ha : |a| ≤ 1
    · rw [max_eq_left ha, inv_one, one_pow, mul_one]
      exact (SchwartzMap.norm_le_seminorm ℝ g a).trans (le_max_left _ _)
    · have ha' : 0 < |a| := zero_lt_one.trans (lt_of_not_ge ha)
      rw [max_eq_right (le_of_not_ge ha), inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ha' _)]
      rw [mul_comm, ← Real.norm_eq_abs]
      exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 a).trans (le_max_right _ _)
  change _ ≤ ENNReal.ofReal (C^2) * _
  rw [← ENNReal.ofReal_mul (sq_nonneg C)]
  apply ENNReal.ofReal_le_ofReal
  convert pow_le_pow_left₀ (norm_nonneg _) h 2 using 1
  rw [mul_pow, ← pow_mul]

end EffectiveDimension
