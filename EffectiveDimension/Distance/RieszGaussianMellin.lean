/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Nonnegative Gaussian Mellin formulas for the Riesz-energy identity,
including the infinite value at the singular diagonal. -/
namespace Kolmogorov.PointToSet

open Filter Set MeasureTheory Real
open scoped ENNReal

/-- The nonnegative Gaussian Mellin transform on the positive scale axis. -/
theorem lintegral_gaussian_mellin (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(b * t)))) =
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal b) ^ (-a) := by
  have hz (c : ℝ) (hc : 0 < c) :
      (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(c * t)))) =
        ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal c) ^ (-a) := by
    have hB := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc
    have hi : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(c * t))) (Ioi 0) := by
      by_contra hn
      have hpos : 0 < (1 / c) ^ a * Real.Gamma a :=
        mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hc) _) (Real.Gamma_pos_of_pos ha)
      rw [integral_undef hn] at hB
      exact hpos.ne' hB.symm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi (by
      intro t ht
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)), hB,
      mul_comm, ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le, ENNReal.ofReal_rpow_of_pos hc]
    rw [one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]
  rcases hb.eq_or_lt with rfl | hb
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos ha),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos ha)).ne']
    let M := ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-((0 : ℝ) * t)))
    change M = ⊤
    by_contra hM
    have hlim := tendsto_rpow_atTop ha
    have hlarge :
        ∀ᶠ x : ℝ in atTop, (M.toReal + 1) / Real.Gamma a ≤ x ^ a :=
      hlim.eventually_ge_atTop _
    obtain ⟨x, hx, hx1⟩ := (hlarge.and (eventually_ge_atTop (1 : ℝ))).exists
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    have hle :
        (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(x⁻¹ * t)))) ≤ M := by
      apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        simp only [zero_mul, neg_zero, neg_nonpos]
        exact mul_nonneg (inv_nonneg.mpr hxpos.le) (le_of_lt ht))) (Real.rpow_nonneg (le_of_lt ht) _)
    rw [hz x⁻¹ (inv_pos.mpr hxpos), ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hxpos),
      Real.inv_rpow hxpos.le, Real.rpow_neg hxpos.le, inv_inv,
      ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le] at hle
    have hreal := ENNReal.toReal_mono hM hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hxg := (div_le_iff₀ (Real.Gamma_pos_of_pos ha)).mp hx
    linarith [mul_comm (Real.Gamma a) (x ^ a)]
  · exact hz b hb

/-- Inverting the scale variable in the Gaussian Mellin integral. -/
theorem lintegral_gaussian_mellin_inv (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-(b / t)))) =
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal b) ^ (-a) := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(b * t)))
  have hI : (fun t : ℝ => t ^ (-1 : ℝ)) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Real.rpow_pos_of_pos hy _
    · intro hx
      refine ⟨x ^ (-1 : ℝ), Real.rpow_pos_of_pos hx _, ?_⟩
      dsimp only
      rw [← Real.rpow_mul hx.le]
      norm_num
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t : ℝ => t ^ (-1 : ℝ))
    (f' := fun t : ℝ => (-1 : ℝ) * t ^ ((-1 : ℝ) - 1)) (s := Ioi 0) measurableSet_Ioi
      (fun x hx => (hasDerivAt_rpow_const
        (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn (by norm_num : (-1 : ℝ) ≠ 0)).mono (by exact Ioi_subset_Ici_self)) g
  rw [hI] at hj
  rw [← lintegral_gaussian_mellin a b ha hb]
  change _ = ∫⁻ t : ℝ in Ioi 0, g t
  rw [hj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have htp : 0 < t := ht
  have htn : 0 ≤ t ^ ((-1 : ℝ) - 1) := Real.rpow_nonneg htp.le _
  dsimp only [g]
  rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg htn,
    ← ENNReal.ofReal_mul htn, ← Real.rpow_mul htp.le,
    ← mul_assoc, ← Real.rpow_add htp, Real.rpow_neg_one, div_eq_mul_inv]
  congr 3
  ring

end Kolmogorov.PointToSet


