/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWPointSpectrum

/-!
# The Gaussian kernel against a line measure

Ren–Wang, arXiv:2308.08819v3, proof of Proposition 2.6 (text l. 290–330): the two kernel bounds that turn the
Gaussian pairings at the scales `δ` and `ρ` into incidence counts. For a cell corner `c = δp` and the line measure of
`y = a x + b` with `|a| ≤ 1`, put `V = c₂ - a c₁ - b` (the vertical offset).

* `lintegral_kernel_rwLineMeas_ge`: if `0 ≤ c₁ ≤ 1` and `|V| ≤ Kδ`, then
  `∫ e^{-|c-y|²/δ²} dν(y) ≥ δ e^{-(5 + (K+1)²)}`;
* `lintegral_kernel_rwLineMeas_le`: for every `σ > 0`, `∫ e^{-|c-y|²/σ} dν(y) ≤ √(2πσ) e^{-V²/(4σ)}`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

theorem lintegral_rwLineMeas (a b : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(rwLineMeas a b) =
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2)) * g (rwLinePt a b x) := by
  rw [rwLineMeas, lintegral_map hg (continuous_rwLinePt a b).measurable, rwGaussWeight]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hg.comp (continuous_rwLinePt a b).measurable)

theorem norm_rwCell_sub_linePt_sq (δ : ℝ) (p : ℤ × ℤ) (a b x : ℝ) :
    ‖rwCell δ p - rwLinePt a b x‖ ^ 2 =
      (x - p.1 * δ) ^ 2 + ((p.2 * δ - a * (p.1 * δ) - b) - a * (x - p.1 * δ)) ^ 2 := by
  rw [norm_sq_euclidean_two]
  simp only [rwCell, rwLinePt, PiLp.sub_apply, rwPlane_zero, rwPlane_one]
  simp; ring

/-- **The incidence lower bound.** -/
theorem lintegral_kernel_rwLineMeas_ge {δ K a b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : |a| ≤ 1) {p : ℤ × ℤ} (hp0 : 0 ≤ (p.1 : ℝ) * δ) (hp1 : (p.1 : ℝ) * δ ≤ 1)
    (hV : |(p.2 : ℝ) * δ - a * (p.1 * δ) - b| ≤ K * δ) :
    ENNReal.ofReal (δ * Real.exp (-(5 + (K + 1) ^ 2))) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-‖rwCell δ p - y‖ ^ 2 / δ ^ 2)) ∂(rwLineMeas a b) := by
  rw [lintegral_rwLineMeas a b (by fun_prop)]
  set c := (p.1 : ℝ) * δ
  set V := (p.2 : ℝ) * δ - a * c - b
  have hpt : ∀ x ∈ Set.Icc c (c + δ), ENNReal.ofReal (Real.exp (-(5 + (K + 1) ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-x ^ 2)) *
        ENNReal.ofReal (Real.exp (-‖rwCell δ p - rwLinePt a b x‖ ^ 2 / δ ^ 2)) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [norm_rwCell_sub_linePt_sq]
    set u := x - c
    have hu0 : 0 ≤ u := by simp only [u]; linarith [hx.1]
    have hu1 : u ≤ δ := by simp only [u]; linarith [hx.2]
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hau : |a * u| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hu0]; nlinarith [abs_nonneg a]
    have hw : |V - a * u| ≤ (K + 1) * δ := by
      calc |V - a * u| ≤ |V| + |a * u| := abs_sub _ _
        _ ≤ (K + 1) * δ := by linarith
    have hw2 : (V - a * u) ^ 2 ≤ ((K + 1) * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hq : (u ^ 2 + (V - a * u) ^ 2) / δ ^ 2 ≤ 1 + (K + 1) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have : -(u ^ 2 + (V - a * u) ^ 2) / δ ^ 2 = -((u ^ 2 + (V - a * u) ^ 2) / δ ^ 2) := by ring
    rw [this]; linarith
  calc ENNReal.ofReal (δ * Real.exp (-(5 + (K + 1) ^ 2)))
      = ∫⁻ _ in Set.Icc c (c + δ), ENNReal.ofReal (Real.exp (-(5 + (K + 1) ^ 2))) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        congr 2; ring
    _ ≤ ∫⁻ x in Set.Icc c (c + δ), ENNReal.ofReal (Real.exp (-x ^ 2)) *
          ENNReal.ofReal (Real.exp (-‖rwCell δ p - rwLinePt a b x‖ ^ 2 / δ ^ 2)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem integral_exp_neg_sq_sub (σ c : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, Real.exp (-(1 / (2 * σ)) * (x - c) ^ 2) = Real.sqrt (2 * Real.pi * σ) := by
  rw [integral_sub_right_eq_self (fun x => Real.exp (-(1 / (2 * σ)) * x ^ 2)) c, integral_gaussian]
  congr 1; field_simp

/-- **The far-tube upper bound.** -/
theorem lintegral_kernel_rwLineMeas_le {σ a b : ℝ} (hσ : 0 < σ) (ha : |a| ≤ 1) (δ : ℝ) (p : ℤ × ℤ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-‖rwCell δ p - y‖ ^ 2 / σ)) ∂(rwLineMeas a b) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * σ) *
        Real.exp (-((p.2 : ℝ) * δ - a * (p.1 * δ) - b) ^ 2 / (4 * σ))) := by
  rw [lintegral_rwLineMeas a b (by fun_prop)]
  set c := (p.1 : ℝ) * δ
  set V := (p.2 : ℝ) * δ - a * c - b
  have hpt : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2)) *
      ENNReal.ofReal (Real.exp (-‖rwCell δ p - rwLinePt a b x‖ ^ 2 / σ)) ≤
      ENNReal.ofReal (Real.exp (-V ^ 2 / (4 * σ)) * Real.exp (-(1 / (2 * σ)) * (x - c) ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [norm_rwCell_sub_linePt_sq]
    set u := x - c
    have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    have key : u ^ 2 / 2 + V ^ 2 / 4 ≤ u ^ 2 + (V - a * u) ^ 2 := by
      nlinarith [sq_nonneg (V - a * u - a * u), sq_nonneg (V - 2 * (V - a * u)), sq_nonneg u,
        mul_le_mul_of_nonneg_right ha2 (sq_nonneg u), sq_nonneg (V - a * u)]
    have e1 : -V ^ 2 / (4 * σ) + -(1 / (2 * σ)) * u ^ 2 = -((u ^ 2 / 2 + V ^ 2 / 4) / σ) := by
      field_simp; ring
    have e2 : -x ^ 2 + -(u ^ 2 + (V - a * u) ^ 2) / σ ≤ -((u ^ 2 + (V - a * u) ^ 2) / σ) := by
      have : -(u ^ 2 + (V - a * u) ^ 2) / σ = -((u ^ 2 + (V - a * u) ^ 2) / σ) := by ring
      rw [this]; linarith [sq_nonneg x]
    rw [e1]
    refine e2.trans (neg_le_neg (div_le_div_of_nonneg_right key hσ.le))
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => by positivity)]
  · rw [integral_const_mul, integral_exp_neg_sq_sub σ c hσ, mul_comm]
  · exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right c |>.const_mul _

end

end Kolmogorov.PointToSet
