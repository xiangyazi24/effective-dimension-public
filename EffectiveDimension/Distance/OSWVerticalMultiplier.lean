/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.BandlimitedCutoff
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Slope-coordinate Fourier densities -/

namespace EffectiveDimension

open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform

/-- The scaled multiplier of a planar spectrum in slope coordinates.
The order of the arguments is slope, then vertical frequency. -/
noncomputable def fourierMultiplierDensity
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ) (δ a t : ℝ) : ℂ :=
  H (δ * t) * φ (a, t)

theorem fourierMultiplierDensity_eq_zero_of_le
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ) {δ R : ℝ}
    (hδ : 0 < δ) (hH : ∀ ξ : ℝ, R ≤ |ξ| → H ξ = 0)
    {a t : ℝ} (ht : R / δ ≤ |t|) :
    fourierMultiplierDensity H φ δ a t = 0 := by
  have hscaled : R ≤ |δ * t| := by
    rw [abs_mul, abs_of_pos hδ, mul_comm]
    exact (div_le_iff₀ hδ).mp ht
  simp [fourierMultiplierDensity, hH (δ * t) hscaled]

/-- The low-frequency rectangle is controlled directly, with no
division by the vertical frequency. -/
theorem lintegral_fourierMultiplierDensity_zeroBand_le
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ)
    (hφ : ∀ z : ℝ × ℝ, ‖φ z‖ ≤ 1) (δ A R : ℝ) :
    (∫⁻ t : ℝ in Icc (-R) R, ∫⁻ a : ℝ in Icc (-A) A,
      ENNReal.ofReal (‖fourierMultiplierDensity H φ δ a t‖ ^ 2)) ≤
      ENNReal.ofReal (2*R) * (ENNReal.ofReal (2*A) *
        ENNReal.ofReal (((SchwartzMap.seminorm ℝ 0 0) H) ^ 2)) := by
  let C := (SchwartzMap.seminorm ℝ 0 0) H
  have hnorm (a t : ℝ) : ‖fourierMultiplierDensity H φ δ a t‖ ≤ C := by
    rw [fourierMultiplierDensity, norm_mul]
    calc
      _ ≤ ‖H (δ*t)‖ * 1 := mul_le_mul_of_nonneg_left (hφ _) (norm_nonneg _)
      _ ≤ C := by simpa [C] using SchwartzMap.norm_le_seminorm ℝ H (δ*t)
  have hb (a t : ℝ) :
      ENNReal.ofReal (‖fourierMultiplierDensity H φ δ a t‖ ^ 2) ≤ ENNReal.ofReal (C^2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hnorm a t) _)
  calc
    _ ≤ ∫⁻ _t : ℝ in Icc (-R) R, ∫⁻ _a : ℝ in Icc (-A) A,
          ENNReal.ofReal (C^2) := lintegral_mono fun t => lintegral_mono fun a => hb a t
    _ = _ := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [show R - -R = 2*R by ring, show A - -A = 2*A by ring]
      ac_rfl

theorem fourierMultiplierDensity_energy_factor
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ) (δ a t : ℝ) :
    ENNReal.ofReal (‖fourierMultiplierDensity H φ δ a t‖^2) =
      ENNReal.ofReal (‖H (δ*t)‖^2) *
        ENNReal.ofReal (‖φ (a,t)‖^2) := by
  rw [fourierMultiplierDensity, norm_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]

/-- The Schwartz seminorm bounds the multiplier at every point
above a strictly positive scale. -/
theorem fourierMultiplierDensity_multiplier_bound
    (H : 𝓢(ℝ, ℂ)) (k : ℕ) {δ R t : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : R ≤ |t|) :
    ‖H (δ*t)‖ ≤ (SchwartzMap.seminorm ℝ k 0) H / (δ*R)^k := by
  apply (le_div_iff₀ (pow_pos (mul_pos hδ hR) _)).mpr
  calc
    _ ≤ ‖H (δ*t)‖ * ‖δ*t‖^k := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      exact pow_le_pow_left₀ (mul_nonneg hδ.le hR.le)
        (mul_le_mul_of_nonneg_left ht hδ.le) _
    _ ≤ _ := by
      rw [mul_comm]
      exact SchwartzMap.norm_pow_mul_le_seminorm ℝ H k (δ*t)

/-- Restricting the slope variable to a compact interval makes the
two-dimensional frequency profile compactly supported. -/
noncomputable def windowedFourierMultiplierDensity
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ) (δ A : ℝ) : ℝ × ℝ → ℂ :=
  {p : ℝ × ℝ | p.1 ∈ Icc (-A) A}.indicator (fun p =>
    fourierMultiplierDensity H φ δ p.1 p.2)

theorem windowedFourierMultiplierDensity_hasCompactSupport
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ) {δ R : ℝ} (A : ℝ)
    (hδ : 0 < δ) (hH : ∀ ξ : ℝ, R ≤ |ξ| → H ξ = 0) :
    HasCompactSupport (windowedFourierMultiplierDensity H φ δ A) := by
  refine HasCompactSupport.intro
    ((isCompact_Icc (a := -A) (b := A)).prod
      (isCompact_Icc (a := -(R/δ)) (b := R/δ))) ?_
  intro p hp
  by_cases ha : p.1 ∈ Icc (-A) A
  · have ht : ¬ |p.2| ≤ R/δ := fun ht => hp ⟨ha, abs_le.mp ht⟩
    change {p : ℝ × ℝ | p.1 ∈ Icc (-A) A}.indicator _ p = _
    rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (-A) A} from ha)]
    exact fourierMultiplierDensity_eq_zero_of_le H φ hδ hH (le_of_lt (lt_of_not_ge ht))
  · exact indicator_of_notMem
      (show p ∉ {p : ℝ × ℝ | p.1 ∈ Icc (-A) A} from ha) _

theorem windowedFourierMultiplierDensity_memLp_two
    (H : 𝓢(ℝ, ℂ)) (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ)
    (hφ₁ : ∀ p : ℝ × ℝ, ‖φ p‖ ≤ 1) {δ R : ℝ} (A : ℝ)
    (hδ : 0 < δ) (hH : ∀ ξ : ℝ, R ≤ |ξ| → H ξ = 0) :
    MemLp (windowedFourierMultiplierDensity H φ δ A) 2 volume := by
  let C := (SchwartzMap.seminorm ℝ 0 0) H
  have hm :
      Measurable (fun p : ℝ × ℝ => fourierMultiplierDensity H φ δ p.1 p.2) := by
    exact (H.continuous.measurable.comp (measurable_const.mul measurable_snd)).mul hφ
  have hwin : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (-A) A} :=
    measurable_fst measurableSet_Icc
  refine (windowedFourierMultiplierDensity_hasCompactSupport H φ A hδ hH).memLp_of_bound
    (hm.indicator hwin).aestronglyMeasurable C (ae_of_all _ fun p => ?_)
  by_cases hp : p.1 ∈ Icc (-A) A
  · change ‖{p : ℝ × ℝ | p.1 ∈ Icc (-A) A}.indicator _ p‖ ≤ _
    rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (-A) A} from hp),
      fourierMultiplierDensity, norm_mul]
    calc
      _ ≤ ‖H (δ*p.2)‖ * 1 := mul_le_mul_of_nonneg_left (hφ₁ p) (norm_nonneg _)
      _ ≤ C := by simpa [C] using SchwartzMap.norm_le_seminorm ℝ H (δ*p.2)
  · change ‖{p : ℝ × ℝ | p.1 ∈ Icc (-A) A}.indicator _ p‖ ≤ _
    rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ∈ Icc (-A) A} from hp),
      norm_zero]
    exact apply_nonneg _ _

/-- A nonnegative interval majorant can be used as multiplier while
retaining compact support of the windowed density. -/
theorem exists_windowedFourierMultiplierDensity
    (φ : ℝ × ℝ → ℂ) (A L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : 𝓢(ℝ, ℂ),
      HasCompactSupport (windowedFourierMultiplierDensity H φ δ A) ∧
      (∀ x : ℝ, ((𝓕⁻ H : 𝓢(ℝ, ℂ)) x).im = 0) ∧
      (∀ x : ℝ, 0 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) x).re) ∧
      (∀ x : ℝ, |x| ≤ L → 1 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) x).re) := by
  obtain ⟨H, R, _hR, hH, hIm, hRe, hOne⟩ :=
    exists_bandlimited_interval_majorant L
  exact ⟨H, windowedFourierMultiplierDensity_hasCompactSupport H φ A hδ hH,
    hIm, hRe, hOne⟩

end EffectiveDimension
