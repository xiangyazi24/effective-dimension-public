/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWSlicePlancherel
import EffectiveDimension.Distance.OSWSlopeBand
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Quantitative truncation of the slope variable after horizontal Plancherel -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped ENNReal SchwartzMap FourierTransform RealInnerProductSpace
open Kolmogorov.PointToSet

/-- Outside the slope window the energy of the exact horizontal inverse profile
decays to arbitrary polynomial order. The estimate uses only the total mass
of the line measure and two Schwartz cutoff norms. -/
theorem lintegral_sq_norm_lineFrequencyHorizontalProfile_slopeTail_le
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ)
    (N : ℕ) {A : ℝ} (hA : 0 < A) :
    (∫⁻ a : ℝ in {a | A ≤ |a|},
      ENNReal.ofReal (‖lineFrequencyHorizontalProfile m K ν τ a‖ ^ 2)) ≤
      ENNReal.ofReal ((‖m τ‖ * ν.real univ)^2 *
        (SchwartzMap.seminorm ℝ N 0 (𝓕⁻ K : 𝓢(ℝ, ℂ)) / A^N)) *
      ∫⁻ a : ℝ, ENNReal.ofReal ‖(𝓕⁻ K : 𝓢(ℝ, ℂ)) a‖ := by
  let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
  let M := ‖m τ‖ * ν.real univ
  let C := SchwartzMap.seminorm ℝ N 0 G / A^N
  let S : Set ℝ := {a | A ≤ |a|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) measureReal_nonneg
  change (∫⁻ a : ℝ in S, ENNReal.ofReal (‖lineFrequencyHorizontalProfile m K ν τ a‖ ^ 2)) ≤
    ENNReal.ofReal (M^2 * C) * ∫⁻ a : ℝ, ENNReal.ofReal ‖G a‖
  rw [← lintegral_const_mul _ (G.continuous.norm.measurable.ennreal_ofReal)]
  calc
    _ ≤ ∫⁻ a : ℝ in S, ENNReal.ofReal (M^2 * C) * ENNReal.ofReal ‖G a‖ := by
      refine lintegral_mono_ae ((ae_restrict_iff' hS).2 ?_)
      apply ae_of_all
      intro a ha
      have hGa : ‖G a‖ ≤ C := by
        apply (le_div_iff₀ (pow_pos hA _)).2
        have ha' : A ≤ ‖a‖ := by
          rw [Real.norm_eq_abs]
          exact ha
        calc
          ‖G a‖ * A^N ≤ ‖G a‖ * ‖a‖^N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le ha' N) (norm_nonneg _)
          _ = ‖a‖^N * ‖G a‖ := mul_comm _ _
          _ ≤ SchwartzMap.seminorm ℝ N 0 G := SchwartzMap.norm_pow_mul_le_seminorm ℝ G N a
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M^2 * C)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (M * ‖G a‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_lineFrequencyHorizontalProfile_le m K ν τ a) 2
        _ = M^2 * (‖G a‖ * ‖G a‖) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hGa (norm_nonneg _)) (sq_nonneg _)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- The one-dimensional quantity in the slope-tail estimate is finite. -/
theorem lintegral_norm_inverseSchwartz_lt_top (K : 𝓢(ℝ, ℂ)) :
    (∫⁻ a : ℝ, ENNReal.ofReal ‖(𝓕⁻ K : 𝓢(ℝ, ℂ)) a‖) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (𝓕⁻ K : 𝓢(ℝ, ℂ)).integrable.norm
    (ae_of_all _ fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_lt_top

private theorem inner_oswBandPlane (x y : ℝ × ℝ) :
    inner ℝ (oswBandPlane x) (oswBandPlane y) = x.1*y.1 + x.2*y.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]
  rfl

/-- Exact link between the line-coordinate phase average and the Euclidean
characteristic function. The sign in the second coordinate is negative; the
factor 2π comes from the phase convention. -/
theorem integral_lineFrequencyPhase_eq_charFun
    (ν : Measure (ℝ × ℝ)) (τ a : ℝ) :
    (∫ x : ℝ × ℝ, lineFrequencyPhase τ (x.2-a*x.1) ∂ν) =
      charFun (ν.map oswBandPlane)
        (oswBandPlane (2*Real.pi*(τ*a), -(2*Real.pi*τ))) := by
  rw [charFun_apply, integral_map oswBandPlane.measurable.aemeasurable
    (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_oswBandPlane]
  unfold lineFrequencyPhase
  congr 2
  push_cast
  ring

/-- The actual translated slice has horizontal energy equal to the weighted
Euclidean line spectrum. Both Schwartz windows remain in the exact formula. -/
theorem lintegral_sq_norm_lineFrequencyKernel_slice_eq_charFun
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (τ : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖lineFrequencyKernel m K ν (ξ,τ)‖ ^ 2)) =
      ∫⁻ a : ℝ, ENNReal.ofReal (‖m τ‖^2 * ‖(𝓕⁻ K : 𝓢(ℝ, ℂ)) a‖^2 *
        ‖charFun (ν.map oswBandPlane) (oswBandPlane (2*Real.pi*(τ*a), -(2*Real.pi*τ)))‖^2) := by
  rw [lintegral_sq_norm_lineFrequencyKernel_slice]
  apply lintegral_congr
  intro a
  rw [lineFrequencyHorizontalProfile, integral_lineFrequencyPhase_eq_charFun,
    norm_mul, norm_mul, mul_pow, mul_pow]

end EffectiveDimension
