/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWVerticalSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Dyadic summation for compact vertical frequency support -/

namespace EffectiveDimension
open MeasureTheory Set
open scoped ENNReal

/-- A pointwise cutoff on vertical frequency eliminates all bands above its radius.
Only occupied bands require a power estimate, so a resolution floor need not be
removed at frequencies above the cutoff. -/
theorem lintegral_le_low_add_compactPowerGrowth
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → ℝ) (hv : Measurable v)
    (F : X → ℝ≥0∞) {T b : ℝ} (hb : 0 < b) (C : ℝ≥0∞)
    (hsupport : ∀ x, T < |v x| → F x = 0)
    (hband : ∀ k : ℕ, (2 : ℝ)^k ≤ T →
      (∫⁻ f in {f | (2:ℝ)^k ≤ |v f| ∧ |v f| ≤ 2*(2:ℝ)^k}, F f ∂μ) ≤
        C * ENNReal.ofReal (((2:ℝ)^k)^b)) :
    (∫⁻ f, F f ∂μ) ≤
      (∫⁻ f in {f | |v f| ≤ 1}, F f ∂μ) +
        C * ENNReal.ofReal (((2 * max 1 T)^b) / ((2:ℝ)^b - 1)) := by
  have hrestrict (S : ℝ) (hTS : T ≤ S) :
      (∫⁻ f, F f ∂μ) = ∫⁻ f in {f | |v f| ≤ S}, F f ∂μ := by
    have hmeas : MeasurableSet {f | |v f| ≤ S} :=
      measurableSet_le (continuous_abs.measurable.comp hv) measurable_const
    rw [← lintegral_indicator hmeas]
    congr 1
    funext f
    by_cases h : |v f| ≤ S
    · exact (indicator_of_mem (show f ∈ {f | |v f| ≤ S} from h) F).symm
    · exact (hsupport f (lt_of_le_of_lt hTS (lt_of_not_ge h))).trans
        (indicator_of_notMem (show f ∉ {f | |v f| ≤ S} from h) F).symm
  by_cases hT : 1 ≤ T
  · obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hT (by norm_num : (1:ℝ) < 2)
    rw [hrestrict _ hhi.le]
    have hg : (1:ℝ) < (2:ℝ)^b := Real.one_lt_rpow (by norm_num) hb
    have hpow (k : ℕ) : ((2:ℝ)^b)^k = ((2:ℝ)^k)^b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm b, Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    refine (lintegral_le_low_add_powerGrowth μ v F (n+1) hg C ?_).trans ?_
    · intro k hk
      rw [hpow k]
      exact hband k ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)).trans hlo)
    · gcongr
      rw [hpow, max_eq_right hT]
      apply Real.rpow_le_rpow (by positivity) _ hb.le
      rw [pow_succ, mul_comm (2:ℝ) T]
      exact mul_le_mul_of_nonneg_right hlo (by norm_num)
  · rw [hrestrict 1 (le_of_not_ge hT)]
    exact le_self_add
end EffectiveDimension
