/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite power sums for dyadic vertical-frequency bands -/

namespace EffectiveDimension

open MeasureTheory Set
open scoped ENNReal

/-- A low band together with the first N dyadic annuli covers the strip
of width 2^N. Overlap on their boundaries does not require a null-set argument. -/
theorem lintegral_le_low_add_dyadicAnnuli
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → ℝ) (F : X → ℝ≥0∞)
    (N : ℕ) :
    (∫⁻ f in {f | |v f| ≤ (2:ℝ)^N}, F f ∂μ) ≤
      (∫⁻ f in {f | |v f| ≤ 1}, F f ∂μ) +
        ∑ k ∈ Finset.range N, ∫⁻ f in {f | (2:ℝ)^k ≤ |v f| ∧ |v f| ≤ 2*(2:ℝ)^k}, F f ∂μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    let T : Set X := {f | |v f| ≤ (2:ℝ)^n}
    let U : Set X := {f | (2:ℝ)^n ≤ |v f| ∧ |v f| ≤ 2*(2:ℝ)^n}
    have hsub : {f | |v f| ≤ (2:ℝ)^(n+1)} ⊆ T ∪ U := by
      intro f hf
      have hf' : |v f| ≤ 2*(2:ℝ)^n := by
        simpa only [Set.mem_ofPred_eq, pow_succ, mul_comm] using hf
      by_cases h : f ∈ T
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_ge h, hf'⟩
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (lintegral_mono_set hsub).trans
      ((lintegral_union_le F T U).trans (add_le_add_left ih _))

/-- A finite dyadic power sum can be charged to its outer radius. Here b is
the growth per dyadic step; in applications it is 2 to the power of a
positive incidence exponent. -/
theorem lintegral_le_low_add_powerGrowth
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → ℝ) (F : X → ℝ≥0∞)
    (N : ℕ) {b : ℝ} (hb : 1 < b) (C : ℝ≥0∞)
    (hbound : ∀ k < N,
      (∫⁻ f in {f | (2:ℝ)^k ≤ |v f| ∧ |v f| ≤ 2*(2:ℝ)^k}, F f ∂μ) ≤
        C * ENNReal.ofReal (b^k)) :
    (∫⁻ f in {f | |v f| ≤ (2:ℝ)^N}, F f ∂μ) ≤
      (∫⁻ f in {f | |v f| ≤ 1}, F f ∂μ) + C * ENNReal.ofReal (b^N / (b-1)) := by
  refine (lintegral_le_low_add_dyadicAnnuli μ v F N).trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ k ∈ Finset.range N, C * ENNReal.ofReal (b^k) := by
      exact Finset.sum_le_sum fun k hk => hbound k (Finset.mem_range.mp hk)
    _ = C * ENNReal.ofReal (∑ k ∈ Finset.range N, b^k) := by
      rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => pow_nonneg (zero_le_one.trans hb.le) i
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (sub_pos.mpr hb), geom_sum_mul]
      exact sub_le_self _ zero_le_one

end EffectiveDimension
