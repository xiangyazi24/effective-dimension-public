/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import EffectiveDimension.Distance.DyadicTailIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Prod

namespace Kolmogorov.PointToSet
open MeasureTheory Set Filter
open scoped ENNReal NNReal
theorem FrostmanBallBound.pair_energy_lt_top
    {ν : Measure PlanePoint} [IsFiniteMeasure ν] {α : ℝ≥0} {C β : ℝ}
    (h : FrostmanBallBound ν α C) (hβ : 0 < β) (hβα : β < (α : ℝ)) :
    (∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-β) ∂(ν.prod ν)) < ⊤ := by
  let K : PlanePoint × PlanePoint → ℝ≥0∞ := fun z =>
    (ENNReal.ofReal ‖z.1-z.2‖)^(-β)
  have hK : Measurable K := ENNReal.continuous_rpow_const.measurable.comp
    (ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).norm.measurable)
  let D := ENNReal.ofReal C
  let A := ν univ + (D * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-β))) *
    (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ ((α : ℝ) - β)))⁻¹
  have hA (x : PlanePoint) :
      (∫⁻ y, K (x,y) ∂ν) ≤ A ∧ A < ⊤ := by
    have hz : ∀ᵐ y ∂ν, y ≠ x := by
      rw [ae_iff]
      simpa using h.measure_singleton_eq_zero x
    have hp : ∀ᵐ y ∂ν, 0 < ‖x-y‖ :=
      hz.mono fun y hy => norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    apply lintegral_inverse_power_bound_of_dyadic_tail ν
      (continuous_const.sub continuous_id).norm.measurable hp hβ hβα ENNReal.ofReal_ne_top
    intro n
    let r : ℝ := (1/2 : ℝ)^n
    have hr : 0 < r := by dsimp [r]; positivity
    have heq : {y : PlanePoint | ‖x-y‖ < r} = Metric.ball x r := by
      ext y
      simp only [mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    change ν {y : PlanePoint | ‖x-y‖ < r} ≤ D * ENNReal.ofReal (r^(α : ℝ))
    rw [heq, ← ENNReal.ofReal_mul h.constant_pos.le]
    exact h.bound x r hr
  change (∫⁻ z, K z ∂(ν.prod ν)) < ⊤
  rw [lintegral_prod _ hK.aemeasurable]
  have hl : (∫⁻ x, ∫⁻ y, K (x,y) ∂ν ∂ν) ≤ ∫⁻ _ : PlanePoint, A ∂ν :=
    lintegral_mono fun x => (hA x).1
  exact hl.trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top (hA 0).2 (measure_lt_top _ _))

theorem exists_orponen_trace_parameters (s α : ℝ)
    (h₁ : 1 < s) (h₂ : s < 2) (hα : 2-s < α) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ (2-s)*p < 2-p ∧ (2-s)*p < α := by
  have hPos : 0 < 2-s := by linarith
  have hPos' : 0 < 3-s := by linarith
  have hA : 1 < 2/(3-s) := by
    apply (lt_div_iff₀ hPos').mpr
    linarith
  have hB : 1 < α/(2-s) := by
    apply (lt_div_iff₀ hPos).mpr
    simpa using hα
  have hT : 1 < min 2 (min (2/(3-s)) (α/(2-s))) :=
    lt_min (by norm_num) (lt_min hA hB)
  obtain ⟨p,hp,hpT⟩ := exists_between hT
  have hp2 := hpT.trans_le (min_le_left _ _)
  have hpA := hpT.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpB := hpT.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨p,hp,hp2,?_,?_⟩
  · have hM := (lt_div_iff₀ hPos').mp hpA
    nlinarith
  · have hM := (lt_div_iff₀ hPos).mp hpB
    rwa [mul_comm] at hM
end Kolmogorov.PointToSet
