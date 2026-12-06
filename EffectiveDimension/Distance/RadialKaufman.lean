/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialDirectionStrip
import EffectiveDimension.Distance.DyadicTailIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-! The inverse-power angular estimate for planar directions, as used
in Orponen, Theorem 1.13. -/

namespace Kolmogorov.PointToSet

open Filter Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

private theorem inner_zero_side {v u : PlanePoint} (hv : ‖v‖ = 1)
    (hu : u ∈ Metric.sphere (0 : PlanePoint) 1)
    (h : ⟪u, v⟫_ℝ = 0) :
    u = radialRightAngle v ∨ u = -radialRightAngle v := by
  by_contra hn
  push Not at hn
  have h₁ : 0 < dist u (radialRightAngle v) := dist_pos.mpr hn.1
  have h₂ : 0 < dist u (-radialRightAngle v) := dist_pos.mpr hn.2
  let r : ℝ := min (dist u (radialRightAngle v)) (dist u (-radialRightAngle v)) / 2
  have hr : 0 < r := div_pos (lt_min h₁ h₂) (by norm_num)
  have hh : u ∈ {e ∈ Metric.sphere (0 : PlanePoint) 1 | |⟪e, v⟫_ℝ| < r} :=
    ⟨hu, by simpa [h] using hr⟩
  rcases radialDirection_strip_subset hv hr hh with hh | hh
  · have hc := Metric.mem_ball.mp hh
    have hh₁ : 2 * r ≤ dist u (radialRightAngle v) := by
      dsimp only [r]
      linarith [min_le_left (dist u (radialRightAngle v)) (dist u (-radialRightAngle v))]
    exact (not_lt_of_ge hh₁) hc
  · have hc := Metric.mem_ball.mp hh
    have hh₂ : 2 * r ≤ dist u (-radialRightAngle v) := by
      dsimp only [r]
      linarith [min_le_right (dist u (radialRightAngle v)) (dist u (-radialRightAngle v))]
    exact (not_lt_of_ge hh₂) hc

/-- A direction measure obeying a Frostman bound of exponent α integrates
the inverse β-power of every unit-direction projection uniformly for
β strictly below α. -/
theorem exists_uniform_angular_inverse_power_bound
    (σ : Measure PlanePoint) [IsFiniteMeasure σ]
    (hsphere : σ (Metric.sphere (0 : PlanePoint) 1)ᶜ = 0)
    {α : ℝ≥0} {C β : ℝ} (hσ : FrostmanBallBound σ α C)
    (hβ : 0 < β) (hβα : β < (α : ℝ)) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ v : PlanePoint, ‖v‖ = 1 →
      (∫⁻ e, (ENNReal.ofReal |⟪e, v⟫_ℝ|) ^ (-β) ∂σ) ≤ A := by
  let D := ENNReal.ofReal (2 * C * (2 : ℝ) ^ (α : ℝ))
  let R := ENNReal.ofReal ((1 / 2 : ℝ) ^ ((α : ℝ) - β))
  let A := σ univ + (D * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-β))) * (1 - R)⁻¹
  have hbound (v : PlanePoint) (hv : ‖v‖ = 1) :
      (∫⁻ e, (ENNReal.ofReal |⟪e, v⟫_ℝ|) ^ (-β) ∂σ) ≤ A ∧ A < ⊤ := by
    have hmeas : Measurable (fun e : PlanePoint => |⟪e, v⟫_ℝ|) :=
      (continuous_id.inner continuous_const).abs.measurable
    have hS : ∀ᵐ e ∂σ, e ∈ Metric.sphere (0 : PlanePoint) 1 := by
      rw [ae_iff]
      exact hsphere
    have hne (u : PlanePoint) : ∀ᵐ e ∂σ, e ≠ u := by
      rw [ae_iff]
      simpa using hσ.measure_singleton_eq_zero u
    have hpos : ∀ᵐ e ∂σ, 0 < |⟪e, v⟫_ℝ| := by
      filter_upwards [hS, hne (radialRightAngle v), hne (-radialRightAngle v)] with e he h₁ h₂
      exact abs_pos.mpr (fun hh => (inner_zero_side hv he hh).elim h₁ h₂)
    apply lintegral_inverse_power_bound_of_dyadic_tail σ hmeas hpos hβ hβα
      ENNReal.ofReal_ne_top
    intro n
    let r : ℝ := (1 / 2 : ℝ) ^ n
    have hr : 0 < r := by dsimp [r]; positivity
    have hsub : {e | |⟪e, v⟫_ℝ| < r} ∩ Metric.sphere (0 : PlanePoint) 1 =
        {e ∈ Metric.sphere (0 : PlanePoint) 1 | |⟪e, v⟫_ℝ| < r} := by
      ext e
      simp [and_comm]
    change σ {e | |⟪e, v⟫_ℝ| < r} ≤ D * ENNReal.ofReal (r ^ (α : ℝ))
    rw [← measure_inter_conull hsphere, hsub]
    apply (radialDirection_strip_measure_le hσ hv hr).trans_eq
    have hpn : 0 ≤ C * (2 * r) ^ (α : ℝ) :=
      mul_nonneg hσ.constant_pos.le (Real.rpow_nonneg (by positivity) _)
    have hcoef : 0 ≤ 2 * C * (2 : ℝ) ^ (α : ℝ) :=
      mul_nonneg (by linarith [hσ.constant_pos]) (Real.rpow_nonneg (by norm_num) _)
    dsimp only [D]
    rw [← ENNReal.ofReal_add hpn hpn, ← ENNReal.ofReal_mul hcoef,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    congr 1
    ring
  let v : PlanePoint := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hv : ‖v‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).norm_eq_one (0 : Fin 2)
  exact ⟨A, (hbound v hv).2, fun e he => (hbound e he).1⟩

theorem exists_angular_inverse_power_bound
    (σ : Measure PlanePoint) [IsFiniteMeasure σ]
    (hsphere : σ (Metric.sphere (0 : PlanePoint) 1)ᶜ = 0)
    {α : ℝ≥0} {C β : ℝ} (hσ : FrostmanBallBound σ α C)
    (hβ : 0 < β) (hβα : β < (α : ℝ)) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧ ∀ v : PlanePoint,
      (∫⁻ e, (ENNReal.ofReal |⟪e, v⟫_ℝ|) ^ (-β) ∂σ) ≤
        A * (ENNReal.ofReal ‖v‖) ^ (-β) := by
  obtain ⟨A, hA, hbound⟩ := exists_uniform_angular_inverse_power_bound σ hsphere hσ hβ hβα
  have hp : 0 < A + 1 := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left bot_le)
  refine ⟨A + 1, hp, ENNReal.add_lt_top.mpr ⟨hA, by simp⟩, ?_⟩
  intro v
  by_cases hz : v = 0
  · subst v
    simp [ENNReal.zero_rpow_of_neg (neg_neg_of_pos hβ), hp.ne']
  let u := (‖v‖)⁻¹ • v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have hvu : ‖v‖ • u = v := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  let m := (ENNReal.ofReal ‖v‖) ^ (-β)
  have hm : m ≠ ⊤ := by
    dsimp only [m]
    rw [ENNReal.ofReal_rpow_of_pos hvpos]
    exact ENNReal.ofReal_ne_top
  have hscale (e : PlanePoint) :
      (ENNReal.ofReal |⟪e, v⟫_ℝ|) ^ (-β) =
        m * (ENNReal.ofReal |⟪e, u⟫_ℝ|) ^ (-β) := by
    nth_rw 1 [← hvu]
    rw [real_inner_smul_right, abs_mul, abs_norm, ENNReal.ofReal_mul (norm_nonneg v)]
    exact ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ hm, mul_comm (A + 1)]
  exact mul_le_mul_of_nonneg_left ((hbound u hu).trans (le_add_of_nonneg_right bot_le)) bot_le

/-- Kaufman's averaged planar projection energy estimate, written as its
nonnegative pair integral. The exponent β is strictly smaller than the
ball-growth exponent of the direction measure. -/
theorem exists_averaged_scalar_projection_energy_bound
    (σ : Measure PlanePoint) [IsFiniteMeasure σ]
    (hsphere : σ (Metric.sphere (0 : PlanePoint) 1)ᶜ = 0)
    {α : ℝ≥0} {C β : ℝ} (hσ : FrostmanBallBound σ α C)
    (hβ : 0 < β) (hβα : β < (α : ℝ)) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (ν : Measure PlanePoint) [IsFiniteMeasure ν],
      (∫⁻ e, ∫⁻ z : PlanePoint × PlanePoint,
        (ENNReal.ofReal |⟪e, z.1 - z.2⟫_ℝ|) ^ (-β) ∂(ν.prod ν) ∂σ) ≤
      A * ∫⁻ z : PlanePoint × PlanePoint,
        (ENNReal.ofReal ‖z.1 - z.2‖) ^ (-β) ∂(ν.prod ν) := by
  obtain ⟨A, _, hA, hbound⟩ := exists_angular_inverse_power_bound σ hsphere hσ hβ hβα
  refine ⟨A, hA, fun ν _ => ?_⟩
  have hk : Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) =>
    (ENNReal.ofReal |⟪p.1, p.2.1 - p.2.2⟫_ℝ|) ^ (-β)) := by
    apply ENNReal.continuous_rpow_const.measurable.comp
    exact ENNReal.measurable_ofReal.comp
      (continuous_fst.inner ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd))).abs.measurable
  rw [lintegral_lintegral_swap hk.aemeasurable, ← lintegral_const_mul' _ _ hA.ne]
  exact lintegral_mono fun z => hbound (z.1 - z.2)

/-- The same estimate for projection onto the line perpendicular to each
selected unit direction, as in Orponen, Theorem 1.13. -/
theorem exists_averaged_perpendicular_projection_energy_bound
    (σ : Measure PlanePoint) [IsFiniteMeasure σ]
    (hsphere : σ (Metric.sphere (0 : PlanePoint) 1)ᶜ = 0)
    {α : ℝ≥0} {C β : ℝ} (hσ : FrostmanBallBound σ α C)
    (hβ : 0 < β) (hβα : β < (α : ℝ)) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (ν : Measure PlanePoint) [IsFiniteMeasure ν],
      (∫⁻ e, ∫⁻ z : PlanePoint × PlanePoint,
        (ENNReal.ofReal |⟪radialRightAngle e, z.1 - z.2⟫_ℝ|) ^ (-β)
          ∂(ν.prod ν) ∂σ) ≤
      A * ∫⁻ z : PlanePoint × PlanePoint,
        (ENNReal.ofReal ‖z.1 - z.2‖) ^ (-β) ∂(ν.prod ν) := by
  obtain ⟨A, _, hA, hbound⟩ := exists_angular_inverse_power_bound σ hsphere hσ hβ hβα
  refine ⟨A, hA, fun ν _ => ?_⟩
  have hk : Measurable (fun p : PlanePoint × (PlanePoint × PlanePoint) =>
    (ENNReal.ofReal |⟪radialRightAngle p.1, p.2.1 - p.2.2⟫_ℝ|) ^ (-β)) := by
    apply ENNReal.continuous_rpow_const.measurable.comp
    have hc : Continuous (fun p : PlanePoint × (PlanePoint × PlanePoint) =>
        ⟪radialRightAngle p.1, p.2.1 - p.2.2⟫_ℝ) :=
      (continuous_radialRightAngle.comp continuous_fst).inner
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))
    exact ENNReal.measurable_ofReal.comp hc.abs.measurable
  rw [lintegral_lintegral_swap hk.aemeasurable, ← lintegral_const_mul' _ _ hA.ne]
  refine lintegral_mono fun z => ?_
  simp_rw [abs_inner_radialRightAngle_swap]
  simpa only [norm_radialRightAngle] using hbound (radialRightAngle (z.1 - z.2))





end Kolmogorov.PointToSet
