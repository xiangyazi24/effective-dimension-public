/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.VanishingPowerSublevels
import EffectiveDimension.Distance.ThinTubeAngularCollision
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Angular inverse-power energy from a secant strip bound -/

namespace Kolmogorov.PointToSet

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology

/-- The angular collision energy, integrated over pins, is bounded by the
ordinary secant inverse-power weight times a uniform finite constant.
The constant depends on the upper strip bound, not on the two target
points. This is the energy input to the elementary high-pin seed. -/
theorem radialCollision_angularEnergyBound
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    {L C α β : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hβ : 0 < β) (hβα : β < α) :
    let B := μ univ + (ENNReal.ofReal C * ENNReal.ofReal ((1/2 : ℝ)^(-β))) *
      (1-ENNReal.ofReal ((1/2 : ℝ)^(α-β)))⁻¹
    B < ⊤ ∧ ∀ (y z : PlanePoint), y ≠ z →
      (∀ᵐ x ∂μ, (x ≠ y ∧ x ≠ z) ∧ (dist y x ≤ L ∧ dist z x ≤ L)) →
      (∀ r : ℝ, 0 < r →
        μ (pinLineTube y (pinnedRadialDirection y z) r) ≤ ENNReal.ofReal (C*r^α)) →
      (∫⁻ x, (ENNReal.ofReal
        (dist (pinnedRadialDirection x y) (pinnedRadialDirection x z)))^(-β) ∂μ) ≤
        ENNReal.ofReal (((dist z y)/(L*L))^(-β)) * B := by
  intro B
  have hratio : ENNReal.ofReal ((1/2 : ℝ)^(α-β)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hβα))
  have hfinite : B < ⊤ := by
    dsimp only [B]
    apply ENNReal.add_lt_top.mpr
    refine ⟨measure_lt_top _ _, ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ?_⟩
    rw [← ENNReal.tsum_geometric]
    exact tsum_geometric_lt_top.mpr hratio
  refine ⟨hfinite,?_⟩
  intro y z hyz hpins htube
  let g (x : PlanePoint) := dist (pinnedRadialDirection x y) (pinnedRadialDirection x z)
  let k : ℝ := dist z y / (L*L)
  have hk : 0 < k := div_pos (dist_pos.mpr hyz.symm) (by positivity)
  let f (x : PlanePoint) := g x / k
  have hg_meas (y : PlanePoint) : Measurable (fun x => pinnedRadialDirection x y) := by
    have h : Measurable (fun x : PlanePoint => y-x) := (continuous_const.sub continuous_id).measurable
    exact h.norm.inv.smul h
  have hf : Measurable f := ((hg_meas y).dist (hg_meas z)).div_const k
  have htail (n : ℕ) : μ {x | f x < (1/2 : ℝ)^n} ≤
      ENNReal.ofReal C * ENNReal.ofReal (((1/2 : ℝ)^n)^α) := by
    let ρ : ℝ := (1/2 : ℝ)^n
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hset : {x | f x < ρ} = {x | g x < ρ*k} := by
      ext x
      exact div_lt_iff₀ hk
    rw [hset, ← ENNReal.ofReal_mul hC]
    have hc := radialCollision_measure_le_of_secantTube μ y z hyz hL
      (mul_pos hρ hk) hpins htube
    have hscale : L * L * (ρ*k) / dist z y = ρ := by
      dsimp only [k]
      field_simp [hL.ne', (dist_pos.mpr hyz.symm).ne']
    rw [hscale] at hc
    exact hc
  have hfpos := ae_pos_of_dyadicPowerSublevels μ (hβ.trans hβα) ENNReal.ofReal_ne_top htail
  have hI := (lintegral_inverse_power_bound_of_dyadic_tail μ hf hfpos hβ hβα
    ENNReal.ofReal_ne_top htail).1
  change (∫⁻ x, (ENNReal.ofReal (g x)) ^ (-β) ∂μ) ≤ _
  have hmul : ∀ᵐ x ∂μ,
      (ENNReal.ofReal (g x)) ^ (-β) =
        ENNReal.ofReal (k^(-β)) * (ENNReal.ofReal (f x)) ^ (-β) := by
    filter_upwards [hfpos] with x hx
    have hgf : g x = k*f x := by dsimp [f]; field_simp
    rw [hgf, ENNReal.ofReal_rpow_of_pos (mul_pos hk hx),
      Real.mul_rpow hk.le hx.le, ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _),
      ENNReal.ofReal_rpow_of_pos hx]
  have hmeas : Measurable (fun x => (ENNReal.ofReal (f x))^(-β)) :=
    ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp hf)
  rw [lintegral_congr_ae hmul, lintegral_const_mul _ hmeas]
  exact mul_le_mul_right hI _

end Kolmogorov.PointToSet
