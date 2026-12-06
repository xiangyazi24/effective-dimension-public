/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialMeasure

/-! # Thin tubes give radial Frostman estimates
The elementary geometric step following Fiedler–Stull,
arXiv:2408.00889v2, Corollary 32 and Lemma 33. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- The open tube of half-width r around the line through x in unit direction e,
as used in Fiedler–Stull, arXiv:2408.00889v2, §5 and Lemma 33. -/
def pinLineTube (x e : PlanePoint) (r : ℝ) : Set PlanePoint :=
  {y | ∃ t : ℝ, dist y (x + t • e) < r}

private theorem radial_dist_ray (x y e : PlanePoint) (hxy : x ≠ y) :
    dist y (x + dist y x • e) =
      dist y x * dist (pinnedRadialDirection x y) e := by
  have hden : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hrepr : y = x + dist y x • pinnedRadialDirection x y := by
    have hv : dist y x • pinnedRadialDirection x y = y - x := by
      rw [dist_eq_norm, pinnedRadialDirection, smul_smul, mul_inv_cancel₀ hden, one_smul]
    rw [hv]
    abel
  calc
    _ = dist (x + dist y x • pinnedRadialDirection x y) (x + dist y x • e) :=
      congrArg (fun q => dist q (x + dist y x • e)) hrepr
    _ = dist (dist y x • pinnedRadialDirection x y) (dist y x • e) := by
      simp
    _ = _ := by rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]

/-- A bounded atomless-at-the-pin target measure with a power upper bound on
tubes through the pin has a Frostman radial pushforward. Balls in the ambient
direction plane may be recentered at a direction in their target fibre at
the cost of doubling their radius. Fiedler–Stull, arXiv:2408.00889v2, Lemma 33. -/
theorem radialPushforward_frostman_of_pinLineTube
    (ν : Measure PlanePoint) (x : PlanePoint) {τ : ℝ≥0} {C M : ℝ}
    (hτ : 0 < τ) (hC : 0 < C) (hM : 0 < M)
    (hν : ∀ᵐ y ∂ν, x ≠ y ∧ dist y x ≤ M)
    (htube : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      ν (pinLineTube x e q) ≤ ENNReal.ofReal (C * q ^ (τ : ℝ))) :
    FrostmanBallBound (radialPushforward ν x) τ (C * (2 * M) ^ (τ : ℝ)) := by
  refine ⟨hτ, mul_pos hC (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro z r hr
  rw [radialPushforward_apply Metric.isOpen_ball.measurableSet]
  by_cases hex : ∃ y : PlanePoint, x ≠ y ∧ pinnedRadialDirection x y ∈ ball z r
  · obtain ⟨y₀,hy₀,hz₀⟩ := hex
    let e := pinnedRadialDirection x y₀
    have hbound : ν (pinnedRadialDirection x ⁻¹' ball z r) ≤
        ν (pinLineTube x e (2 * M * r)) := by
      apply measure_mono_ae
      filter_upwards [hν] with y hy hp
      change pinnedRadialDirection x y ∈ ball z r at hp
      have hd : dist (pinnedRadialDirection x y) e < 2 * r := by
        have hd₁ := mem_ball.mp hp
        have hd₂ := mem_ball.mp hz₀
        have hh := dist_triangle (pinnedRadialDirection x y) z e
        change dist e z < r at hd₂
        rw [dist_comm e z] at hd₂
        linarith
      refine ⟨dist y x, ?_⟩
      rw [radial_dist_ray x y e hy.1]
      calc
        _ ≤ M * dist (pinnedRadialDirection x y) e :=
          mul_le_mul_of_nonneg_right hy.2 dist_nonneg
        _ < M * (2*r) := mul_lt_mul_of_pos_left hd hM
        _ = 2 * M * r := by ring
    refine hbound.trans ((htube e (pinnedRadialDirection_unit x y₀ hy₀)
      (2 * M * r) (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*M) hr.le, mul_assoc]
  · have hzero : ν (pinnedRadialDirection x ⁻¹' ball z r) = 0 := by
      apply le_antisymm _ bot_le
      change ν (pinnedRadialDirection x ⁻¹' ball z r) ≤ 0
      rw [← measure_empty (μ := ν)]
      apply measure_mono_ae
      filter_upwards [hν] with y hy hp
      exact (hex ⟨y,hy.1,hp⟩).elim
    rw [hzero]
    exact bot_le

end Kolmogorov.PointToSet
