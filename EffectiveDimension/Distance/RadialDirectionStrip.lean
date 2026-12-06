/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman

/-! Planar directional strip estimates used in the Kaufman bound in
Orponen, Theorem 1.13. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-- Rotate a direction by a right angle. -/
noncomputable def radialRightAngle (v : PlanePoint) : PlanePoint :=
  !₂[-v 1, v 0]

theorem norm_radialRightAngle (v : PlanePoint) :
    ‖radialRightAngle v‖ = ‖v‖ := by
  have hx : ‖radialRightAngle v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, radialRightAngle, add_comm]
  nlinarith [norm_nonneg (radialRightAngle v), norm_nonneg v]

private theorem coordinate_inner_two (u v : PlanePoint) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

theorem continuous_radialRightAngle : Continuous radialRightAngle := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0

theorem abs_inner_radialRightAngle_swap (u v : PlanePoint) :
    |⟪radialRightAngle u, v⟫_ℝ| = |⟪u, radialRightAngle v⟫_ℝ| := by
  have he : ⟪radialRightAngle u, v⟫_ℝ = -⟪u, radialRightAngle v⟫_ℝ := by
    simp [coordinate_inner_two, radialRightAngle]
  rw [he, abs_neg]

private theorem coordinate_norm_sq_two (v : PlanePoint) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private theorem inner_and_rot_sq_add (u v : PlanePoint) :
    ⟪u, v⟫_ℝ ^ 2 + ⟪u, radialRightAngle v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [coordinate_inner_two, coordinate_norm_sq_two, radialRightAngle]
  simp
  ring

theorem radialDirection_strip_subset {v : PlanePoint} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    {u ∈ Metric.sphere (0 : PlanePoint) 1 | |⟪u, v⟫_ℝ| < r} ⊆
      Metric.ball (radialRightAngle v) (2 * r) ∪
        Metric.ball (-radialRightAngle v) (2 * r) := by
  intro u hu
  have hu1 : ‖u‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hu.1
  let a : ℝ := ⟪u, v⟫_ℝ
  let b : ℝ := ⟪u, radialRightAngle v⟫_ℝ
  have ha : |a| < r := hu.2
  have hab : a ^ 2 + b ^ 2 = 1 := by
    change ⟪u, v⟫_ℝ ^ 2 + ⟪u, radialRightAngle v⟫_ℝ ^ 2 = 1
    rw [inner_and_rot_sq_add, hu1, hv]
    norm_num
  have hja : ‖radialRightAngle v‖ = 1 := (norm_radialRightAngle v).trans hv
  have hrSq : a ^ 2 < r ^ 2 := by
    rw [← sq_abs a]
    exact (sq_lt_sq' (by linarith [abs_nonneg a]) ha)
  have hcalc (w : PlanePoint) (hw : ‖w‖ = 1) (hwb : ⟪u, w⟫_ℝ ^ 2 = b ^ 2)
      (hwp : 0 ≤ ⟪u, w⟫_ℝ) : u ∈ Metric.ball w (2 * r) := by
    have hwb1 : ⟪u, w⟫_ℝ ≤ 1 := by
      have hh := real_inner_le_norm u w
      simpa only [hu1, hw, one_mul] using hh
    have hint : ⟪u, w⟫_ℝ ^ 2 ≤ ⟪u, w⟫_ℝ := by
      nlinarith [mul_nonneg hwp (sub_nonneg.mpr hwb1)]
    have hws : ‖u - w‖ ^ 2 ≤ 2 * a ^ 2 := by
      rw [norm_sub_sq_real, hu1, hw]
      nlinarith
    have hdist : ‖u - w‖ < 2 * r := by
      by_contra hn
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r) (le_of_not_gt hn) 2
      nlinarith [sq_nonneg r]
    exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hdist)
  by_cases hb : 0 ≤ b
  · exact Or.inl (hcalc _ hja rfl hb)
  · right
    refine hcalc (-radialRightAngle v) ?_ ?_ ?_
    · simpa only [norm_neg] using hja
    · simp [inner_neg_right, b]
    · rw [inner_neg_right]
      exact neg_nonneg.mpr (le_of_not_ge hb)

/-- The two-arc geometric estimate behind Kaufman's directional energy
bound. Only the ball-growth hypothesis on the direction measure is used. -/
theorem radialDirection_strip_measure_le
    {σ : Measure PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hσ : FrostmanBallBound σ α C) {v : PlanePoint} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    σ {u ∈ Metric.sphere (0 : PlanePoint) 1 | |⟪u, v⟫_ℝ| < r} ≤
      ENNReal.ofReal (C * (2 * r) ^ (α : ℝ)) +
        ENNReal.ofReal (C * (2 * r) ^ (α : ℝ)) := by
  exact ((measure_mono (radialDirection_strip_subset hv hr)).trans (measure_union_le _ _)).trans
    (add_le_add (hσ.bound _ _ (by positivity)) (hσ.bound _ _ (by positivity)))

end Kolmogorov.PointToSet
