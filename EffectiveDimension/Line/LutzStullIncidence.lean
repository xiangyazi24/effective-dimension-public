/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumeration

/-!
# Lutz–Stull, Bounding the Dimension of Points on a Line, Observation A.4

For arXiv:1612.00143v3, we prove part (i), refute the radius in part (ii),
and give the radius obtained by retaining the candidate slope.
-/

namespace Kolmogorov.PointToSet

/-- Observation A.4(i), with the strict bound in the paper. -/
theorem lutzStull1612_observationA4i (a b x u v ξ ζ : ℝ) (r : ℕ)
    (hq : lineParameters ξ ζ ∈ Metric.ball (lineParameters x (a * x + b))
      (dyadicRadius r))
    (hp : lineParameters u v ∈ Metric.ball (lineParameters a b) (dyadicRadius r)) :
    |u * ξ + v - ζ| < dyadicRadius r * (|u| + |ξ| + 3) := by
  have hξ : |ξ - x| < dyadicRadius r := by
    simpa only [Real.dist_eq, lineParameters_zero] using
      (euclidean_coordinate_dist_le _ _ 0).trans_lt hq
  have hζ : |a * x + b - ζ| < dyadicRadius r := by
    simpa only [Real.dist_eq, lineParameters_one, abs_sub_comm] using
      (euclidean_coordinate_dist_le _ _ 1).trans_lt hq
  have hu : |u - a| < dyadicRadius r := by
    simpa only [Real.dist_eq, lineParameters_zero] using
      (euclidean_coordinate_dist_le _ _ 0).trans_lt hp
  have hv : |v - b| < dyadicRadius r := by
    simpa only [Real.dist_eq, lineParameters_one] using
      (euclidean_coordinate_dist_le _ _ 1).trans_lt hp
  have hrad : dyadicRadius r ≤ 1 := by
    simpa [dyadicRadius] using (dyadicRadius_antitone (Nat.zero_le r))
  have hξ' : |x - ξ| ≤ 1 := by
    rw [abs_sub_comm]
    exact hξ.le.trans hrad
  have hx : |x| ≤ |ξ| + 1 := by
    calc
      |x| = |ξ + (x - ξ)| := congrArg abs (by ring)
      _ ≤ |ξ| + |x - ξ| := abs_add_le _ _
      _ ≤ |ξ| + 1 := add_le_add le_rfl hξ'
  have hprod₁ : |u * (ξ - x)| ≤ |u| * dyadicRadius r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hξ.le (abs_nonneg _)
  have hprod₂ : |(u - a) * x| ≤ (|ξ| + 1) * dyadicRadius r := by
    rw [abs_mul]
    calc
      |u - a| * |x| ≤ dyadicRadius r * (|ξ| + 1) :=
        mul_le_mul hu.le hx (abs_nonneg _) (dyadicRadius_pos r).le
      _ = _ := mul_comm _ _
  have heq : u * ξ + v - ζ =
      ((u * (ξ - x) + (u - a) * x) + (v - b)) + (a * x + b - ζ) := by ring
  have hbound : |u * ξ + v - ζ| ≤
      |u * (ξ - x)| + |(u - a) * x| + |v - b| + |a * x + b - ζ| := by
    rw [heq]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  linarith only [hbound, hprod₁, hprod₂, hv, hζ]

/-- The printed radius in Observation A.4(ii) fails at precision one.
The nearby observation is `(1/4,0)` and the candidate is `(20,-5)`. -/
theorem lutzStull1612_observationA4ii_counterexample :
    ∃ (a b x u v ξ ζ : ℝ) (r : ℕ),
      lineParameters ξ ζ ∈ Metric.ball (lineParameters x (a * x + b)) (dyadicRadius r) ∧
      |u * ξ + v - ζ| ≤ dyadicRadius r * (|u| + |ξ| + 3) ∧
      ¬ ∃ (w z : ℝ),
        lineParameters w z ∈ Metric.ball (lineParameters u v)
          (dyadicRadius r * (2 * |a| + |x| + 5)) ∧
        a * x + b = w * x + z := by
  have hr : dyadicRadius 1 = (1 / 2 : ℝ) := by norm_num [dyadicRadius]
  refine ⟨0, 0, 0, 20, -5, 1 / 4, 0, 1, ?_, ?_, ?_⟩
  · have hd : dist (lineParameters (1 / 4) 0) (lineParameters 0 0) ^ 2 =
        (1 / 4 : ℝ) ^ 2 := by norm_num [lineParameters_dist_sq]
    have hdist : 0 ≤ dist (lineParameters (1 / 4) 0) (lineParameters 0 0) := dist_nonneg
    rw [Metric.mem_ball, hr]
    simp only [mul_zero, add_zero]
    nlinarith only [hd, hdist]
  · rw [hr]
    norm_num
  · rintro ⟨w, z, hw, hz⟩
    have hz0 : z = 0 := by simpa using hz.symm
    subst z
    rw [Metric.mem_ball, hr] at hw
    norm_num at hw
    have hcoord := euclidean_coordinate_dist_le (lineParameters w 0)
      (lineParameters 20 (-5)) (1 : Fin 2)
    rw [lineParameters_one, lineParameters_one, Real.dist_eq] at hcoord
    norm_num at hcoord
    linarith only [hw, hcoord]

/-- Observation A.4(ii) with a radius depending on the candidate slope.
It applies to every candidate meeting the printed residual bound. -/
theorem lutzStull1612_observationA4ii (a b x u v ξ ζ : ℝ) (r : ℕ)
    (hq : lineParameters ξ ζ ∈ Metric.ball (lineParameters x (a * x + b))
      (dyadicRadius r))
    (hfit : |u * ξ + v - ζ| ≤ dyadicRadius r * (|u| + |ξ| + 3)) :
    ∃ (w z : ℝ),
      lineParameters w z ∈ Metric.closedBall (lineParameters u v)
        (dyadicRadius r * (2 * |u| + |ξ| + 4)) ∧
      a * x + b = w * x + z := by
  have hξ : |ξ - x| ≤ dyadicRadius r := by
    simpa only [Real.dist_eq, lineParameters_zero] using
      (euclidean_coordinate_dist_le _ _ 0).trans (le_of_lt hq)
  have hζ : |ζ - (a * x + b)| ≤ dyadicRadius r := by
    simpa only [Real.dist_eq, lineParameters_one] using
      (euclidean_coordinate_dist_le _ _ 1).trans (le_of_lt hq)
  refine ⟨u, a * x + b - u * x, ?_, (lineEnumeration_line_incidence a b x u).symm⟩
  rw [Metric.mem_closedBall]
  have h := lineEnumeration_incidence_stability a b x u v ξ ζ (|u| + |ξ| + 3)
    (dyadicRadius r) hξ hζ (by simpa only [mul_comm] using hfit)
  convert h using 1
  ring

end Kolmogorov.PointToSet
