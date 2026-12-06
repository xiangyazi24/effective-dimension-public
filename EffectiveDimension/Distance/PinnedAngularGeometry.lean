/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.Tactic.FieldSimp

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- The rational parametrization of the unit circle by stereographic
projection, t ↦ (2t/(1+t²), s(1−t²)/(1+t²)); the sign s = ±1 selects the
upper or lower half. -/
def pinnedAngularChart (s t : ℝ) : PlanePoint :=
  WithLp.toLp 2 (fun j : Fin 2 => if j = 0 then 2*t/(1+t^2) else s*(1-t^2)/(1+t^2))

/-- The same circle chart on rational parameters, with rational
coordinates. -/
def pinnedAngularChartRat (s t : ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then 2*t/(1+t^2) else s*(1-t^2)/(1+t^2)

/-- The rational chart and the real chart agree on rational
parameters. -/
theorem pinnedAngularChartRat_point (s t : ℚ) :
    rationalEuclideanPoint (pinnedAngularChartRat s t) = pinnedAngularChart s t := by
  ext j
  rw [rationalEuclideanPoint_apply]
  by_cases h : j = 0 <;> simp [pinnedAngularChart, pinnedAngularChartRat, h]

/-- The circle chart is 2-Lipschitz in the parameter for a fixed
sign s with s² = 1. -/
theorem pinnedAngularChart_dist (s t v : ℝ) (hs : s^2 = 1) :
    dist (pinnedAngularChart s t) (pinnedAngularChart s v) ≤ 2 * |t-v| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pinnedAngularChart, WithLp.ofLp_toLp, ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
    Real.dist_eq]
  have ht : 0 < 1 + t^2 := by positivity
  have hv : 0 < 1 + v^2 := by positivity
  have hsq :
      |2*t/(1+t^2) - 2*v/(1+v^2)|^2 +
      |s*(1-t^2)/(1+t^2) - s*(1-v^2)/(1+v^2)|^2 =
      4*(t-v)^2/((1+t^2)*(1+v^2)) := by
    rw [sq_abs, sq_abs]
    field_simp
    linear_combination (4*(t-v)^2*(t+v)^2)*(hs)
  rw [hsq]
  have hden : 1 ≤ (1+t^2)*(1+v^2) := by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg v)]
  have hb : 4*(t-v)^2/((1+t^2)*(1+v^2)) ≤ 4*(t-v)^2 := by
    apply (div_le_iff₀ (mul_pos ht hv)).2
    simpa using (mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*(t-v)^2 by positivity))
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_abs]
  norm_num at *
  exact hb

/-- Every unit vector e is the chart point with parameter
e₀/(1 + s·e₁), for a sign s with s·e₁ ≥ 0. -/
theorem pinnedAngularChart_of_unit (e : PlanePoint) (h : ‖e‖ = 1)
    (s : ℝ) (hs : s^2 = 1) (hp : 0 ≤ s * e 1) :
    e = pinnedAngularChart s (e 0 / (1 + s * e 1)) := by
  have hsum : (e 0)^2 + (e 1)^2 = 1 := by
    have hh := EuclideanSpace.norm_eq e
    rw [Fin.sum_univ_two, h] at hh
    have hh' := Real.sq_sqrt (show 0 ≤ ‖e 0‖ ^ 2 + ‖e 1‖ ^ 2 by positivity)
    rw [← hh] at hh'
    simpa [Real.norm_eq_abs, sq_abs, eq_comm] using hh'
  let a := e 0
  let b := s * e 1
  have hsum' : a^2+b^2=1 := by simpa [a,b,mul_pow,hs] using hsum
  have hD : 0 < 1+b := by dsimp [b]; linarith
  have hD' : 0 < 1+(a/(1+b))^2 := by positivity
  have hE : 2*(1+b) = (1+b)^2+a^2 := by nlinarith only [hsum']
  have hF : (1+b)^2-a^2 = b*(2*(1+b)) := by nlinarith only [hsum']
  have hx : a = 2*(a/(1+b))/(1+(a/(1+b))^2) := by
    field_simp
    linear_combination -a*hE
  have hy : b = (1-(a/(1+b))^2)/(1+(a/(1+b))^2) := by
    field_simp
    linear_combination b*(-hE) - hF
  ext j
  fin_cases j
  · simpa [pinnedAngularChart, a, b] using hx
  · have hsy := congrArg (fun z : ℝ => s*z) hy
    simp only [b] at hsy
    rw [← mul_assoc, ← pow_two, hs, one_mul, ← mul_div_assoc] at hsy
    simpa [pinnedAngularChart, a, show (1 : Fin 2) ≠ 0 by decide] using hsy

/-- A point q within δ of a unit vector e has chart parameter
q₀/(1 + |q₁|) within 2δ of the parameter of e, for the sign s with
s·e₁ ≥ 0. -/
theorem pinnedAngularParameter_near (e q : PlanePoint) (he : ‖e‖ = 1)
    (s δ : ℝ) (hs : s^2 = 1) (hpos : 0 ≤ s*e 1)
    (hq : dist q e < δ) :
    |q 0 / (1 + |q 1|) - e 0 / (1 + s*e 1)| < 2*δ := by
  have hs' : |s| = 1 := by
    have h := abs_nonneg s
    nlinarith only [h, hs, sq_abs s]
  have he1 : s*e 1 = |e 1| := by
    rw [← abs_of_nonneg hpos, abs_mul, hs', one_mul]
  rw [he1]
  have ha : |q 0-e 0| < δ := by
    simpa only [Real.dist_eq] using
      (euclidean_coordinate_dist_le q e 0).trans_lt hq
  have hb : |(|q 1|)-(|e 1|)| < δ := by
    have hh : |q 1-e 1| < δ := by
      simpa only [Real.dist_eq] using
        (euclidean_coordinate_dist_le q e 1).trans_lt hq
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hh
  have hac : |e 0| ≤ 1 := by
    have h := euclidean_coordinate_dist_le e 0 0
    simpa [Real.dist_eq, dist_zero_right, he] using h
  let A := 1 + |q 1|
  let B := 1 + |e 1|
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (q 1)]
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg (e 1)]
  have hAB : |B-A| < δ := by
    rw [abs_sub_comm]
    convert hb using 2
    dsimp [A,B]
    ring
  change |q 0 / A - e 0 / B| < _
  have hID : q 0 / A - e 0 / B = (q 0-e 0)/A + e 0*(B-A)/(A*B) := by
    field_simp [show 0 < A by linarith, show 0 < B by linarith]
    ring
  rw [hID]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_div, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A),
    abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ A) (by linarith : 0 ≤ B))]
  have h₁ : |q 0-e 0|/A ≤ |q 0-e 0| := by
    apply (div_le_iff₀ (by linarith : 0 < A)).2
    simpa using mul_le_mul_of_nonneg_left hA (abs_nonneg (q 0-e 0))
  have hprod : 1 ≤ A*B := by simpa using mul_le_mul hA hB (by norm_num) (by linarith : 0 ≤ A)
  have h₂ : |e 0| * |B-A|/(A*B) ≤ |B-A| := by
    apply (div_le_iff₀ (by linarith : 0 < A*B)).2
    exact (mul_le_mul_of_nonneg_right hac (abs_nonneg (B-A))).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hprod (abs_nonneg (B-A)))
  linarith only [ha,hb,hAB,h₁,h₂]

end
end Kolmogorov.PointToSet
