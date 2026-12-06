/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Intersection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The quotient-difference estimate for two intersecting lines

Lutz–Stull, "Bounding the dimension of points on a line" (arXiv:1612.00143),
Appendix A, Observation A.5, in the form printed there.

Two lines `y = a₁x + a₂` and `y = b₁x + b₂` meet at the abscissa `x`, and their
parameter points `a, b ∈ ℝ²` are at distance `2^(-t)`. If `p` and `q` are within
`2^(-r)` of `a` and `b`, then the quotient `(p₂ − q₂)/(p₁ − q₁)` differs from
`(a₂ − b₂)/(a₁ − b₁)` by less than `2^(4 + 2|x| + t − r)`, as soon as
`r ≥ t + |x| + 2`.
-/

namespace Kolmogorov.PointToSet

private theorem quotientEstimate_eta (z : PlanePoint) :
    lineParameters (z 0) (z 1) = z := by
  apply WithLp.ofLp_injective
  funext j
  fin_cases j
  · exact lineParameters_zero _ _
  · exact lineParameters_one _ _

private theorem quotientEstimate_coord_le_dist (p q : PlanePoint) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (p - q) i)

/-- `1 + y ≤ (7/5) · 2^y` for `y ≥ 0`. -/
private theorem quotientEstimate_one_add_le (y : ℝ) (hy : 0 ≤ y) :
    1 + y ≤ 7 / 5 * (2 : ℝ) ^ y := by
  have hL : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hz : 0 ≤ Real.log 2 * y := mul_nonneg (Real.log_pos (by norm_num)).le hy
  have hq := Real.quadratic_le_exp_of_nonneg hz
  have hrw : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) :=
    Real.rpow_def_of_pos (by norm_num) y
  have h1 : 69 / 100 * y ≤ Real.log 2 * y := mul_le_mul_of_nonneg_right hL.le hy
  have h2 : (69 / 100 * y) ^ 2 ≤ (Real.log 2 * y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [hrw]
  nlinarith [sq_nonneg (y - 1 / 20)]

/-- The numerical core of Observation A.5. Here `d` is the distance of the two
parameter points, `D` the difference of the first coordinates, `s = 2^|x|` and
`ε = 2^(-r)`. -/
private theorem quotientEstimate_arith
    (x d D s ε : ℝ) (hd : 0 < d) (hD : 0 < D) (hs : 0 < s) (hε : 0 < ε)
    (hw : 1 + |x| ≤ 7 / 5 * s) (hdD : d ≤ D * (1 + |x|))
    (hεd : ε * (4 * s) ≤ d) :
    2 * ε < D ∧
      2 * ε * (1 + |x|) / (D - 2 * ε) < 16 * s ^ 2 * ε / d := by
  have hw0 : 0 ≤ 1 + |x| := by positivity
  have h0 : ε * (4 * s) ≤ D * (7 / 5 * s) :=
    hεd.trans (hdD.trans (mul_le_mul_of_nonneg_left hw hD.le))
  have h1 : 4 * ε ≤ 7 / 5 * D := by
    refine le_of_mul_le_mul_right ?_ hs
    nlinarith [h0]
  have h3 : 3 / 10 * D ≤ D - 2 * ε := by linarith
  have hgap : 2 * ε < D := by linarith
  refine ⟨hgap, ?_⟩
  have hpos : 0 < D - 2 * ε := by linarith
  rw [div_lt_div_iff₀ hpos hd]
  have e1 : 2 * ε * (1 + |x|) * d ≤ 2 * ε * (1 + |x|) * (D * (1 + |x|)) :=
    mul_le_mul_of_nonneg_left hdD (by positivity)
  have e2 : (1 + |x|) * (1 + |x|) ≤ 49 / 25 * s ^ 2 := by
    have := mul_self_le_mul_self hw0 hw
    nlinarith [this]
  have e4 : 2 * ε * D * ((1 + |x|) * (1 + |x|)) ≤
      2 * ε * D * (49 / 25 * s ^ 2) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have e5 : 16 * s ^ 2 * ε * (3 / 10 * D) ≤ 16 * s ^ 2 * ε * (D - 2 * ε) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e6 : 0 < ε * D * s ^ 2 := by positivity
  nlinarith [e1, e4, e5, e6]

/-- Lutz–Stull, arXiv:1612.00143, Appendix A, Observation A.5, as printed.
The points `a, b, p, q` lie in the plane; `p` and `q` are within `2^(-r)` of
`a` and `b`; the lines with parameters `a` and `b` meet at the abscissa `x`;
and `t = -log ‖a - b‖`. For `r ≥ t + |x| + 2` the quotient
`(p₂ - q₂)/(p₁ - q₁)` is within `2^(4 + 2|x| + t - r)` of
`(a₂ - b₂)/(a₁ - b₁)`. The case `a = b` is excluded, since then `t` is
infinite and the hypothesis `r ≥ t + |x| + 2` cannot hold. The precision `r`
is allowed to be any real number. -/
theorem lutzStull1612_observationA5
    (x : ℝ) (a b p q : PlanePoint) (r t : ℝ)
    (hp : dist p a < (2 : ℝ) ^ (-r))
    (hq : dist q b < (2 : ℝ) ^ (-r))
    (hline : a 0 * x + a 1 = b 0 * x + b 1)
    (hne : a ≠ b)
    (ht : t = -Real.logb 2 (dist a b))
    (hr : t + |x| + 2 ≤ r) :
    |(p 1 - q 1) / (p 0 - q 0) - (a 1 - b 1) / (a 0 - b 0)| <
      (2 : ℝ) ^ (4 + 2 * |x| + t - r) := by
  have hne' : (a 0, a 1) ≠ (b 0, b 1) := by
    intro h
    apply hne
    have h0 : a 0 = b 0 := congrArg Prod.fst h
    have h1 : a 1 = b 1 := congrArg Prod.snd h
    calc a = lineParameters (a 0) (a 1) := (quotientEstimate_eta a).symm
      _ = lineParameters (b 0) (b 1) := by rw [h0, h1]
      _ = b := quotientEstimate_eta b
  obtain ⟨hba, hx, hD⟩ :=
    line_intersection_geometry (b 0) (b 1) (a 0) (a 1) x hline hne'
  rw [quotientEstimate_eta b, quotientEstimate_eta a, dist_comm] at hD
  have hdpos : 0 < dist a b := dist_pos.mpr hne
  have hDpos : 0 < |b 0 - a 0| := abs_pos.mpr (sub_ne_zero.mpr hba)
  have hσpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hσle : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, abs_nonneg x]
  have hdD : dist a b ≤ |b 0 - a 0| * (1 + |x|) := by
    have h : dist a b = |b 0 - a 0| * Real.sqrt (1 + x ^ 2) := by
      rw [hD]
      field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_left hσle (abs_nonneg _)
  have hdt : (2 : ℝ) ^ (-t) = dist a b := by
    have : -t = Real.logb 2 (dist a b) := by rw [ht]; ring
    rw [this, Real.rpow_logb (by norm_num) (by norm_num) hdpos]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hεpos : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos h2 _
  have hspos : 0 < (2 : ℝ) ^ |x| := Real.rpow_pos_of_pos h2 _
  have hw := quotientEstimate_one_add_le |x| (abs_nonneg x)
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [Real.rpow_two]; norm_num
  have hεd : (2 : ℝ) ^ (-r) * (4 * (2 : ℝ) ^ |x|) ≤ dist a b := by
    have hrpow : (2 : ℝ) ^ (-r + |x| + 2) =
        (2 : ℝ) ^ (-r) * (2 : ℝ) ^ |x| * 4 := by
      rw [Real.rpow_add h2, Real.rpow_add h2, h4]
    have hle : (2 : ℝ) ^ (-r + |x| + 2) ≤ (2 : ℝ) ^ (-t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [hdt, hrpow] at hle
    linarith
  obtain ⟨hgap, hbound⟩ := quotientEstimate_arith x (dist a b) |b 0 - a 0|
    ((2 : ℝ) ^ |x|) ((2 : ℝ) ^ (-r)) hdpos hDpos hspos hεpos hw hdD hεd
  have hpa : ∀ i : Fin 2, |p i - a i| ≤ (2 : ℝ) ^ (-r) := fun (i : Fin 2) =>
    (quotientEstimate_coord_le_dist p a i).trans hp.le
  have hqb : ∀ i : Fin 2, |q i - b i| ≤ (2 : ℝ) ^ (-r) := fun (i : Fin 2) =>
    (quotientEstimate_coord_le_dist q b i).trans hq.le
  have hpert := lineIntersection_perturbation_separated (b 0) (b 1) (a 0) (a 1) x
    (q 0) (q 1) (p 0) (p 1) ((2 : ℝ) ^ (-r)) hline (hqb 0) (hqb 1) (hpa 0) (hpa 1)
    hgap
  have hexpr : (p 1 - q 1) / (p 0 - q 0) - (a 1 - b 1) / (a 0 - b 0) =
      -((p 1 - q 1) / (q 0 - p 0) - x) := by
    rw [hx, show p 0 - q 0 = -(q 0 - p 0) by ring,
      show a 0 - b 0 = -(b 0 - a 0) by ring, div_neg, div_neg]
    ring
  have hRHS : (2 : ℝ) ^ (4 + 2 * |x| + t - r) =
      16 * ((2 : ℝ) ^ |x|) ^ 2 * (2 : ℝ) ^ (-r) / dist a b := by
    have e : 4 + 2 * |x| + t - r = 4 + |x| + |x| + t + (-r) := by ring
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h2t : (2 : ℝ) ^ t = (dist a b)⁻¹ := by
      rw [← hdt, Real.rpow_neg h2.le, inv_inv]
    rw [e, Real.rpow_add h2, Real.rpow_add h2, Real.rpow_add h2,
      Real.rpow_add h2, h16, h2t, div_eq_mul_inv]
    ring
  rw [hexpr, abs_neg, hRHS]
  exact lt_of_le_of_lt hpert hbound

end Kolmogorov.PointToSet
