/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWThm27EmptySet

/-!
# Lines of bounded slope in the metric of Orponen–Shmerkin–Wang, Definition 2.6

Orponen–Shmerkin–Wang, arXiv:2209.00348, Definition 2.6 and the discretization in the deduction of
Theorem 2.7. A line whose direction is spanned by `(1, m)` with `|m| ≤ 1` has the slope `m` and the
intercept `b`. In this chart the metric `oswLineDist` is bi-Lipschitz to the parameters `(m, b)`
on the lines with `|b| ≤ 4`, and a point within `δ` of the line is within `2δ` of it in the vertical
direction.

* `OSWChart0`: the direction of the line is spanned by `(1, m)` with `|m| ≤ 1`;
* `OSWChart0.tube_resid`: vertical residual of a point of the closed `δ`-neighbourhood;
* `OSWChart0.oswLineDist_le`: the distance is at most `24` times the parameter distance;
* `OSWChart0.param_le`: the parameter distance is at most `10` times the distance.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-! ### Coordinates of the plane -/

theorem abs_coord_le_norm (v : PlanePoint) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.abs_le_sqrt
  have h : ‖v i‖ ^ 2 ≤ ∑ k, ‖v k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem norm_sq_eq_coord (v : PlanePoint) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_le_abs_add (v : PlanePoint) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), sq_abs (v 0), sq_abs (v 1)]

theorem abs_lin_le {a b x y K R : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ K) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |a * x + b * y| ≤ 2 * K * R := by
  have h1 : |a * x| ≤ K * R := by
    rw [abs_mul]; exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |b * y| ≤ K * R := by
    rw [abs_mul]; exact mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)
  have := abs_add_le (a * x) (b * y)
  linarith

theorem abs_mul_sub_mul_le_of_abs_le {p p' q q' P Q : ℝ} (hq : |q| ≤ Q) (hp' : |p'| ≤ P) :
    |p * q - p' * q'| ≤ |p - p'| * Q + P * |q - q'| := by
  have e : p * q - p' * q' = (p - p') * q + p' * (q - q') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hp' (abs_nonneg _))

/-! ### The entries of the projection onto the span of `(1, m)` -/

/-- The `(0,0)` entry of the orthogonal projection onto the span of `(1, m)`. -/
def oswU (m : ℝ) : ℝ := 1 / (1 + m ^ 2)

/-- The `(0,1)` entry of the orthogonal projection onto the span of `(1, m)`. -/
def oswV (m : ℝ) : ℝ := m / (1 + m ^ 2)

theorem oswU_pos (m : ℝ) : 0 < oswU m := by unfold oswU; positivity

theorem oswU_le_one (m : ℝ) : oswU m ≤ 1 := by
  unfold oswU
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg m]

theorem sq_le_one_of_abs_le {m : ℝ} (hm : |m| ≤ 1) : m ^ 2 ≤ 1 := by
  nlinarith [sq_abs m, abs_nonneg m]

theorem half_le_oswU {m : ℝ} (hm : |m| ≤ 1) : 1 / 2 ≤ oswU m := by
  unfold oswU
  exact one_div_le_one_div_of_le (by positivity) (by linarith [sq_le_one_of_abs_le hm])

theorem abs_oswV_le {m : ℝ} (hm : |m| ≤ 1) : |oswV m| ≤ 1 := by
  unfold oswV
  have h : (0 : ℝ) < 1 + m ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_one h]
  nlinarith [sq_abs m, abs_nonneg m]

theorem abs_oswU_sub_le {m m' : ℝ} (hm : |m| ≤ 1) (hm' : |m'| ≤ 1) :
    |oswU m - oswU m'| ≤ 2 * |m - m'| := by
  have h1 : (0 : ℝ) < 1 + m ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + m' ^ 2 := by positivity
  have e : oswU m - oswU m' = (m' - m) * (m' + m) / ((1 + m ^ 2) * (1 + m' ^ 2)) := by
    unfold oswU
    rw [div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    ring
  have hD : (1 : ℝ) ≤ (1 + m ^ 2) * (1 + m' ^ 2) := by
    nlinarith [sq_nonneg m, sq_nonneg m', mul_nonneg (sq_nonneg m) (sq_nonneg m')]
  have h3 : |m' + m| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2),
    abs_sub_comm m' m]
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (abs_nonneg (m - m')),
    mul_nonneg (sub_nonneg.2 hD) (abs_nonneg (m - m'))]

theorem abs_oswV_sub_le {m m' : ℝ} (hm : |m| ≤ 1) (hm' : |m'| ≤ 1) :
    |oswV m - oswV m'| ≤ 2 * |m - m'| := by
  have h1 : (0 : ℝ) < 1 + m ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + m' ^ 2 := by positivity
  have e : oswV m - oswV m' = (m - m') * (1 - m * m') / ((1 + m ^ 2) * (1 + m' ^ 2)) := by
    unfold oswV
    rw [div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    ring
  have hD : (1 : ℝ) ≤ (1 + m ^ 2) * (1 + m' ^ 2) := by
    nlinarith [sq_nonneg m, sq_nonneg m', mul_nonneg (sq_nonneg m) (sq_nonneg m')]
  have h3 : |1 - m * m'| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul]
    have := (mul_le_of_le_one_left (abs_nonneg m') hm).trans hm'
    linarith
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (abs_nonneg (m - m')),
    mul_nonneg (sub_nonneg.2 hD) (abs_nonneg (m - m'))]

/-- The squared distance between the first columns of two projections onto spans of `(1, m)`. -/
theorem oswU_oswV_sq (m m' : ℝ) :
    (oswU m - oswU m') ^ 2 + (oswV m - oswV m') ^ 2 = (m - m') ^ 2 * (oswU m * oswU m') := by
  have h1 : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + m' ^ 2 : ℝ) ≠ 0 := by positivity
  unfold oswU oswV
  field_simp
  ring

/-! ### The direction vector and the projection -/

/-- The direction vector `(1, m)`. -/
def oswDirVec (m : ℝ) : PlanePoint := !₂[1, m]

@[simp] theorem oswDirVec_zero (m : ℝ) : oswDirVec m 0 = 1 := by simp [oswDirVec]

@[simp] theorem oswDirVec_one (m : ℝ) : oswDirVec m 1 = m := by simp [oswDirVec]

theorem starProjection_dirVec_zero (m : ℝ) (x : PlanePoint) :
    ((ℝ ∙ oswDirVec m).starProjection x) 0 = oswU m * x 0 + oswV m * x 1 := by
  rw [Submodule.starProjection_singleton]
  have h : ‖oswDirVec m‖ ^ 2 = 1 + m ^ 2 := by
    rw [norm_sq_eq_coord]; simp
  rw [h]
  simp [PiLp.inner_apply, Fin.sum_univ_two, oswU, oswV]
  ring

theorem starProjection_dirVec_one (m : ℝ) (x : PlanePoint) :
    ((ℝ ∙ oswDirVec m).starProjection x) 1 = oswV m * x 0 + (1 - oswU m) * x 1 := by
  rw [Submodule.starProjection_singleton]
  have h : ‖oswDirVec m‖ ^ 2 = 1 + m ^ 2 := by
    rw [norm_sq_eq_coord]; simp
  have h1 : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
  rw [h]
  simp [PiLp.inner_apply, Fin.sum_univ_two, oswU, oswV]
  field_simp
  ring

/-- The closed-ball convention of Section 1.6 does not depend on how the direction is presented. -/
theorem starProjection_congr {D D' : Submodule ℝ PlanePoint} (h : D = D') (x : PlanePoint) :
    D.starProjection x = D'.starProjection x := by
  subst h
  rfl

/-- The line of Definition 2.6 has the direction spanned by `(1, m)` with `|m| ≤ 1`. -/
def OSWChart0 (L : OSWAffineLine) (m : ℝ) : Prop :=
  |m| ≤ 1 ∧ L.direction = ℝ ∙ oswDirVec m

/-- The intercept of a line of slope `m`: the vertical offset of its perpendicular foot. -/
def oswIntercept (L : OSWAffineLine) (m : ℝ) : ℝ := L.offset 1 - m * L.offset 0

theorem OSWChart0.proj_zero {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) (x : PlanePoint) :
    (L.direction.starProjection x) 0 = oswU m * x 0 + oswV m * x 1 := by
  rw [starProjection_congr h.2]
  exact starProjection_dirVec_zero m x

theorem OSWChart0.proj_one {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) (x : PlanePoint) :
    (L.direction.starProjection x) 1 = oswV m * x 0 + (1 - oswU m) * x 1 := by
  rw [starProjection_congr h.2]
  exact starProjection_dirVec_one m x

theorem OSWChart0.offset_zero {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) :
    L.offset 0 = -m * L.offset 1 := by
  have hp : L.offset ∈ (ℝ ∙ oswDirVec m)ᗮ := by
    rw [← h.2]; exact L.offset_perp
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hp
  simp [PiLp.inner_apply, Fin.sum_univ_two] at hp
  linarith

theorem OSWChart0.offset_one {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) :
    L.offset 1 = oswIntercept L m * oswU m := by
  have e0 := h.offset_zero
  have h1 : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
  unfold oswIntercept oswU
  rw [e0]
  field_simp
  ring

theorem OSWChart0.offset_zero' {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) :
    L.offset 0 = -(oswV m * oswIntercept L m) := by
  rw [h.offset_zero, h.offset_one]
  unfold oswV oswU
  ring

/-! ### The vertical residual of a point of the neighbourhood -/

theorem OSWChart0.tube_resid {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) {δ : ℝ}
    {x : PlanePoint} (hx : x ∈ oswMetricTube δ L) :
    |x 1 - m * x 0 - oswIntercept L m| ≤ 2 * δ := by
  have hv : ‖(x - L.offset) - L.direction.starProjection (x - L.offset)‖ ≤ δ := hx
  have h1 := abs_coord_le_norm ((x - L.offset) - L.direction.starProjection (x - L.offset)) 1
  have h2 : ((x - L.offset) - L.direction.starProjection (x - L.offset)) 1 =
      oswU m * (x 1 - m * x 0 - oswIntercept L m) := by
    rw [PiLp.sub_apply, h.proj_one]
    simp only [PiLp.sub_apply, oswIntercept, oswU, oswV]
    ring
  rw [h2, abs_mul, abs_of_pos (oswU_pos m)] at h1
  have h3 := abs_nonneg (x 1 - m * x 0 - oswIntercept L m)
  have h4 := mul_le_mul_of_nonneg_right (half_le_oswU h.1) h3
  linarith

theorem OSWChart0.intercept_abs_le {L : OSWAffineLine} {m : ℝ} (h : OSWChart0 L m) {δ : ℝ}
    {x : PlanePoint} (hx : x ∈ oswMetricTube δ L) (hxn : ‖x‖ ≤ 1) (hδ : δ ≤ 1) :
    |oswIntercept L m| ≤ 4 := by
  have hq := h.tube_resid hx
  have h0 := (abs_coord_le_norm x 0).trans hxn
  have h1 := (abs_coord_le_norm x 1).trans hxn
  have hmx : |m * x 0| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h.1).trans h0
  rw [abs_le] at hq h0 h1 hmx ⊢
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hmx1, hmx2⟩ := hmx
  obtain ⟨h11, h12⟩ := h1
  constructor <;> linarith

/-! ### Bi-Lipschitz comparison of the metric and the parameters -/

theorem OSWChart0.oswLineDist_le {L M : OSWAffineLine} {m m' : ℝ} (hL : OSWChart0 L m)
    (hM : OSWChart0 M m') (hb : |oswIntercept L m| ≤ 4) (hb' : |oswIntercept M m'| ≤ 4) :
    oswLineDist L M ≤ 24 * (|m - m'| + |oswIntercept L m - oswIntercept M m'|) := by
  have bu := abs_oswU_sub_le hL.1 hM.1
  have bv := abs_oswV_sub_le hL.1 hM.1
  have hP : ‖L.direction.starProjection - M.direction.starProjection‖ ≤ 8 * |m - m'| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have c0 : ((L.direction.starProjection - M.direction.starProjection) x) 0 =
        (oswU m - oswU m') * x 0 + (oswV m - oswV m') * x 1 := by
      rw [sub_apply, PiLp.sub_apply, hL.proj_zero, hM.proj_zero]; ring
    have c1 : ((L.direction.starProjection - M.direction.starProjection) x) 1 =
        (oswV m - oswV m') * x 0 + (-(oswU m - oswU m')) * x 1 := by
      rw [sub_apply, PiLp.sub_apply, hL.proj_one, hM.proj_one]; ring
    have e0 := abs_lin_le (a := oswU m - oswU m') (b := oswV m - oswV m') bu bv
      (abs_coord_le_norm x 0) (abs_coord_le_norm x 1)
    have e1 := abs_lin_le (a := oswV m - oswV m') (b := -(oswU m - oswU m')) bv
      (by rw [abs_neg]; exact bu) (abs_coord_le_norm x 0) (abs_coord_le_norm x 1)
    refine (norm_le_abs_add _).trans ?_
    rw [c0, c1]
    nlinarith
  have hn := abs_nonneg (m - m')
  have hbm := abs_nonneg (oswIntercept L m - oswIntercept M m')
  have a1 : |L.offset 1 - M.offset 1| ≤ |oswIntercept L m - oswIntercept M m'| * 1 +
      4 * (2 * |m - m'|) := by
    rw [hL.offset_one, hM.offset_one]
    have := abs_mul_sub_mul_le_of_abs_le (p := oswIntercept L m) (p' := oswIntercept M m')
      (q := oswU m) (q' := oswU m') (P := 4) (Q := 1)
      (by rw [abs_of_pos (oswU_pos m)]; exact oswU_le_one m) hb'
    exact this.trans (by linarith)
  have a0 : |L.offset 0 - M.offset 0| ≤ 2 * |m - m'| * 4 +
      1 * |oswIntercept L m - oswIntercept M m'| := by
    rw [hL.offset_zero', hM.offset_zero']
    have := abs_mul_sub_mul_le_of_abs_le (p := oswV m) (p' := oswV m') (q := oswIntercept L m)
      (q' := oswIntercept M m') (P := 1) (Q := 4) hb (abs_oswV_le hM.1)
    have e : -(oswV m * oswIntercept L m) - -(oswV m' * oswIntercept M m') =
        -(oswV m * oswIntercept L m - oswV m' * oswIntercept M m') := by ring
    rw [e, abs_neg]
    refine this.trans ?_
    linarith
  have ha : ‖L.offset - M.offset‖ ≤ |L.offset 0 - M.offset 0| + |L.offset 1 - M.offset 1| := by
    exact (norm_le_abs_add _).trans (le_of_eq (by simp only [PiLp.sub_apply]))
  unfold oswLineDist
  linarith

theorem OSWChart0.param_le {L M : OSWAffineLine} {m m' : ℝ} (hL : OSWChart0 L m)
    (hM : OSWChart0 M m') (hb' : |oswIntercept M m'| ≤ 4) :
    |m - m'| + |oswIntercept L m - oswIntercept M m'| ≤ 10 * oswLineDist L M := by
  have hA : |m - m'| ≤ 2 * ‖L.direction.starProjection - M.direction.starProjection‖ := by
    set b0 : PlanePoint := !₂[1, 0] with hb0def
    have hb0 : ‖b0‖ = 1 := by
      have : ‖b0‖ ^ 2 = 1 := by rw [norm_sq_eq_coord]; simp [hb0def]
      nlinarith [norm_nonneg b0]
    have key := ContinuousLinearMap.le_opNorm
      (L.direction.starProjection - M.direction.starProjection) b0
    rw [hb0, mul_one] at key
    have c0 : ((L.direction.starProjection - M.direction.starProjection) b0) 0 =
        oswU m - oswU m' := by
      rw [sub_apply, PiLp.sub_apply, hL.proj_zero, hM.proj_zero]
      simp [hb0def]
    have c1 : ((L.direction.starProjection - M.direction.starProjection) b0) 1 =
        oswV m - oswV m' := by
      rw [sub_apply, PiLp.sub_apply, hL.proj_one, hM.proj_one]
      simp [hb0def]
    have hsq : ‖(L.direction.starProjection - M.direction.starProjection) b0‖ ^ 2 =
        (m - m') ^ 2 * (oswU m * oswU m') := by
      rw [norm_sq_eq_coord, c0, c1]
      exact oswU_oswV_sq m m'
    have hUU : 1 / 4 ≤ oswU m * oswU m' := by
      have := half_le_oswU hL.1
      have := half_le_oswU hM.1
      nlinarith
    by_contra hlt
    have hlt := not_le.mp hlt
    have hn := norm_nonneg ((L.direction.starProjection - M.direction.starProjection) b0)
    have hlt' : ‖(L.direction.starProjection - M.direction.starProjection) b0‖ < |m - m'| / 2 := by
      linarith
    have hsq' := mul_self_lt_mul_self hn hlt'
    nlinarith [sq_abs (m - m'), mul_nonneg (sq_nonneg (m - m')) (sub_nonneg.2 hUU)]
  have hd0 := abs_coord_le_norm (L.offset - M.offset) 0
  have hd1 := abs_coord_le_norm (L.offset - M.offset) 1
  simp only [PiLp.sub_apply] at hd0 hd1
  have hV' := abs_oswV_le hM.1
  have ha0' : |M.offset 0| ≤ 4 := by
    rw [hM.offset_zero', abs_neg, abs_mul]
    have := mul_le_mul hV' hb' (abs_nonneg _) zero_le_one
    linarith
  have hbb : |oswIntercept L m - oswIntercept M m'| ≤
      2 * ‖L.offset - M.offset‖ + 4 * |m - m'| := by
    have e : oswIntercept L m - oswIntercept M m' = (L.offset 1 - M.offset 1) -
        m * (L.offset 0 - M.offset 0) - (m - m') * M.offset 0 := by
      unfold oswIntercept; ring
    rw [e]
    have t1 : |m * (L.offset 0 - M.offset 0)| ≤ ‖L.offset - M.offset‖ := by
      rw [abs_mul]
      calc |m| * |L.offset 0 - M.offset 0| ≤ 1 * ‖L.offset - M.offset‖ :=
            mul_le_mul hL.1 hd0 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have t2 : |(m - m') * M.offset 0| ≤ 4 * |m - m'| := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left ha0' (abs_nonneg (m - m'))
      linarith
    have t1' := abs_le.mp t1
    have t2' := abs_le.mp t2
    have d1' := abs_le.mp hd1
    rw [abs_le]
    constructor <;> linarith [t1'.1, t1'.2, t2'.1, t2'.2, d1'.1, d1'.2]
  have hn := norm_nonneg (L.offset - M.offset)
  unfold oswLineDist
  linarith

end

end Kolmogorov.PointToSet
