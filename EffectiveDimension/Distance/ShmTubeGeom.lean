/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWCoordinateSwap
import EffectiveDimension.Distance.Frostman
import Mathlib.Tactic.LinearCombination

/-! # Planar tube geometry for Shmerkin's Appendix B

Shmerkin, arXiv:2003.01636v2, Appendix B, in the plane (`k = 1`, `d = 2`): the geometry behind Lemma B.3 and
Proposition B.2. A tube is `pinLineTube p e w`, the open `w`-neighbourhood of the line through `p` with unit
direction `e`. Membership is a bound on the planar cross product; two tubes making cross product `c > 0` meet
inside `2⌈4/c⌉ + 1` balls of radius `3w`; and a point of one tube that is close to a point of another tube is
close to the axis of the second tube, up to `D |cross e f|`. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- The planar cross product `u₀v₁ − u₁v₀`. -/
def planeCross (u v : PlanePoint) : ℝ := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- The planar dot product in coordinates. -/
def planeInner (u v : PlanePoint) : ℝ := u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1

theorem plane_norm_sq (u : PlanePoint) : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem unit_coord_sq {e : PlanePoint} (he : ‖e‖ = 1) : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 1 := by
  rw [← plane_norm_sq, he, one_pow]

/-- Lagrange's identity in the plane. -/
theorem planeInner_sq_add_planeCross_sq (u v : PlanePoint) :
    planeInner u v ^ 2 + planeCross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [plane_norm_sq, plane_norm_sq, planeInner, planeCross]
  ring

theorem abs_planeCross_le (u v : PlanePoint) : |planeCross u v| ≤ ‖u‖ * ‖v‖ := by
  have h := planeInner_sq_add_planeCross_sq u v
  have h2 : |planeCross u v| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow]; nlinarith [sq_nonneg (planeInner u v)]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h2

theorem abs_planeInner_le (u v : PlanePoint) : |planeInner u v| ≤ ‖u‖ * ‖v‖ := by
  have h := planeInner_sq_add_planeCross_sq u v
  have h2 : |planeInner u v| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow]; nlinarith [sq_nonneg (planeCross u v)]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h2

theorem planeCross_sub_left (a b g : PlanePoint) :
    planeCross (a - b) g = planeCross a g - planeCross b g := by
  simp only [planeCross, PiLp.sub_apply]; ring

theorem planeCross_comm_abs (u v : PlanePoint) : |planeCross u v| = |planeCross v u| := by
  rw [show planeCross u v = -planeCross v u by simp only [planeCross]; ring, abs_neg]

/-- Decomposition of a cross product along a unit vector `e`. -/
theorem planeCross_decomp {e : PlanePoint} (he : ‖e‖ = 1) (v g : PlanePoint) :
    planeCross v g = planeInner v e * planeCross e g + planeCross v e * planeInner e g := by
  have h := unit_coord_sq he
  simp only [planeCross, planeInner]
  linear_combination (-(v.ofLp 0 * g.ofLp 1 - v.ofLp 1 * g.ofLp 0)) * h

/-- Distance from `v` to a point `t e` of the line spanned by a unit vector. -/
theorem norm_sub_smul_sq {e : PlanePoint} (he : ‖e‖ = 1) (v : PlanePoint) (t : ℝ) :
    ‖v - t • e‖ ^ 2 = (planeInner v e - t) ^ 2 + planeCross v e ^ 2 := by
  have h := unit_coord_sq he
  rw [plane_norm_sq]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planeInner, planeCross]
  linear_combination (t ^ 2 - (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)) * h

theorem abs_planeCross_le_dist {e : PlanePoint} (he : ‖e‖ = 1) (x y : PlanePoint) (t : ℝ) :
    |planeCross (y - x) e| ≤ dist y (x + t • e) := by
  have h := norm_sub_smul_sq he (y - x) t
  rw [show y - x - t • e = y - (x + t • e) by abel, ← dist_eq_norm] at h
  have h2 : |planeCross (y - x) e| ^ 2 ≤ dist y (x + t • e) ^ 2 := by
    rw [sq_abs, h]; nlinarith [sq_nonneg (planeInner (y - x) e - t)]
  exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).1 h2

/-- Membership in a tube is a bound on the cross product with the direction. -/
theorem mem_pinLineTube_iff {e : PlanePoint} (he : ‖e‖ = 1) (x y : PlanePoint) (r : ℝ) :
    y ∈ pinLineTube x e r ↔ |planeCross (y - x) e| < r := by
  constructor
  · rintro ⟨t, ht⟩
    exact (abs_planeCross_le_dist he x y t).trans_lt ht
  · intro hy
    refine ⟨planeInner (y - x) e, ?_⟩
    have h := norm_sub_smul_sq he (y - x) (planeInner (y - x) e)
    rw [show y - x - planeInner (y - x) e • e = y - (x + planeInner (y - x) e • e) by abel,
      ← dist_eq_norm, sub_self] at h
    have h' : dist y (x + planeInner (y - x) e • e) ^ 2 = |planeCross (y - x) e| ^ 2 := by
      rw [h, sq_abs]; ring
    rw [(sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 h']
    exact hy

theorem self_mem_pinLineTube (x e : PlanePoint) {r : ℝ} (hr : 0 < r) : x ∈ pinLineTube x e r :=
  ⟨0, by simpa using hr⟩

theorem pinLineTube_mono (x e : PlanePoint) {r r' : ℝ} (h : r ≤ r') :
    pinLineTube x e r ⊆ pinLineTube x e r' := by
  rintro y ⟨t, ht⟩
  exact ⟨t, ht.trans_le h⟩

/-- Transfer of a cross-product bound along a nearby pair of points. With `p = x`, `q = x` this reads: a point
of a tube through `x` in direction `e`, within `D` of `x`, is within `D |cross e f|` (plus the width) of the line
through `x` in direction `f`. -/
theorem abs_planeCross_transfer {e f : PlanePoint} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (p q x z : PlanePoint) {D : ℝ} (hzx : ‖z - x‖ ≤ D) :
    |planeCross (z - q) f| ≤ |planeCross (x - q) f| + D * |planeCross e f| +
      |planeCross (z - p) e| + |planeCross (x - p) e| := by
  have h1 : planeCross (z - q) f = planeCross (x - q) f + planeCross (z - x) f := by
    simp only [planeCross, PiLp.sub_apply]; ring
  have h2 := planeCross_decomp he (z - x) f
  have h3 : planeCross (z - x) e = planeCross (z - p) e - planeCross (x - p) e := by
    simp only [planeCross, PiLp.sub_apply]; ring
  have hd : |planeInner (z - x) e| ≤ D := by
    have := abs_planeInner_le (z - x) e
    rw [he, mul_one] at this
    exact this.trans hzx
  have hef : |planeInner e f| ≤ 1 := by
    have := abs_planeInner_le e f
    rwa [he, hf, mul_one] at this
  rw [h1, h2, h3]
  have hc : 0 ≤ |planeCross e f| := abs_nonneg _
  calc
    _ ≤ |planeCross (x - q) f| + (|planeInner (z - x) e| * |planeCross e f| +
          (|planeCross (z - p) e| + |planeCross (x - p) e|) * 1) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
      rw [abs_mul, abs_mul]
      exact add_le_add le_rfl (mul_le_mul (abs_sub _ _) hef (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hd hc]

/-- Two `w`-tubes with cross product `c > 0` meet inside `2⌈4/c⌉ + 1` balls of radius `3w` centred on the
axis direction of the first tube. -/
theorem pinLineTube_inter_subset_balls {e f : PlanePoint} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {p q z₀ : PlanePoint} {w : ℝ} (hw : 0 < w) (hc : 0 < |planeCross e f|)
    (hz₀ : z₀ ∈ pinLineTube p e w ∩ pinLineTube q f w) :
    pinLineTube p e w ∩ pinLineTube q f w ⊆
      ⋃ k ∈ Finset.Icc (-(⌈4 / |planeCross e f|⌉₊ : ℤ)) ⌈4 / |planeCross e f|⌉₊,
        ball (z₀ + ((k : ℝ) * w) • e) (3 * w) := by
  rintro z ⟨hze, hzf⟩
  rw [mem_pinLineTube_iff he] at hze
  rw [mem_pinLineTube_iff hf] at hzf
  have h0e := (mem_pinLineTube_iff he _ _ _).1 hz₀.1
  have h0f := (mem_pinLineTube_iff hf _ _ _).1 hz₀.2
  set c := |planeCross e f| with hcdef
  set v := z - z₀
  have hve : |planeCross v e| < 2 * w := by
    have : planeCross v e = planeCross (z - p) e - planeCross (z₀ - p) e := by
      simp only [v, planeCross, PiLp.sub_apply]; ring
    rw [this]; linarith [abs_sub (planeCross (z - p) e) (planeCross (z₀ - p) e)]
  have hvf : |planeCross v f| < 2 * w := by
    have : planeCross v f = planeCross (z - q) f - planeCross (z₀ - q) f := by
      simp only [v, planeCross, PiLp.sub_apply]; ring
    rw [this]; linarith [abs_sub (planeCross (z - q) f) (planeCross (z₀ - q) f)]
  have hef : |planeInner e f| ≤ 1 := by
    have := abs_planeInner_le e f
    rwa [he, hf, mul_one] at this
  have hdec := planeCross_decomp he v f
  have hdc : |planeInner v e| * c < 4 * w := by
    have : planeInner v e * planeCross e f = planeCross v f - planeCross v e * planeInner e f := by
      rw [hdec]; ring
    have habs := congrArg abs this
    rw [abs_mul] at habs
    rw [hcdef, habs]
    have : |planeCross v e * planeInner e f| ≤ |planeCross v e| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hef
    linarith [abs_sub (planeCross v f) (planeCross v e * planeInner e f)]
  set a := planeInner v e / w
  have ha : |a| < 4 / c := by
    rw [abs_div, abs_of_pos hw, div_lt_div_iff₀ hw hc]
    linarith
  set K : ℕ := ⌈4 / c⌉₊
  have hK : 4 / c ≤ (K : ℝ) := Nat.le_ceil _
  set k : ℤ := round a
  have hka : |a - k| ≤ 1 / 2 := abs_sub_round a
  have hk : |(k : ℝ)| < K + 1 := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) a
    rw [abs_sub_comm] at hka
    linarith [abs_sub_comm (k : ℝ) a]
  have hkK : -(K : ℤ) ≤ k ∧ k ≤ K := by
    rw [abs_lt] at hk
    have h1 : -(K : ℤ) - 1 < k := by
      have : ((-(K : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [hk.1]
      exact_mod_cast this
    have h2 : k < (K : ℤ) + 1 := by
      have : (k : ℝ) < (((K : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith [hk.2]
      exact_mod_cast this
    constructor <;> omega
  refine mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 hkK, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hsq := norm_sub_smul_sq he v ((k : ℝ) * w)
  rw [show z - (z₀ + ((k : ℝ) * w) • e) = v - ((k : ℝ) * w) • e by simp only [v]; abel]
  have hd : |planeInner v e - k * w| ≤ w / 2 := by
    have : planeInner v e - k * w = (a - k) * w := by
      simp only [a]; field_simp
    rw [this, abs_mul, abs_of_pos hw]
    nlinarith
  have h1 : (planeInner v e - k * w) ^ 2 ≤ (w / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h2 : planeCross v e ^ 2 < (2 * w) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hve (abs_nonneg _) two_ne_zero
  have h3 : ‖v - ((k : ℝ) * w) • e‖ ^ 2 < (3 * w) ^ 2 := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- A Frostman bound controls the mass of the intersection of two `w`-tubes with cross product `c > 0`. -/
theorem measure_pinLineTube_inter_le {μ : Measure PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hμ : FrostmanBallBound μ α C) {e f : PlanePoint} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (p q : PlanePoint) {w : ℝ} (hw : 0 < w) (hc : 0 < |planeCross e f|) :
    μ (pinLineTube p e w ∩ pinLineTube q f w) ≤
      ENNReal.ofReal ((8 / |planeCross e f| + 3) * (C * (3 * w) ^ (α : ℝ))) := by
  rcases (pinLineTube p e w ∩ pinLineTube q f w).eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
  · rw [h, measure_empty]; exact bot_le
  set c := |planeCross e f|
  set K : ℕ := ⌈4 / c⌉₊
  have hB : 0 ≤ C * (3 * w) ^ (α : ℝ) :=
    mul_nonneg hμ.constant_pos.le (Real.rpow_nonneg (by positivity) _)
  refine (measure_mono (pinLineTube_inter_subset_balls he hf hw hc hz₀)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) K, ENNReal.ofReal (C * (3 * w) ^ (α : ℝ)) :=
      Finset.sum_le_sum fun k _ => hμ.bound _ _ (by positivity)
    _ = ENNReal.ofReal ((2 * K + 1 : ℕ) * (C * (3 * w) ^ (α : ℝ))) := by
      have hcard : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg (2 * K + 1)), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ hB
      have hK : (K : ℝ) < 4 / c + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast
      have : 8 / c = 2 * (4 / c) := by ring
      linarith

/-- Tubes are measurable sets. -/
theorem measurableSet_pinLineTube' (x e : PlanePoint) (r : ℝ) : MeasurableSet (pinLineTube x e r) :=
  measurableSet_pinLineTube x e r

end Kolmogorov.PointToSet
