/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWLineSlopeChart
import EffectiveDimension.Geometry.OSWThm27

/-!
# Dyadic cells of points of the unit ball

Orponen–Shmerkin–Wang, arXiv:2209.00348, deduction of Theorem 2.7. The affine map `x ↦ (x + 2) / 4`
sends the closed unit ball into `[1/4, 3/4]²`. The cell of a point at level `N` is the integer square
of side `2^{-N}` containing its image. Two points whose cells have the same level-`m` ancestor are
within `8 · 2^{-m}` of each other, and the points of a ball of radius `δ ≤ 512 · 2^{-N}` meet at
most `513²` cells.

* `oswPtCell`: the cell of a point;
* `oswPtCell_unit`: the cell of a point of the ball is a unit cell;
* `oswPtCell_dist_le`: points with a common ancestor are close;
* `oswPtCell_sep`: points of a small ball have nearby cells.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- The level-`N` cell of a point after the normalization `x ↦ (x + 2) / 4`. -/
def oswPtCell (N : ℕ) (x : PlanePoint) : ℤ × ℤ :=
  (⌊(x 0 + 2) / 4 * 2 ^ N⌋, ⌊(x 1 + 2) / 4 * 2 ^ N⌋)

theorem abs_sub_lt_of_abs_floor_sub_le {a b : ℝ} {k : ℤ} (h : |⌊a⌋ - ⌊b⌋| ≤ k) :
    |a - b| < k + 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have hk : ((|⌊a⌋ - ⌊b⌋| : ℤ) : ℝ) ≤ k := Int.cast_le.mpr h
  rw [Int.cast_abs, Int.cast_sub, abs_le] at hk
  rw [abs_lt]
  constructor <;> linarith [hk.1, hk.2]

theorem abs_floor_sub_floor_le_of_abs_le {a b : ℝ} {B : ℕ} (h : |a - b| ≤ B) : |⌊a⌋ - ⌊b⌋| ≤ (B : ℤ) := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  rw [abs_le] at h
  have u1 : ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < B + 1 := by push_cast; linarith [h.2]
  have u2 : -((B : ℝ) + 1) < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith [h.1]
  have v1 : ⌊a⌋ - ⌊b⌋ < (B : ℤ) + 1 := by exact_mod_cast u1
  have v2 : -((B : ℤ) + 1) < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast u2
  rw [abs_le]
  constructor <;> omega

theorem abs_le_side_of_mul_le {N m : ℕ} (hm : m ≤ N) {u c : ℝ}
    (h : |u| * 2 ^ N ≤ 2 ^ (N - m) * c) : |u| ≤ c * FrostmanDyadic.side m := by
  have hW : (2 : ℝ) ^ N = 2 ^ (N - m) * 2 ^ m := by
    rw [← pow_add]; congr 1; omega
  have hK : (0 : ℝ) < 2 ^ (N - m) := by positivity
  have h' : 2 ^ (N - m) * (|u| * 2 ^ m) ≤ 2 ^ (N - m) * c := by
    rw [hW] at h; linarith
  have h2 : |u| * 2 ^ m ≤ c := le_of_mul_le_mul_left h' hK
  calc |u| = |u| * (2 ^ m * FrostmanDyadic.side m) := by
        rw [mul_comm ((2 : ℝ) ^ m), osSide_mul_two_pow, mul_one]
    _ = (|u| * 2 ^ m) * FrostmanDyadic.side m := by ring
    _ ≤ c * FrostmanDyadic.side m :=
        mul_le_mul_of_nonneg_right h2 (FrostmanDyadic.side_pos m).le

/-- Integer pairs that are pairwise within `B` in each coordinate number at most `(2B+1)²`. -/
theorem card_le_of_close_box {G : Finset (ℤ × ℤ)} {B : ℕ}
    (h : ∀ i ∈ G, ∀ j ∈ G, |i.1 - j.1| ≤ (B : ℤ) ∧ |i.2 - j.2| ≤ (B : ℤ)) :
    G.card ≤ (2 * B + 1) ^ 2 := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hsub : G ⊆ Finset.Icc (i0.1 - B) (i0.1 + B) ×ˢ Finset.Icc (i0.2 - B) (i0.2 + B) := by
    intro j hj
    obtain ⟨h1, h2⟩ := h j hj i0 hi0
    rw [abs_le] at h1 h2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
      Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have e1 : (i0.1 + B + 1 - (i0.1 - B)).toNat = 2 * B + 1 := by omega
  have e2 : (i0.2 + B + 1 - (i0.2 - B)).toNat = 2 * B + 1 := by omega
  rw [e1, e2]
  exact le_of_eq (by ring)

theorem oswPtCell_unit {N : ℕ} {x : PlanePoint} (hx : ‖x‖ ≤ 1) :
    OSUnitCell N (oswPtCell N x) := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have h0 := abs_le.mp ((abs_coord_le_norm x 0).trans hx)
  have h1 := abs_le.mp ((abs_coord_le_norm x 1).trans hx)
  have q0 : 0 ≤ (x 0 + 2) / 4 := div_nonneg (by linarith) (by norm_num)
  have q1 : 0 ≤ (x 1 + 2) / 4 := div_nonneg (by linarith) (by norm_num)
  have r0 : (x 0 + 2) / 4 < 1 := by linarith
  have r1 : (x 1 + 2) / 4 < 1 := by linarith
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg q0 hW.le), ?_, Int.floor_nonneg.mpr (mul_nonneg q1 hW.le), ?_⟩
  · refine Int.floor_lt.mpr ?_
    push_cast
    exact mul_lt_of_lt_one_left hW r0
  · refine Int.floor_lt.mpr ?_
    push_cast
    exact mul_lt_of_lt_one_left hW r1

/-- Points whose cells have the same level-`m` ancestor are within `8 · 2^{-m}`. -/
theorem oswPtCell_dist_le {N m : ℕ} (hm : m ≤ N) {x y : PlanePoint}
    (h : osAnc m N (oswPtCell N x) = osAnc m N (oswPtCell N y)) :
    dist x y ≤ 8 * FrostmanDyadic.side m := by
  rw [osAnc_eq, osAnc_eq] at h
  have hK : (0 : ℤ) < 2 ^ (N - m) := by positivity
  have key : ∀ (u v : ℝ), ⌊(u + 2) / 4 * 2 ^ N⌋ / 2 ^ (N - m) = ⌊(v + 2) / 4 * 2 ^ N⌋ / 2 ^ (N - m) →
      |u - v| ≤ 4 * FrostmanDyadic.side m := by
    intro u v huv
    have c := abs_sub_lt_of_ediv_eq hK huv
    have c' : |⌊(u + 2) / 4 * 2 ^ N⌋ - ⌊(v + 2) / 4 * 2 ^ N⌋| ≤ 2 ^ (N - m) - 1 :=
      Int.le_sub_one_of_lt c
    have c'' := abs_sub_lt_of_abs_floor_sub_le c'
    push_cast at c''
    have e : (u + 2) / 4 * 2 ^ N - (v + 2) / 4 * 2 ^ N = (u - v) / 4 * 2 ^ N := by ring
    rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)] at c''
    have c3 : |u - v| * 2 ^ N ≤ 2 ^ (N - m) * 4 := by
      have : |u - v| / |4| * 2 ^ N < 2 ^ (N - m) := by linarith
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
      have e2 : |u - v| / 4 * 2 ^ N = |u - v| * 2 ^ N / 4 := by ring
      linarith
    exact abs_le_side_of_mul_le hm c3
  have d0 := key (x 0) (y 0) (congrArg Prod.fst h)
  have d1 := key (x 1) (y 1) (congrArg Prod.snd h)
  rw [dist_eq_norm]
  refine (norm_le_abs_add _).trans ?_
  simp only [PiLp.sub_apply]
  linarith

/-- The points of a ball of radius `δ`, `δ · 2^N ≤ 512`, have cells within `256` of each other. -/
theorem oswPtCell_sep {N : ℕ} {δ : ℝ} (hδ : δ * 2 ^ N ≤ 512) {z x y : PlanePoint}
    (hx : dist z x ≤ δ) (hy : dist z y ≤ δ) :
    |(oswPtCell N x).1 - (oswPtCell N y).1| ≤ 256 ∧ |(oswPtCell N x).2 - (oswPtCell N y).2| ≤ 256 := by
  have hW : (0 : ℝ) < 2 ^ N := by positivity
  have hxy : ‖x - y‖ ≤ 2 * δ := by
    have := dist_triangle_left x y z
    rw [dist_eq_norm] at this
    linarith
  have key : ∀ i : Fin 2, |((x i + 2) / 4 * 2 ^ N) - ((y i + 2) / 4 * 2 ^ N)| ≤ ((256 : ℕ) : ℝ) := by
    intro i
    have e : (x i + 2) / 4 * 2 ^ N - (y i + 2) / 4 * 2 ^ N = (x i - y i) / 4 * 2 ^ N := by ring
    rw [e, abs_mul, abs_div, abs_of_pos hW, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |x i - y i| ≤ 2 * δ := (abs_coord_le_norm (x - y) i).trans hxy
    have h2 : |x i - y i| * 2 ^ N ≤ 2 * δ * 2 ^ N := mul_le_mul_of_nonneg_right h1 hW.le
    push_cast
    linarith
  exact ⟨by simpa [oswPtCell] using abs_floor_sub_floor_le_of_abs_le (key 0),
    by simpa [oswPtCell] using abs_floor_sub_floor_le_of_abs_le (key 1)⟩

end

end Kolmogorov.PointToSet
