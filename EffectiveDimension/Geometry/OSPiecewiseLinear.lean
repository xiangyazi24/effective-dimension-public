/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Piecewise linear interpolation of a branching function

Orponen–Shmerkin, arXiv:2106.03338v3, §8 (the passage from the integer branching function
`f` of (8.1) to a function on `[0, m]`, to which the real Lemma 8.5 applies).

`osInterp d m x = ∑_{i < m} d i · ramp (x - i)` is the piecewise linear function with slope `d i` on
`[i, i + 1]` that vanishes at `0`. For increments `d i = f (i + 1) - f i` in `[0, 2]` it is
nondecreasing and `2`-Lipschitz on `[0, m]`, agrees with `f` at the integers, and inherits a linear
lower bound `t x - c ≤ f x`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The unit ramp `x ↦ max 0 (min 1 x)`. -/
def osRamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem osRamp_mono {x y : ℝ} (h : x ≤ y) : osRamp x ≤ osRamp y := by
  unfold osRamp
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem osRamp_of_nonpos {x : ℝ} (h : x ≤ 0) : osRamp x = 0 := by
  unfold osRamp
  exact max_eq_left ((min_le_right _ _).trans h)

theorem osRamp_of_one_le {x : ℝ} (h : 1 ≤ x) : osRamp x = 1 := by
  unfold osRamp
  rw [min_eq_left h]
  exact max_eq_right zero_le_one

theorem osRamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : osRamp x = x := by
  unfold osRamp
  rw [min_eq_right h1]
  exact max_eq_right h0

/-- The piecewise linear function with slope `d i` on `[i, i + 1]`, `i < m`, vanishing at `0`. -/
def osInterp (d : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range m, d i * osRamp (x - i)

/-- On the cell `[k, k + 1]` the interpolation is affine. -/
theorem osInterp_cell (d : ℕ → ℝ) {m k : ℕ} (hk : k < m) {x : ℝ} (h1 : (k : ℝ) ≤ x)
    (h2 : x ≤ k + 1) :
    osInterp d m x = ∑ i ∈ range k, d i + d k * (x - k) := by
  unfold osInterp
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), sum_range_succ]
  have h3 : ∑ i ∈ range k, d i * osRamp (x - i) = ∑ i ∈ range k, d i := by
    refine sum_congr rfl fun i hi => ?_
    have h := Nat.succ_le_of_lt (mem_range.mp hi)
    have h' : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [osRamp_of_one_le (by linarith), mul_one]
  have h4 : ∑ i ∈ Ico (k + 1) m, d i * osRamp (x - i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have h' : (k : ℝ) + 1 ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    rw [osRamp_of_nonpos (by linarith), mul_zero]
  rw [h3, h4, osRamp_of_mem (by linarith) (by linarith), add_zero]

theorem os_exists_cell {m : ℕ} (hm : 0 < m) {x : ℝ} (h0 : 0 ≤ x) (hxm : x ≤ m) :
    ∃ k : ℕ, k < m ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  refine ⟨min ⌊x⌋₊ (m - 1), lt_of_le_of_lt (min_le_right _ _) (by omega), ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h0)
  · by_cases hc : ⌊x⌋₊ ≤ m - 1
    · rw [min_eq_left hc]
      exact (Nat.lt_floor_add_one x).le
    · rw [min_eq_right (by omega), Nat.cast_pred hm]
      linarith

/-- The ramps add up to the identity on `[0, m]`. -/
theorem osInterp_one (m : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hxm : x ≤ m) :
    osInterp (fun _ => 1) m x = x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hx : x = 0 := le_antisymm (by simpa using hxm) h0
    simp [osInterp, hx]
  · obtain ⟨k, hk, h1, h2⟩ := os_exists_cell hm h0 hxm
    rw [osInterp_cell _ hk h1 h2]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

/-- At the integers the interpolation is the partial sum of the increments. -/
theorem osInterp_nat (d : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    osInterp d m k = ∑ i ∈ range k, d i := by
  unfold osInterp
  rw [← sum_range_add_sum_Ico _ hk]
  have h3 : ∑ i ∈ range k, d i * osRamp ((k : ℝ) - i) = ∑ i ∈ range k, d i := by
    refine sum_congr rfl fun i hi => ?_
    have h := Nat.succ_le_of_lt (mem_range.mp hi)
    have h' : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [osRamp_of_one_le (by linarith), mul_one]
  have h4 : ∑ i ∈ Ico k m, d i * osRamp ((k : ℝ) - i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have h' : (k : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    rw [osRamp_of_nonpos (by linarith), mul_zero]
  rw [h3, h4, add_zero]

/-- Agreement with the discrete function at the integers. -/
theorem osInterp_nat_eq {f : ℕ → ℝ} (hf0 : f 0 = 0) {m k : ℕ} (hk : k ≤ m) :
    osInterp (fun i => f (i + 1) - f i) m k = f k := by
  rw [osInterp_nat _ hk, sum_range_sub (fun i => f i) k, hf0, sub_zero]

/-- Monotonicity and the Lipschitz bound `2` for increments in `[0, 2]`. -/
theorem osInterp_sub_bounds {d : ℕ → ℝ} {m : ℕ} (hd : ∀ i < m, 0 ≤ d i ∧ d i ≤ 2) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hym : y ≤ m) :
    0 ≤ osInterp d m y - osInterp d m x ∧ osInterp d m y - osInterp d m x ≤ 2 * (y - x) := by
  have hdiff : osInterp d m y - osInterp d m x =
      ∑ i ∈ range m, d i * (osRamp (y - i) - osRamp (x - i)) := by
    unfold osInterp
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hone : ∑ i ∈ range m, (osRamp (y - i) - osRamp (x - i)) = y - x := by
    have h1 := osInterp_one m (hx.trans hxy) hym
    have h2 := osInterp_one m hx (hxy.trans hym)
    unfold osInterp at h1 h2
    simp only [one_mul] at h1 h2
    rw [sum_sub_distrib, h1, h2]
  have hnn : ∀ i ∈ range m, 0 ≤ osRamp (y - i) - osRamp (x - i) := fun i _ =>
    sub_nonneg.mpr (osRamp_mono (by linarith))
  rw [hdiff]
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hd i (mem_range.mp hi)).1 (hnn i hi)
  · calc ∑ i ∈ range m, d i * (osRamp (y - i) - osRamp (x - i))
        ≤ ∑ i ∈ range m, 2 * (osRamp (y - i) - osRamp (x - i)) :=
          sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (hd i (mem_range.mp hi)).2 (hnn i hi)
      _ = 2 * (y - x) := by rw [← mul_sum, hone]

/-- A linear lower bound at the integers persists on `[0, m]`. -/
theorem osInterp_lower {f : ℕ → ℝ} {m : ℕ} (hf0 : f 0 = 0) {t c : ℝ}
    (hlow : ∀ i ≤ m, t * i - c ≤ f i) {x : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) :
    t * x - c ≤ osInterp (fun i => f (i + 1) - f i) m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hx0 : x = 0 := le_antisymm (by simpa using hxm) hx
    have h := hlow 0 le_rfl
    simp only [osInterp, range_zero, sum_empty, hx0]
    simpa [hf0] using h
  · obtain ⟨k, hk, h1, h2⟩ := os_exists_cell hm hx hxm
    rw [osInterp_cell _ hk h1 h2, sum_range_sub (fun i => f i) k, hf0, sub_zero]
    have hk0 := hlow k hk.le
    have hk1 := hlow (k + 1) (by omega)
    push_cast at hk1
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hk0),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hk1)]

end

end Kolmogorov.PointToSet
