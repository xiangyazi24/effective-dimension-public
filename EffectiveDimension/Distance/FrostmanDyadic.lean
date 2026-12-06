/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Half-open dyadic squares for Mattila, Theorem 8.8. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace FrostmanDyadic

noncomputable section

abbrev Index := ℤ × ℤ

noncomputable def side (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem side_pos (n : ℕ) : 0 < side n := by
  unfold side
  positivity

theorem side_succ (n : ℕ) : side (n + 1) = side n / 2 := by
  simp [side, pow_succ, div_eq_mul_inv]

def coord (n : ℕ) (x : PlanePoint) (i : Fin 2) : ℤ :=
  ⌊x i / side n⌋

def label (n : ℕ) (x : PlanePoint) : Index :=
  (coord n x 0, coord n x 1)

def cell (n : ℕ) (a : Index) : Set PlanePoint :=
  {x | label n x = a}

def parent (a : Index) : Index :=
  (a.1 / 2, a.2 / 2)

theorem coord_parent (n : ℕ) (x : PlanePoint) (i : Fin 2) :
    coord (n + 1) x i / 2 = coord n x i := by
  have hw : x i / side (n + 1) = (x i / side n) * 2 := by
    rw [side_succ]
    field_simp
  unfold coord
  rw [hw]
  exact Int.mul_cast_floor_div_cancel_of_pos (n := 2) (by decide) _

theorem label_parent (n : ℕ) (x : PlanePoint) :
    parent (label (n + 1) x) = label n x :=
  Prod.ext (coord_parent n x 0) (coord_parent n x 1)

theorem cell_subset_parent (n : ℕ) (a : Index) :
    cell (n + 1) a ⊆ cell n (parent a) := by
  intro x hx
  change label (n + 1) x = a at hx
  change label n x = parent a
  rw [← label_parent, hx]

theorem measurableSet_cell (n : ℕ) (a : Index) : MeasurableSet (cell n a) := by
  have key (i : Fin 2) (k : ℤ) :
      MeasurableSet {x : PlanePoint | coord n x i = k} := by
    have hc : Continuous (fun x : PlanePoint => x i / side n) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).div_const _
    have heq : {x : PlanePoint | coord n x i = k} =
        (fun x : PlanePoint => x i / side n) ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x
      simp [coord, Int.floor_eq_iff]
    rw [heq]
    exact hc.measurable measurableSet_Ico
  have heq : cell n a = {x | coord n x 0 = a.1} ∩ {x | coord n x 1 = a.2} := by
    ext x
    simp [cell, label, Prod.ext_iff]
  rw [heq]
  exact (key 0 a.1).inter (key 1 a.2)

theorem coord_distance_le (x y : PlanePoint) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (x - y) i

theorem coord_interval (n : ℕ) (x : PlanePoint) (i : Fin 2) :
    ((coord n x i : ℤ) : ℝ) * side n ≤ x i ∧
    x i < (((coord n x i : ℤ) : ℝ) + 1) * side n := by
  exact ⟨(le_div_iff₀ (side_pos n)).mp (Int.floor_le _),
    (div_lt_iff₀ (side_pos n)).mp (Int.lt_floor_add_one _)⟩

theorem ediam_cell_le (n : ℕ) (a : Index) :
    Metric.ediam (cell n a) ≤ ENNReal.ofReal (2 * side n) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have heq : ∀ i : Fin 2, coord n x i = coord n y i := by
    have h : label n x = label n y := hx.trans hy.symm
    intro i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hdist (i : Fin 2) : dist (x i) (y i) ≤ side n := by
    obtain ⟨hxl, hxu⟩ := coord_interval n x i
    obtain ⟨hyl, hyu⟩ := coord_interval n y i
    rw [← heq i] at hyl hyu
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hSq (i : Fin 2) : dist (x i) (y i) ^ 2 ≤ side n ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hdist i) 2
  have he := PiLp.dist_sq_eq_of_L2 x y
  rw [Fin.sum_univ_two] at he
  nlinarith [hSq 0, hSq 1, side_pos n, dist_nonneg (x := x) (y := y)]

def nearby (n : ℕ) (x : PlanePoint) : Finset Index :=
  (Finset.Icc ((label n x).1 - 1) ((label n x).1 + 1)) ×ˢ
    (Finset.Icc ((label n x).2 - 1) ((label n x).2 + 1))

theorem card_nearby (n : ℕ) (x : PlanePoint) : (nearby n x).card = 9 := by
  unfold nearby
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h (z : ℤ) : z + 1 + 1 - (z - 1) = 3 := by omega
  rw [h, h]
  decide

theorem mem_nearby_of_mem_ball {n : ℕ} {x y : PlanePoint} {r : ℝ}
    (hy : y ∈ Metric.ball x r) (hr : r ≤ side n) :
    label n y ∈ nearby n x := by
  have hd : dist y x < side n := (Metric.mem_ball.mp hy).trans_le hr
  have H (i : Fin 2) : coord n x i - 1 ≤ coord n y i ∧ coord n y i ≤ coord n x i + 1 := by
    have hb := (coord_distance_le y x i).trans_lt hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    have h₁ : (x i / side n) - 1 ≤ y i / side n := by
      apply (le_div_iff₀ (side_pos n)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (side_pos n).ne', one_mul]
      linarith
    have h₂ : y i / side n ≤ (x i / side n) + 1 := by
      apply (div_le_iff₀ (side_pos n)).mpr
      rw [add_mul, div_mul_cancel₀ _ (side_pos n).ne', one_mul]
      linarith
    have A := Int.floor_mono h₁
    have B := Int.floor_mono h₂
    have AA : ⌊(x i / side n) - ((1 : ℤ) : ℝ)⌋ ≤ ⌊y i / side n⌋ := by simpa only [Int.cast_one] using A
    have BB : ⌊y i / side n⌋ ≤ ⌊(x i / side n) + ((1 : ℤ) : ℝ)⌋ := by simpa only [Int.cast_one] using B
    rw [Int.floor_sub_intCast] at AA
    rw [Int.floor_add_intCast] at BB
    exact ⟨AA, BB⟩
  simp only [nearby, Finset.mem_product, Finset.mem_Icc, label]
  exact ⟨H 0, H 1⟩

theorem ball_subset_cells {n : ℕ} {x : PlanePoint} {r : ℝ}
    (hr : r ≤ side n) : Metric.ball x r ⊆ ⋃ a ∈ nearby n x, cell n a := by
  intro y hy
  exact mem_iUnion.mpr ⟨label n y,
    mem_iUnion.mpr ⟨mem_nearby_of_mem_ball hy hr, rfl⟩⟩

end

end FrostmanDyadic

/-- The dyadic side length times `2 ^ n` is one. -/
theorem side_mul_two_pow (n : ℕ) : FrostmanDyadic.side n * (2 : ℝ) ^ n = 1 := by
  rw [FrostmanDyadic.side, ← mul_pow]
  norm_num

end Kolmogorov.PointToSet
