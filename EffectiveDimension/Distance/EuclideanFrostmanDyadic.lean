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

namespace EuclideanFrostmanDyadic

noncomputable section

/-- The integer labels of the coordinate intervals of a dyadic cell. -/
abbrev Index (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- Dyadic side length. -/
noncomputable def side (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- Positive dyadic side length. -/
theorem side_pos (n : ℕ) : 0 < side n := by
  unfold side
  positivity

/-- Halving identity for dyadic side lengths. -/
theorem side_succ (n : ℕ) : side (n + 1) = side n / 2 := by
  simp [side, pow_succ, div_eq_mul_inv]

/-- Integer coordinate label at a dyadic scale. -/
def coord (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) : ℤ :=
  ⌊x i / side n⌋

/-- All coordinate labels at a dyadic scale. -/
def label (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : Index d :=
  fun i => coord n x i

/-- The half-open cell of points with the specified label. -/
def cell (n : ℕ) (a : Index d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | label n x = a}

/-- Coordinatewise parent of a dyadic label. -/
def parent (a : Index d) : Index d :=
  fun i => a i / 2

/-- Dyadic labels commute with coordinatewise parent division. -/
theorem coord_parent (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    coord (n + 1) x i / 2 = coord n x i := by
  have hw : x i / side (n + 1) = (x i / side n) * 2 := by
    rw [side_succ]
    field_simp
  unfold coord
  rw [hw]
  exact Int.mul_cast_floor_div_cancel_of_pos (n := 2) (by decide) _

/-- The parent label of a point is its label at the preceding scale. -/
theorem label_parent (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) :
    parent (label (n + 1) x) = label n x :=
  funext (coord_parent n x)

/-- A dyadic cell is included in its parent cell. -/
theorem cell_subset_parent (n : ℕ) (a : Index d) :
    cell (n + 1) a ⊆ cell n (parent a) := by
  intro x hx
  change label (n + 1) x = a at hx
  change label n x = parent a
  rw [← label_parent, hx]

/-- Half-open dyadic cells are Borel. -/
theorem measurableSet_cell (n : ℕ) (a : Index d) : MeasurableSet (cell n a) := by
  have key (i : Fin d) (k : ℤ) :
      MeasurableSet {x : (EuclideanSpace ℝ (Fin d)) | coord n x i = k} := by
    have hc : Continuous (fun x : (EuclideanSpace ℝ (Fin d)) => x i / side n) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).div_const _
    have heq : {x : (EuclideanSpace ℝ (Fin d)) | coord n x i = k} =
        (fun x : (EuclideanSpace ℝ (Fin d)) => x i / side n) ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x
      simp [coord, Int.floor_eq_iff]
    rw [heq]
    exact hc.measurable measurableSet_Ico
  have heq : cell n a = ⋂ i, {x | coord n x i = a i} := by
    ext x
    simp [cell, label, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i => key i (a i)

/-- Each coordinate distance is bounded by Euclidean distance. -/
theorem coord_distance_le (x y : (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (x - y) i

/-- A point lies in the half-open interval selected by its coordinate label. -/
theorem coord_interval (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    ((coord n x i : ℤ) : ℝ) * side n ≤ x i ∧
    x i < (((coord n x i : ℤ) : ℝ) + 1) * side n := by
  exact ⟨(le_div_iff₀ (side_pos n)).mp (Int.floor_le _),
    (div_lt_iff₀ (side_pos n)).mp (Int.lt_floor_add_one _)⟩

/-- A dyadic cell has diameter at most dimension plus one times its side length. -/
theorem ediam_cell_le (n : ℕ) (a : Index d) :
    Metric.ediam (cell n a) ≤ ENNReal.ofReal (((d : ℝ) + 1) * side n) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have heq : ∀ i : Fin d, coord n x i = coord n y i := by
    have h : label n x = label n y := hx.trans hy.symm
    exact congrFun h
  have hdist (i : Fin d) : dist (x i) (y i) ≤ side n := by
    obtain ⟨hxl, hxu⟩ := coord_interval n x i
    obtain ⟨hyl, hyu⟩ := coord_interval n y i
    rw [← heq i] at hyl hyu
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hSq (i : Fin d) : dist (x i) (y i) ^ 2 ≤ side n ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hdist i) 2
  have he := PiLp.dist_sq_eq_of_L2 x y
  have hb : dist x y ^ 2 ≤ (d : ℝ) * side n ^ 2 := by
    rw [he]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hSq i)
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1)^2 := by
    nlinarith [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]
  have hp := mul_le_mul_of_nonneg_right hd (sq_nonneg (side n))
  have hfinal : dist x y ^ 2 ≤ (((d : ℝ) + 1) * side n)^2 := by
    rw [mul_pow]
    exact hb.trans hp
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity [side_pos n]) hfinal

/-- The three possible adjacent labels in each coordinate. -/
def nearby (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Finset (Index d) :=
  Fintype.piFinset fun i => Finset.Icc (label n x i - 1) (label n x i + 1)

/-- The nearby-label family contains three to the ambient dimension many labels. -/
theorem card_nearby (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (nearby n x).card = 3^d := by
  unfold nearby
  rw [Fintype.card_piFinset]
  have h (z : ℤ) : z + 1 + 1 - (z - 1) = 3 := by omega
  simp [Int.card_Icc, h]

/-- A ball of radius at most the dyadic side uses only nearby labels. -/
theorem mem_nearby_of_mem_ball {n : ℕ} {x y : (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hy : y ∈ Metric.ball x r) (hr : r ≤ side n) :
    label n y ∈ nearby n x := by
  have hd : dist y x < side n := (Metric.mem_ball.mp hy).trans_le hr
  have H (i : Fin d) : coord n x i - 1 ≤ coord n y i ∧ coord n y i ≤ coord n x i + 1 := by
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
  simp only [nearby, Fintype.mem_piFinset, Finset.mem_Icc, label]
  exact H

/-- The nearby dyadic cells cover a ball of radius at most the side length. -/
theorem ball_subset_cells {n : ℕ} {x : (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : r ≤ side n) : Metric.ball x r ⊆ ⋃ a ∈ nearby n x, cell n a := by
  intro y hy
  exact mem_iUnion.mpr ⟨label n y,
    mem_iUnion.mpr ⟨mem_nearby_of_mem_ball hy hr, rfl⟩⟩

end

end EuclideanFrostmanDyadic
end Kolmogorov.PointToSet
