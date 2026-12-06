/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ADRegularUpper
import Mathlib.Data.Fintype.BigOperators

/-!
# Neighboring dyadic cells in finite Euclidean space

Fiedler--Stull, Universal Sets for Projections, Section 5.2, Lemma 22.
A ball of radius one dyadic spacing meets at most 3^n signed cells.
A mass loss of 2n+1 bits suffices to select one of these cells.
The distance from a point to any neighboring corner is at most
twice the dyadic spacing times the square root of the dimension.
The estimates include ambient dimension zero.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology Computability BigOperators

/-- The signed dyadic corner with one neighboring offset in each
coordinate. Fiedler--Stull, Lemma 22, local coding. -/
noncomputable def adRegularNeighborGrid_euclidean {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (s : ℕ) (j : Fin n → Fin 3) :
    Fin n → ℚ :=
  fun i =>
    ((⌊x i * (2 : ℝ) ^ s⌋ + ((j i).val : ℤ) - 1 : ℤ) : ℚ) /
      (2 : ℚ) ^ s

private theorem adRegular_radius_mul_scale_euclidean (s : ℕ) :
    dyadicRadius s * (2 : ℝ) ^ s = 1 := by
  unfold dyadicRadius
  rw [← mul_pow]
  norm_num

private theorem adRegular_neighbor_offset (x y : ℝ) (s : ℕ)
    (h : dist y x < dyadicRadius s) :
    ∃ j : Fin 3,
      ⌊y * (2 : ℝ) ^ s⌋ = ⌊x * (2 : ℝ) ^ s⌋ + (j.val : ℤ) - 1 := by
  let P : ℝ := (2 : ℝ) ^ s
  let a : ℤ := ⌊x * P⌋
  let b : ℤ := ⌊y * P⌋
  have hP : 0 < P := by dsimp only [P]; positivity
  have hδP : dyadicRadius s * P = 1 :=
    adRegular_radius_mul_scale_euclidean s
  rw [Real.dist_eq, abs_lt] at h
  have hlo := mul_lt_mul_of_pos_right h.1 hP
  have hhi := mul_lt_mul_of_pos_right h.2 hP
  rw [neg_mul, hδP, sub_mul] at hlo
  rw [sub_mul, hδP] at hhi
  have ha₁ : (a : ℝ) ≤ x * P := Int.floor_le _
  have ha₂ : x * P < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hb₁ : (b : ℝ) ≤ y * P := Int.floor_le _
  have hb₂ : y * P < (b : ℝ) + 1 := Int.lt_floor_add_one _
  have hab : (a : ℝ) < (b : ℝ) + 2 := by
    linarith only [ha₁, hb₂, hlo]
  have hba : (b : ℝ) < (a : ℝ) + 2 := by
    linarith only [hb₁, ha₂, hhi]
  have hab' : a < b + 2 := by exact_mod_cast hab
  have hba' : b < a + 2 := by exact_mod_cast hba
  let j : Fin 3 := ⟨(b - a + 1).toNat, by omega⟩
  have hj : (j.val : ℤ) = b - a + 1 := by
    dsimp only [j]
    omega
  refine ⟨j, ?_⟩
  change b = a + (j.val : ℤ) - 1
  omega

/-- The ball lies in the union of the neighboring grid-code fibres,
with one of three offsets in each coordinate.
Fiedler--Stull, Lemma 22, finite Euclidean cell cover. -/
theorem adRegular_ball_subset_neighbor_fibres_euclidean {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (s : ℕ) :
    Metric.ball x (dyadicRadius s) ⊆
      ⋃ j : Fin n → Fin 3, {y : EuclideanSpace ℝ (Fin n) |
        rationalEuclideanVectorCode n (realDyadicGrid y s) =
          rationalEuclideanVectorCode n (adRegularNeighborGrid_euclidean x s j)} := by
  intro y hy
  have hcoord (i : Fin n) : dist (y i) (x i) < dyadicRadius s :=
    (euclidean_coordinate_dist_le y x i).trans_lt (Metric.mem_ball.mp hy)
  choose j hj using fun i : Fin n => adRegular_neighbor_offset (x i) (y i) s (hcoord i)
  have heq : realDyadicGrid y s = adRegularNeighborGrid_euclidean x s j := by
    funext i
    change ((⌊y i * (2 : ℝ) ^ s⌋ : ℤ) : ℚ) / (2 : ℚ) ^ s =
      ((⌊x i * (2 : ℝ) ^ s⌋ + ((j i).val : ℤ) - 1 : ℤ) : ℚ) /
        (2 : ℚ) ^ s
    rw [hj i]
  exact Set.mem_iUnion.mpr ⟨j, congrArg (rationalEuclideanVectorCode n) heq⟩

private theorem adRegular_neighbor_coordinate_dist {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (s : ℕ) (j : Fin n → Fin 3)
    (i : Fin n) :
    dist (adRegularNeighborGrid_euclidean x s j i : ℝ) (x i) <
      2 * dyadicRadius s := by
  have hδ : dyadicRadius s = 1 / (2 : ℝ) ^ s := by
    simp only [dyadicRadius, inv_pow, one_div]
  have hq :
      (adRegularNeighborGrid_euclidean x s j i : ℝ) =
        (realDyadicFloor (x i) s : ℝ) +
          (((j i).val : ℝ) - 1) * dyadicRadius s := by
    unfold adRegularNeighborGrid_euclidean realDyadicFloor
    rw [hδ]
    push_cast
    ring
  have hfloor := realDyadicFloor_error (x i) s
  have hj : ((j i).val : ℝ) ≤ 2 := by
    exact_mod_cast (show (j i).val ≤ 2 by omega)
  have hδpos := dyadicRadius_pos s
  have hm₁ : 0 ≤ ((j i).val : ℝ) * dyadicRadius s :=
    mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hm₂ : ((j i).val : ℝ) * dyadicRadius s ≤
      2 * dyadicRadius s :=
    mul_le_mul_of_nonneg_right hj hδpos.le
  rw [Real.dist_eq, hq]
  apply abs_lt.mpr
  constructor <;> nlinarith only [hfloor.1, hfloor.2, hm₁, hm₂, hδpos]

/-- The Euclidean distance of a neighboring corner is bounded by
twice the grid spacing times the square root of the dimension.
The non-strict inequality also covers dimension zero.
Fiedler--Stull, Lemma 22. -/
theorem adRegular_neighbor_corner_dist_euclidean {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (s : ℕ) (j : Fin n → Fin 3) :
    dist (rationalEuclideanPoint (adRegularNeighborGrid_euclidean x s j)) x ≤
      Real.sqrt (n : ℝ) * (2 * dyadicRadius s) := by
  rw [EuclideanSpace.dist_eq]
  simp only [rationalEuclideanPoint_apply]
  calc
    Real.sqrt (∑ i : Fin n,
        dist (adRegularNeighborGrid_euclidean x s j i : ℝ) (x i) ^ 2) ≤
      Real.sqrt (∑ _i : Fin n, (2 * dyadicRadius s) ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ dist_nonneg
          (adRegular_neighbor_coordinate_dist x s j i).le 2
    _ = Real.sqrt ((n : ℝ) * (2 * dyadicRadius s) ^ 2) := by simp
    _ = Real.sqrt (n : ℝ) * (2 * dyadicRadius s) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (mul_nonneg (by norm_num) (dyadicRadius_pos s).le)]

/-- A dimension-dependent dyadic mass loss suffices to find a
neighboring grid fibre. There are 3^n choices and 3^n ≤ 2^(2n);
the extra bit makes the mass comparison strict even for n=0.
Fiedler--Stull, Lemma 22. -/
theorem adRegular_exists_neighbor_mass_euclidean {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (s m : ℕ)
    (hm : ((2 : ℝ≥0∞)⁻¹) ^ m ≤ μ (Metric.ball x (dyadicRadius s))) :
    ∃ j : Fin n → Fin 3, ((2 : ℝ≥0∞)⁻¹) ^ (m + (2 * n + 1)) ≤
      μ {y : EuclideanSpace ℝ (Fin n) |
        rationalEuclideanVectorCode n (realDyadicGrid y s) =
          rationalEuclideanVectorCode n (adRegularNeighborGrid_euclidean x s j)} := by
  let S (j : Fin n → Fin 3) : Set (EuclideanSpace ℝ (Fin n)) := {y |
    rationalEuclideanVectorCode n (realDyadicGrid y s) =
      rationalEuclideanVectorCode n (adRegularNeighborGrid_euclidean x s j)}
  let t : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (m + (2 * n + 1))
  have hcover : Metric.ball x (dyadicRadius s) ⊆ ⋃ j, S j :=
    adRegular_ball_subset_neighbor_fibres_euclidean x s
  have hmass : μ (Metric.ball x (dyadicRadius s)) ≤ ∑ j, μ (S j) :=
    (measure_mono hcover).trans (measure_iUnion_fintype_le μ S)
  change ∃ j : Fin n → Fin 3, t ≤ μ (S j)
  by_contra hn
  have hcell (j : Fin n → Fin 3) : μ (S j) ≤ t :=
    (lt_of_not_ge (fun hj => hn ⟨j, hj⟩)).le
  have hcard : Fintype.card (Fin n → Fin 3) = 3 ^ n := by
    rw [Fintype.card_pi_const, Fintype.card_fin]
  have hsum : (∑ j, μ (S j)) ≤ (3 : ℝ≥0∞) ^ n * t := by
    calc
      _ ≤ ∑ _j : Fin n → Fin 3, t := Finset.sum_le_sum (fun j _ => hcell j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow,
          Nat.cast_ofNat]
  have hcount : (3 : ℝ≥0∞) ^ n ≤ (2 : ℝ≥0∞) ^ (2 * n) := by
    rw [pow_mul]
    exact pow_le_pow_left' (by norm_num : (3 : ℝ≥0∞) ≤ 2 ^ (2 : ℕ)) n
  have hcancel : (2 : ℝ≥0∞) ^ (2 * n) *
      ((2 : ℝ≥0∞)⁻¹) ^ (2 * n) = 1 := by
    rw [← mul_pow, mul_comm (2 : ℝ≥0∞),
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hweight : (2 : ℝ≥0∞) ^ (2 * n) * t =
      ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
    dsimp only [t]
    rw [show m + (2 * n + 1) = 2 * n + (m + 1) by omega,
      pow_add, ← mul_assoc, hcancel, one_mul]
  have hstrict : ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) <
      ((2 : ℝ≥0∞)⁻¹) ^ m := by
    calc
      _ = ((2 : ℝ≥0∞)⁻¹) ^ m * (2 : ℝ≥0∞)⁻¹ := pow_succ _ _
      _ < ((2 : ℝ≥0∞)⁻¹) ^ m * 1 :=
        ENNReal.mul_lt_mul_right (pow_ne_zero _ (by norm_num))
          (ENNReal.pow_ne_top (by norm_num)) (by norm_num)
      _ = _ := mul_one _
  have hscale : (3 : ℝ≥0∞) ^ n * t ≤ (2 : ℝ≥0∞) ^ (2 * n) * t := by gcongr
  have hall := (hm.trans (hmass.trans hsum)).trans hscale
  rw [hweight] at hall
  exact (not_lt_of_ge hall) hstrict

end Kolmogorov.PointToSet
