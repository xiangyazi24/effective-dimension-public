/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicScaleConditioned

/-! # Euclidean ball counts from canonical dyadic descendant bounds -/
namespace Kolmogorov.PointToSet

open scoped BigOperators
open Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private noncomputable def side (k : ℕ) : ℝ := 1 / (2 : ℝ)^k

/-- A ball of radius at most the coarse side meets at most nine coarse
half-open squares. The finite neighborhood also works at dyadic boundaries. -/
theorem exists_coarseSquares_cover_ball (m : ℕ) (x : Plane) (R : ℝ)
    (hR : R ≤ 1 / (2 : ℝ)^m) :
    ∃ J : Finset DyadicCellCode, J.card ≤ 9 ∧
      ∀ Q, (dyadicCube m Q ∩ ball x R).Nonempty → Q ∈ J := by
  refine ⟨dyadicCubeNearbyAddresses m x 1, ?_, ?_⟩
  · rw [card_dyadicCubeNearbyAddresses]
    decide
  · intro Q hQ
    rcases hQ with ⟨y, hy, hby⟩
    rw [mem_dyadicCubeNearbyAddresses_iff]
    have hs : 0 < (2 : ℝ)^m := by positivity
    have hK : (2 : ℝ)^m * R ≤ (1 : ℤ) := by
      rw [Int.cast_one]
      exact (mul_le_mul_of_nonneg_left hR hs.le).trans_eq (by simp [hs.ne'])
    change dyadicCubeAddress m y = Q at hy
    rw [← hy]
    exact abs_dyadicCubeAddress_sub_le_of_mem_ball m hby hK

private theorem exists_scale_of_radius (n : ℕ) (R : ℝ)
    (hsmall : side n ≤ R) (hlarge : R ≤ 1) :
    ∃ m ≤ n, R ≤ side m ∧ side m ≤ 2*R := by
  induction n with
  | zero =>
    simp only [side, pow_zero, div_one] at hsmall ⊢
    exact ⟨0, le_rfl, by simpa [side] using hlarge, by simp; linarith⟩
  | succ n ih =>
    by_cases hs : side n ≤ R
    · obtain ⟨m, hm, ha, hb⟩ := ih hs
      exact ⟨m, hm.trans (Nat.le_succ _), ha, hb⟩
    · refine ⟨n, Nat.le_succ _, (lt_of_not_ge hs).le, ?_⟩
      have he : side n = 2 * side (n + 1) := by unfold side; rw [pow_succ]; field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left hsmall (by norm_num)

open Classical in
/-- A normalized power bound on all ancestor fibres implies the ball
count bound with constant 36 (in particular 64), for exponent in [0,2]
and radii between the finest side length and one. This counts actual
intersecting half-open squares, not only their centres. -/
theorem dyadicBallCount_le_of_descendantCount (n : ℕ) (P : Finset DyadicCellCode)
    (s C : ℝ) (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hC : 0 ≤ C)
    (hf : ∀ m ≤ n, ∀ Q,
      (dyadicDescendantCount (dyadicAddressFamily n P) m Q : ℝ) ≤
        C * (1 / (2 : ℝ)^m) ^ s * P.card)
    (x : Plane) (R : ℝ) (hsmall : 1 / (2 : ℝ)^n ≤ R) (hlarge : R ≤ 1) :
    ((P.filter fun Q => (dyadicCube n Q ∩ ball x R).Nonempty).card : ℝ) ≤
      36 * C * R ^ s * P.card := by
  obtain ⟨m, hmn, hRm, hmR⟩ := exists_scale_of_radius n R hsmall hlarge
  obtain ⟨J, hJ, hcov⟩ := exists_coarseSquares_cover_ball m x R hRm
  let A := P.filter fun Q => (dyadicCube n Q ∩ ball x R).Nonempty
  have hmaps (Q : DyadicCellCode) (hQ : Q ∈ A) : dyadicAncestorAddress m n Q ∈ J := by
    obtain ⟨y, hy, hby⟩ := (Finset.mem_filter.mp hQ).2
    apply hcov
    refine ⟨y, ?_, hby⟩
    change dyadicCubeAddress n y = Q at hy
    change dyadicCubeAddress m y = dyadicAncestorAddress m n Q
    rw [← hy, dyadicAncestorAddress_cubeAddress hmn]
  have hcard : A.card = ∑ Q ∈ J,
      (A.filter fun q => dyadicAncestorAddress m n q = Q).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib (Q : DyadicCellCode) :
      ((A.filter fun q => dyadicAncestorAddress m n q = Q).card : ℝ) ≤
        C * (side m) ^ s * P.card := by
    apply le_trans _ (hf m hmn Q)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqA, hpar⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqA).1, hpar⟩
  have hpos : 0 < R := (by unfold side; positivity : 0 < side n).trans_le hsmall
  have hpow : (side m)^s ≤ 4 * R^s := by
    calc
      _ ≤ (2*R)^s := Real.rpow_le_rpow (by unfold side; positivity) hmR hs
      _ = (2:ℝ)^s * R^s := Real.mul_rpow (by norm_num) hpos.le
      _ ≤ (2:ℝ)^ (2:ℝ) * R^s := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₂) (by positivity)
      _ = _ := by norm_num
  change (A.card : ℝ) ≤ _
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ Q ∈ J, C * (side m)^s * (P.card : ℝ) := Finset.sum_le_sum fun Q _ => hfib Q
    _ = (J.card : ℝ) * (C * (side m)^s * (P.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (C * (side m)^s * (P.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by unfold side; positivity)
    _ ≤ 9 * (C * (4 * R^s) * (P.card : ℝ)) := by gcongr
    _ = _ := by ring

end Kolmogorov.PointToSet
