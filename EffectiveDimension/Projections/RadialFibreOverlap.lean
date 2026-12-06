/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWChartTubes

/-!
# Weighted overlap for separated pins and targets

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. For separated supports
at a fine scale, a pair belongs to a bounded number of chart tubes.
Summation against the two weights controls the total mass lost when an
incidence carries a small fraction of its tube's target weight.
-/

namespace Kolmogorov.PointToSet

open Finset

open Classical in
/-- For each tube one may restrict its target section independently. The
sum of the products of the two section weights is controlled by the
two-point overlap of the tubes. -/
theorem radial_separated_tube_weight_sum {n : ℕ} {d : ℝ}
    (X Y : Finset PlanePoint) (μ ν : PlanePoint → ℝ)
    (hμ : ∀ x ∈ X, 0 ≤ μ x) (hν : ∀ y ∈ Y, 0 ≤ ν y)
    (T : Finset (Bool × DyadicCellAddress)) (hT : T ⊆ oswTubeIdx n)
    (sectionY : Bool × DyadicCellAddress → Finset PlanePoint)
    (hY : ∀ L ∈ T, ∀ y ∈ sectionY L, y ∈ Y ∧ y ∈ oswTube n L)
    (hd : 32 * FrostmanDyadic.side n ≤ d) (hsep : ∀ x ∈ X, ∀ y ∈ Y, d ≤ ‖y - x‖) :
    (∑ L ∈ T, (∑ x ∈ X with x ∈ oswTube n L, μ x) * ∑ y ∈ sectionY L, ν y) ≤
      (∑ x ∈ X, μ x) * (∑ y ∈ Y, ν y) * (18 * (64 / d + 1)) := by
  let f L (x y : PlanePoint) := if x ∈ oswTube n L ∧ y ∈ sectionY L then μ x * ν y else 0
  have hsection (L) (hL : L ∈ T) (x : PlanePoint) :
      (∑ y ∈ Y, f L x y) = if x ∈ oswTube n L then μ x * ∑ y ∈ sectionY L, ν y else 0 := by
    by_cases hx : x ∈ oswTube n L
    · have hs : sectionY L ⊆ Y := fun y hy => (hY L hL y hy).1
      simp only [f, hx, true_and, ite_true, sum_ite_mem, inter_eq_right.mpr hs, mul_sum]
    · simp [f, hx]
  have hpair (x) (hx : x ∈ X) (y) (hy : y ∈ Y) :
      (∑ L ∈ T, f L x y) ≤ (μ x * ν y) * (18 * (64 / d + 1)) := by
    let S := T.filter fun L => x ∈ oswTube n L ∧ y ∈ sectionY L
    have hsub : S ⊆ (oswTubeIdx n).filter fun L => x ∈ oswTube n L ∧ y ∈ oswTube n L := by
      intro L hL
      obtain ⟨hLT, hxL, hyL⟩ := mem_filter.mp hL
      exact mem_filter.mpr ⟨hT hLT, hxL, (hY L hLT y hyL).2⟩
    have hcount : (S.card : ℝ) ≤ 18 * (64 / d + 1) :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (card_oswTube_pair_le hd (hsep x hx y hy))
    calc
      _ = ∑ _L ∈ S, μ x * ν y := by simp only [S, sum_filter, f]
      _ = (μ x * ν y) * S.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (mul_nonneg (hμ x hx) (hν y hy))
  calc
    _ = ∑ L ∈ T, ∑ x ∈ X, ∑ y ∈ Y, f L x y := by
      refine sum_congr rfl fun L hL => ?_
      simp only [hsection L hL, sum_filter, sum_mul, ite_mul, zero_mul]
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ L ∈ T, f L x y := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y, (μ x * ν y) * (18 * (64 / d + 1)) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x hx y hy
    _ = _ := by simp only [← sum_mul, ← mul_sum]

end Kolmogorov.PointToSet
