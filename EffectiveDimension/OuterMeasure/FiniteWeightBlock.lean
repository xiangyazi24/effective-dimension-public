/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Finite comparison of a supremal weight and an atomic sum

A finite weight budget leaves many small-weight entries on a sufficiently
large block. The same block can retain substantial atomic mass. This is
the finite counting step in separating the two outer measures.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal
open Classical Filter

/-- A block of at least twice as many entries as the reciprocal threshold
has a subset of at least that size whose weights are at most the threshold. -/
theorem exists_largeSmallWeight_subset {α : Type*} (A : Finset α)
    (k : α → ℝ≥0∞) (m : ℕ) (hm : m ≠ 0)
    (hcard : 2 * m ≤ A.card) (hbudget : (∑ a ∈ A, k a) ≤ 1) :
    ∃ B : Finset α, B ⊆ A ∧ m ≤ B.card ∧ ∀ a ∈ B, k a ≤ (m : ℝ≥0∞)⁻¹ := by
  classical
  let t : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹
  let B := A.filter (fun a => k a ≤ t)
  let C := A.filter (fun a => ¬k a ≤ t)
  have hsum : (C.card : ℝ≥0∞) * t ≤ 1 := by
    calc
      (C.card : ℝ≥0∞) * t = ∑ _a ∈ C, t := by simp
      _ ≤ ∑ a ∈ C, k a := Finset.sum_le_sum fun a ha =>
        le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2)
      _ ≤ ∑ a ∈ A, k a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 1 := hbudget
  have hC : C.card ≤ m := by
    by_contra! h
    have hlt : (m : ℝ≥0∞) < C.card := by exact_mod_cast h
    have htpos : t ≠ 0 := by simp [t]
    have httop : t ≠ ⊤ := by simp [t, hm]
    have hunit : (m : ℝ≥0∞) * t = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hm) (by simp)
    have hlt' : (m : ℝ≥0∞) * t < (C.card : ℝ≥0∞) * t := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_right htpos httop hlt
    exact (not_lt_of_ge hsum) (hunit ▸ hlt')
  have hsplit : B.card + C.card = A.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      by_cases h : k a ≤ t
      · simp [B, C, h]
      · have hlt := lt_of_not_ge h
        simp [B, C, h, hlt]
    · exact Finset.disjoint_left.mpr fun a ha hb =>
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · omega
  · exact fun _ ha => (Finset.mem_filter.mp ha).2

/-- Under the same finite budget, a lower bound on the competing atomic
weights yields a single subset witnessing a small supremum and large sum. -/
theorem exists_smallSup_largeSum {α : Type*} (A : Finset α)
    (k w : α → ℝ≥0∞) (m : ℕ) (hm : m ≠ 0) (b : ℝ≥0∞)
    (hcard : 2 * m ≤ A.card) (hbudget : (∑ a ∈ A, k a) ≤ 1)
    (hpoint : ∀ a ∈ A, b ≤ w a) :
    ∃ B : Finset α, B ⊆ A ∧ (⨆ a : B, k a) ≤ (m : ℝ≥0∞)⁻¹ ∧
      (m : ℝ≥0∞) * b ≤ ∑ a ∈ B, w a := by
  obtain ⟨B, hBA, hmB, hsmall⟩ := exists_largeSmallWeight_subset A k m hm hcard hbudget
  refine ⟨B, hBA, iSup_le fun a => hsmall a a.property, ?_⟩
  calc
    (m : ℝ≥0∞) * b ≤ (B.card : ℝ≥0∞) * b := by
      gcongr
    _ = ∑ _a ∈ B, b := by simp
    _ ≤ ∑ a ∈ B, w a := Finset.sum_le_sum (fun a ha => hpoint a (hBA ha))

/-- Blocks of size at least `2 * 4^j` with competing per-point mass at least
`8^(-j)` preclude every positive uniform comparison constant. The budget
and conclusion are expressed entirely on finite sets. -/
theorem dyadicBlocks_not_sum_le_sup {α : Type*} (A : ℕ → Finset α)
    (k w : α → ℝ≥0∞) (hcard : ∀ j, 2 * 4 ^ j ≤ (A j).card)
    (hbudget : ∀ j, (∑ a ∈ A j, k a) ≤ 1)
    (hpoint : ∀ j a, a ∈ A j → ((8 : ℝ≥0∞) ^ j)⁻¹ ≤ w a) :
    ¬ ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ B : Finset α, c * (∑ a ∈ B, w a) ≤ ⨆ a : B, k a := by
  classical
  rintro ⟨c, hc, hcompare⟩
  have hbound (j : ℕ) : c ≤ ((2 : ℝ≥0∞)⁻¹) ^ j := by
    let m : ℕ := 4 ^ j
    let b : ℝ≥0∞ := ((8 : ℝ≥0∞) ^ j)⁻¹
    obtain ⟨B, _, hsup, hsum⟩ := exists_smallSup_largeSum (A j) k w m
      (by dsimp [m]; positivity) b (hcard j) (hbudget j) (hpoint j)
    have hcmp : c * ((m : ℝ≥0∞) * b) ≤ (m : ℝ≥0∞)⁻¹ :=
      calc
        c * ((m : ℝ≥0∞) * b) ≤ c * (∑ a ∈ B, w a) := by gcongr
        _ ≤ _ := (hcompare B).trans hsup
    have hm : (m : ℝ≥0∞) = 4 ^ j := by simp [m]
    have hm₀ : (m : ℝ≥0∞) ≠ 0 := by rw [hm]; positivity
    have ht : (m : ℝ≥0∞) ≠ ⊤ := by simp
    have hunit : (m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hm₀ ht
    have hb : (m : ℝ≥0∞) * ((m : ℝ≥0∞) * b) = 2 ^ j := by
      rw [hm]
      dsimp only [b]
      rw [ENNReal.inv_pow, ← mul_pow, ← mul_pow]
      congr 1
      rw [← mul_assoc, show (4 : ℝ≥0∞) * 4 = 2 * 8 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hone : c * (2 : ℝ≥0∞) ^ j ≤ 1 := by
      rw [← hb, ← hunit]
      calc
        c * ((m : ℝ≥0∞) * ((m : ℝ≥0∞) * b)) =
            (m : ℝ≥0∞) * (c * ((m : ℝ≥0∞) * b)) := by ac_rfl
        _ ≤ (m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ := by gcongr
    have htwo₀ : (2 : ℝ≥0∞) ^ j ≠ 0 := by positivity
    have htwoTop : (2 : ℝ≥0∞) ^ j ≠ ⊤ := by finiteness
    rw [← ENNReal.inv_pow]
    calc
      c = (c * (2 : ℝ≥0∞) ^ j) * ((2 : ℝ≥0∞) ^ j)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel htwo₀ htwoTop, mul_one]
      _ ≤ 1 * ((2 : ℝ≥0∞) ^ j)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ j)⁻¹ := one_mul _
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  exact (not_le_of_gt hc) (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hbound))

end Kolmogorov.PointToSet
