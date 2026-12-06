/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmPropB2

/-! # Scales and sums for Shmerkin's Theorem B.1

The scales `δₙ = δ₀^{2ⁿ}` of the proof of Shmerkin, arXiv:2003.01636v2, Theorem B.1: `δₙ₊₁ = δₙ²`,
`δ_{n+N}^{2^{-N}} = δₙ`, `δₙ^p ≤ (δ₀^p)^{n+1}`, the geometric bound `Σₙ δₙ^p ≤ 2δ₀^p`, the choice of a scale
`δₙ₊₁ < r ≤ δₙ`, and the covering of `⋃ₙ Pₙ` by the first `N` sets and the differences `P_{n+N} \ Pₙ`. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- The scales `δ₀^{2ⁿ}`. -/
def shmScale (δ₀ : ℝ) (n : ℕ) : ℝ := δ₀ ^ (2 ^ n)

theorem shmScale_pos {δ₀ : ℝ} (h : 0 < δ₀) (n : ℕ) : 0 < shmScale δ₀ n := pow_pos h _

theorem shmScale_le {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ ≤ 1) (n : ℕ) : shmScale δ₀ n ≤ δ₀ := by
  have := pow_le_pow_of_le_one h0.le h1 (Nat.one_le_two_pow (n := n))
  rwa [pow_one] at this

theorem shmScale_succ (δ₀ : ℝ) (n : ℕ) : shmScale δ₀ (n + 1) = shmScale δ₀ n ^ 2 := by
  rw [shmScale, shmScale, pow_succ, pow_mul]

/-- `δₙ^p = (δ₀^p)^{2ⁿ}`. -/
theorem shmScale_rpow {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (n : ℕ) (p : ℝ) :
    shmScale δ₀ n ^ p = (δ₀ ^ p) ^ (2 ^ n) := by
  rw [shmScale, ← Real.rpow_natCast_mul h0, mul_comm, Real.rpow_mul_natCast h0]

theorem shmScale_rpow_le {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (n : ℕ) {p : ℝ} (hq1 : δ₀ ^ p ≤ 1) :
    shmScale δ₀ n ^ p ≤ (δ₀ ^ p) ^ (n + 1) := by
  rw [shmScale_rpow h0]
  exact pow_le_pow_of_le_one (Real.rpow_nonneg h0 _) hq1 (Nat.lt_two_pow_self)

/-- `δ_{n+N}^{(1/2)^N} = δₙ`. -/
theorem shmScale_add_rpow {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (n N : ℕ) :
    shmScale δ₀ (n + N) ^ (((1 : ℝ) / 2) ^ N) = shmScale δ₀ n := by
  have e : shmScale δ₀ (n + N) = shmScale δ₀ n ^ (2 ^ N) := by
    rw [shmScale, shmScale, pow_add, pow_mul]
  have hs : 0 ≤ shmScale δ₀ n := pow_nonneg h0 _
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hs]
  have : ((2 ^ N : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ N = 1 := by
    push_cast; rw [← mul_pow]; norm_num
  rw [this, Real.rpow_one]

/-- `δₙ^{2β} = δₙ₊₁^β`. -/
theorem shmScale_rpow_two_mul {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (n : ℕ) (β : ℝ) :
    shmScale δ₀ n ^ (2 * β) = shmScale δ₀ (n + 1) ^ β := by
  have hs : 0 ≤ shmScale δ₀ n := pow_nonneg h0 _
  rw [shmScale_succ, ← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

/-- A geometric bound: `Σₙ q^{n+1} ≤ 2q` for `0 ≤ q ≤ 1/2`. -/
theorem tsum_ofReal_pow_succ_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∑' n : ℕ, ENNReal.ofReal (q ^ (n + 1)) ≤ ENNReal.ofReal (2 * q) := by
  have hq1 : q < 1 := by linarith
  have hs : Summable fun n : ℕ => q ^ (n + 1) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq1).mul_right q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hq0 _) hs]
  apply ENNReal.ofReal_le_ofReal
  have : ∑' n : ℕ, q ^ (n + 1) = (1 - q)⁻¹ * q := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  rw [this]
  have h1 : 0 < 1 - q := by linarith
  rw [inv_mul_eq_div, div_le_iff₀ h1]
  nlinarith

/-- `Σₙ δₙ^p ≤ 2δ₀^p` when `δ₀^p ≤ 1/2`. -/
theorem tsum_shmScale_rpow_le {δ₀ : ℝ} (h0 : 0 ≤ δ₀) {p : ℝ} (hq : δ₀ ^ p ≤ 1 / 2) :
    ∑' n : ℕ, ENNReal.ofReal (shmScale δ₀ n ^ p) ≤ ENNReal.ofReal (2 * δ₀ ^ p) :=
  (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
    (shmScale_rpow_le h0 n (hq.trans (by norm_num)))).trans
    (tsum_ofReal_pow_succ_le (Real.rpow_nonneg h0 _) hq)

/-- Every `0 < r ≤ δ₀` lies in some `(δₙ₊₁, δₙ]`. -/
theorem exists_shmScale_bracket {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ < 1) {r : ℝ} (hr : 0 < r)
    (hrδ : r ≤ δ₀) : ∃ n : ℕ, shmScale δ₀ (n + 1) < r ∧ r ≤ shmScale δ₀ n := by
  classical
  have hex : ∃ n : ℕ, shmScale δ₀ (n + 1) < r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr h1
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    exact pow_le_pow_of_le_one h0.le h1.le
      ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, shmScale, pow_zero, pow_one]; exact hrδ
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact not_lt.1 this

/-- Each `Pₙ ∩ B` is covered by the first `N` of them and the differences `P_{m+N} ∩ B \ Pₘ`. -/
theorem shm_union_cover (P : ℕ → Set PlanePoint) (B : Set PlanePoint) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    P n ∩ B ⊆ (⋃ m ∈ Finset.range N, P m ∩ B) ∪ ⋃ m : ℕ, ((P (m + N) ∩ B) \ P m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hy
    by_cases hn : n < N
    · exact Or.inl (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, hy⟩)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      by_cases hym : y ∈ P m
      · exact ih m (by omega) ⟨hym, hy.2⟩
      · exact Or.inr (mem_iUnion.2 ⟨m, hy, hym⟩)

end Kolmogorov.PointToSet
