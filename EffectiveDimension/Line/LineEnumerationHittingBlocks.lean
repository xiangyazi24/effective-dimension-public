/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationHittingSets

/-!
# Counts over aligned blocks of a finite enumeration

Lutz and Stull, *Bounding the dimension of points on a line*,
arXiv:1612.00143v3, Lemma 6. Aligned dyadic blocks already completed by a
finite prefix have total length at most the prefix length at each level.
A query with many compatible positions must be frequent in a completed block.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators

/-- Two-sided bounds for rounding the number of sampling rounds up.
The completed-block selector uses `m / d + 1` rounds when `d ≤ m`.
Lutz–Stull, arXiv:1612.00143v3, Lemma 6, block budget. -/
theorem lineHitting_round_budget (m d : ℕ) (hd : 0 < d) (hdm : d ≤ m) :
    m ≤ (m / d + 1) * d ∧ d * (m / d + 1) ≤ 2 * m := by
  have hRem := Nat.mod_lt m hd
  have hRound := Nat.mod_add_div m d
  rw [Nat.mul_comm d (m / d)] at hRound
  constructor
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (m / d)]
    omega

/-- The threshold determined by the desired total frequency and the
number of levels gives a strict pigeonhole bound on the missed positions.
Lutz–Stull, arXiv:1612.00143v3, Lemma 6, block frequency. -/
theorem lineHitting_threshold_bounds (F K : ℕ) (hF : 0 < F) :
    (K + 1) * (((F - 1) / (K + 1) + 1) - 1) < F ∧
      F ≤ (K + 1) * ((F - 1) / (K + 1) + 1) := by
  let D := K + 1
  let n := (F - 1) / D
  have hD : 0 < D := Nat.succ_pos K
  have hRem := Nat.mod_lt (F - 1) hD
  have hRound := Nat.mod_add_div (F - 1) D
  change (F - 1) % D + D * n = F - 1 at hRound
  change D * ((n + 1) - 1) < F ∧ F ≤ D * (n + 1)
  constructor
  · rw [Nat.add_sub_cancel]
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The weighted union count yields its exponential budget after removing
the frequency threshold. Lutz–Stull, arXiv:1612.00143v3, Lemma 6. -/
theorem lineHitting_unweight_card_bound (K ell N d L count : ℕ)
    (hell : ell ≤ K) (hN : N ≤ 2 ^ K) (hd : 2 ^ ell ≤ (K + 1) * d)
    (hCount : d * count ≤ 2 * L * (K + 1) * N) :
    count ≤ 2 * L * (K + 1) ^ 2 * 2 ^ (K - ell) := by
  have h := calc
    2 ^ ell * count ≤ ((K + 1) * d) * count := Nat.mul_le_mul_right count hd
    _ = (K + 1) * (d * count) := Nat.mul_assoc _ _ _
    _ ≤ (K + 1) * (2 * L * (K + 1) * N) := Nat.mul_le_mul_left _ hCount
    _ ≤ (K + 1) * (2 * L * (K + 1) * 2 ^ K) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)
    _ = 2 ^ ell * (2 * L * (K + 1) ^ 2 * 2 ^ (K - ell)) := by
      have hPower : 2 ^ ell * 2 ^ (K - ell) = 2 ^ K := by
        rw [← pow_add, Nat.add_sub_of_le hell]
      rw [← hPower]
      ring
  exact (mul_le_mul_iff_of_pos_left (pow_pos (by decide : 0 < (2 : ℕ)) ell)).mp h

/-- The union of the block selectors at every completed level has the
expected total weighted cardinality. A fixed level spends at most the
prefix length once. Lutz–Stull, arXiv:1612.00143v3, Lemma 6. -/
theorem lineHitting_completed_blocks_card {B : Type*} [DecidableEq B]
    (N K d L : ℕ) (chosen : ℕ → ℕ → Finset B)
    (hSize : ∀ h ≤ K, ∀ j < N / 2 ^ h,
      d * (chosen h j).card ≤ 2 * L * 2 ^ h) :
    d * ((Finset.range (K + 1)).biUnion
      (fun h => (Finset.range (N / 2 ^ h)).biUnion (chosen h))).card ≤
      2 * L * (K + 1) * N := by
  let S (h : ℕ) := (Finset.range (N / 2 ^ h)).biUnion (chosen h)
  have hLevel (h : ℕ) (hh : h ≤ K) : d * (S h).card ≤ 2 * L * N := by
    calc
      _ ≤ d * ∑ j ∈ Finset.range (N / 2 ^ h), (chosen h j).card :=
        Nat.mul_le_mul_left d Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (N / 2 ^ h), d * (chosen h j).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _j ∈ Finset.range (N / 2 ^ h), 2 * L * 2 ^ h :=
        Finset.sum_le_sum fun j hj => hSize h hh j (Finset.mem_range.mp hj)
      _ = 2 * L * ((N / 2 ^ h) * 2 ^ h) := by simp; ring
      _ ≤ 2 * L * N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  calc
    _ ≤ d * ∑ h ∈ Finset.range (K + 1), (S h).card :=
      Nat.mul_le_mul_left d Finset.card_biUnion_le
    _ = ∑ h ∈ Finset.range (K + 1), d * (S h).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _h ∈ Finset.range (K + 1), 2 * L * N :=
      Finset.sum_le_sum fun h hh => hLevel h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
    _ = _ := by simp; ring

private theorem lineHitting_sparse_list_count {B : Type*} (p : B → Bool)
    (K b : ℕ) (buf : List B) (hN : buf.length ≤ 2 ^ K)
    (hLocal : ∀ h ≤ K, ∀ j, (j + 1) * 2 ^ h ≤ buf.length →
      (((buf.drop (j * 2 ^ h)).take (2 ^ h)).filter p).length ≤ b) :
    (buf.filter p).length ≤ (K + 1) * b := by
  induction K generalizing buf with
  | zero =>
      cases buf with
      | nil => simp
      | cons x xs =>
          have hn : xs.length = 0 := by
            simp only [List.length_cons, pow_zero] at hN
            omega
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero hn
          subst xs
          have hFirst := hLocal 0 le_rfl 0 (by simp)
          change ([x].filter p).length ≤ b at hFirst
          simpa only [zero_add, one_mul] using hFirst
  | succ K ih =>
      have hLower (h : ℕ) (hh : h ≤ K) : h ≤ K + 1 := hh.trans (Nat.le_succ _)
      by_cases hHalf : buf.length ≤ 2 ^ K
      · have step := ih buf hHalf fun h hh j hj => hLocal h (hLower h hh) j hj
        exact step.trans (Nat.mul_le_mul_right b (Nat.le_succ _))
      · let H : ℕ := 2 ^ K
        have hH : H ≤ buf.length := le_of_lt (lt_of_not_ge hHalf)
        have hRest : (buf.drop H).length ≤ 2 ^ K := by
          rw [pow_succ] at hN
          rw [List.length_drop]
          change buf.length ≤ H * 2 at hN
          change buf.length - H ≤ H
          omega
        have hFirst : ((buf.take H).filter p).length ≤ b := by
          simpa only [zero_add, one_mul, zero_mul, List.drop_zero] using
            hLocal K (Nat.le_succ _) 0 (by simpa only [zero_add, one_mul] using hH)
        have hSecond : ((buf.drop H).filter p).length ≤ (K + 1) * b := by
          apply ih (buf.drop H) hRest
          intro h hh j hj
          let t := 2 ^ (K - h)
          have hAligned : H = t * 2 ^ h := by
            change 2 ^ K = 2 ^ (K - h) * 2 ^ h
            calc
              _ = 2 ^ ((K - h) + h) := by rw [Nat.sub_add_cancel hh]
              _ = _ := pow_add _ _ _
          have hStart : (t + j) * 2 ^ h = H + j * 2 ^ h := by
            rw [Nat.add_mul, ← hAligned]
          have hEnd : (t + j + 1) * 2 ^ h = H + (j + 1) * 2 ^ h := by
            rw [show t + j + 1 = t + (j + 1) by omega, Nat.add_mul, ← hAligned]
          have hj' : (t + j + 1) * 2 ^ h ≤ buf.length := by
            rw [List.length_drop] at hj
            rw [hEnd]
            omega
          have h := hLocal h (hLower h hh) (t + j) hj'
          simpa only [List.drop_drop, hStart] using h
        have hsplit := congrArg (fun xs : List B => (xs.filter p).length)
          (List.take_append_drop H buf).symm
        rw [List.filter_append, List.length_append] at hsplit
        rw [hsplit]
        calc
          _ ≤ b + (K + 1) * b := Nat.add_le_add hFirst hSecond
          _ = _ := by ring

/-- If a query has more than `(K+1)*(d-1)` compatible positions in a
prefix of length at most `2^K`, at least one completed aligned block
through level `K` has at least `d` compatible positions. The bound
allows the final prefix length to be unknown to the enumerator.
Lutz–Stull, arXiv:1612.00143v3, Lemma 6. -/
theorem lineHitting_dense_completed_block {B : Type*} (p : B → Bool)
    (K d : ℕ) (buf : List B) (hN : buf.length ≤ 2 ^ K)
    (hDense : (K + 1) * (d - 1) < (buf.filter p).length) :
    ∃ h ≤ K, ∃ j, (j + 1) * 2 ^ h ≤ buf.length ∧
      d ≤ (((buf.drop (j * 2 ^ h)).take (2 ^ h)).filter p).length := by
  classical
  by_contra hMiss
  have hSparse : ∀ h ≤ K, ∀ j, (j + 1) * 2 ^ h ≤ buf.length →
      (((buf.drop (j * 2 ^ h)).take (2 ^ h)).filter p).length ≤ d - 1 := by
    intro h hh j hEnd
    have hBound : ¬ d ≤ (((buf.drop (j * 2 ^ h)).take (2 ^ h)).filter p).length := by
      intro hFound
      exact hMiss ⟨h, hh, j, hEnd, hFound⟩
    omega
  exact (not_lt_of_ge (lineHitting_sparse_list_count p K (d - 1) buf hN hSparse)) hDense

end Kolmogorov.PointToSet
