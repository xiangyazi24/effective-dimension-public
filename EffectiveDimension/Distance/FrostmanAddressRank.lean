/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.QuadtreePrefixBasis
import Mathlib.Tactic

/-!
# Lexicographic ranks of quadtree prefixes

For the entropy selection argument for Fiedler–Stull, arXiv:2309.11701,
Lemma 39, the lexicographic rank records a finite address as a base-four
integer, with the digit nearest the root most significant.
-/

namespace Kolmogorov.PointToSet

open Quadtree Set

/-- The lexicographic rank of the first `n` base-four digits, with the
earliest digit most significant. -/
def frostmanAddressRank (a : Address) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * frostmanAddressRank a n + (a n).val

/-- The empty prefix has rank zero. -/
@[simp] theorem frostmanAddressRank_zero (a : Address) : frostmanAddressRank a 0 = 0 := rfl

/-- Appending a digit appends one base-four place to its rank. -/
theorem frostmanAddressRank_succ (a : Address) (n : ℕ) :
    frostmanAddressRank a (n + 1) = 4 * frostmanAddressRank a n + (a n).val := rfl

/-- There are four to the depth possible prefix ranks. -/
theorem frostmanAddressRank_lt (a : Address) (n : ℕ) : frostmanAddressRank a n < 4 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [frostmanAddressRank_succ, pow_succ]
    have hd := (a n).isLt
    omega

/-- Division by the number of descendants per block gives the coarser rank. -/
theorem frostmanAddressRank_div (a : Address) {k N : ℕ} (h : k ≤ N) :
    frostmanAddressRank a N / 4 ^ (N - k) = frostmanAddressRank a k := by
  induction N generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simp
  | succ N ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [Nat.sub_self, pow_zero, Nat.div_one]
    · have hk : k ≤ N := Nat.le_of_lt_succ hlt
      have hdiv : frostmanAddressRank a (N + 1) / 4 = frostmanAddressRank a N := by
        rw [frostmanAddressRank_succ]
        have hd := (a N).isLt
        omega
      rw [show N + 1 - k = 1 + (N - k) by omega, pow_add, pow_one,
        ← Nat.div_div_eq_div_mul, hdiv]
      exact ih hk

/-- Addresses agreeing through the specified depth have the same rank. -/
theorem frostmanAddressRank_congr {a b : Address} {n : ℕ}
    (h : ∀ j < n, a j = b j) : frostmanAddressRank a n = frostmanAddressRank b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frostmanAddressRank_succ, frostmanAddressRank_succ,
      ih (fun j hj => h j (hj.trans_le (Nat.le_succ _))), h n (Nat.lt_succ_self _)]

/-- A rank uniquely specifies every preceding digit. -/
theorem frostmanAddressRank_injective_prefix {a b : Address} {n : ℕ}
    (h : frostmanAddressRank a n = frostmanAddressRank b n) : ∀ j < n, a j = b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [frostmanAddressRank_succ, frostmanAddressRank_succ] at h
    have ha := (a n).isLt
    have hb := (b n).isLt
    have hr : frostmanAddressRank a n = frostmanAddressRank b n := by omega
    have hd : a n = b n := Fin.ext (by omega)
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact ih hr j hlt
    · exact hd

/-- A word cylinder is the fibre of its prefix rank. -/
theorem mem_wordCell_iff_frostmanAddressRank {a : Address} {w : Word} :
    a ∈ wordCell w ↔ frostmanAddressRank a w.1 = frostmanAddressRank (extend w) w.1 := by
  constructor
  · intro ha
    exact frostmanAddressRank_congr fun j hj => (ha ⟨j, hj⟩).trans (extend_mem w ⟨j, hj⟩).symm
  · intro ha j
    exact (frostmanAddressRank_injective_prefix ha j.val j.isLt).trans (extend_mem w j)

private def frostmanRankAddress : ℕ → ℕ → Address
  | 0, _ => fun _ => 0
  | n + 1, i => Function.update (frostmanRankAddress n (i / 4)) n ⟨i % 4, Nat.mod_lt _ (by decide)⟩

private theorem frostmanAddressRank_rankAddress {n i : ℕ} (hi : i < 4 ^ n) :
    frostmanAddressRank (frostmanRankAddress n i) n = i := by
  induction n generalizing i with
  | zero =>
    rw [frostmanAddressRank_zero]
    simp only [pow_zero] at hi
    omega
  | succ n ih =>
    rw [frostmanAddressRank_succ]
    have hr : frostmanAddressRank (frostmanRankAddress (n + 1) i) n =
        frostmanAddressRank (frostmanRankAddress n (i / 4)) n := by
      apply frostmanAddressRank_congr
      intro j hj
      rw [frostmanRankAddress, Function.update_of_ne hj.ne]
    have hd : (frostmanRankAddress (n + 1) i n).val = i % 4 := by
      rw [frostmanRankAddress, Function.update_self]
    have hi' : i / 4 < 4 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at hi)
    rw [hr, hd, ih hi']
    exact Nat.div_add_mod i 4

/-- The word with the given lexicographic rank at depth `n`. -/
def frostmanRankWord (n : ℕ) (i : Fin (4 ^ n)) : Word :=
  ⟨n, fun j => frostmanRankAddress n i.val j.val⟩

/-- Decoding a rank at depth n gives a word of length n. -/
@[simp] theorem frostmanRankWord_depth (n : ℕ) (i : Fin (4 ^ n)) : (frostmanRankWord n i).1 = n := rfl

/-- Encoding the decoded word returns the given rank. -/
theorem frostmanAddressRank_rankWord (n : ℕ) (i : Fin (4 ^ n)) :
    frostmanAddressRank (extend (frostmanRankWord n i)) n = i.val := by
  have hr : frostmanAddressRank (extend (frostmanRankWord n i)) n =
      frostmanAddressRank (frostmanRankAddress n i.val) n := by
    apply frostmanAddressRank_congr
    intro j hj
    exact extend_mem (frostmanRankWord n i) ⟨j, hj⟩
  exact hr.trans (frostmanAddressRank_rankAddress i.isLt)

/-- The cylinder of the decoded word consists of the addresses of the given rank. -/
theorem wordCell_frostmanRankWord (n : ℕ) (i : Fin (4 ^ n)) :
    wordCell (frostmanRankWord n i) = {a | frostmanAddressRank a n = i.val} := by
  ext a
  rw [mem_wordCell_iff_frostmanAddressRank, frostmanRankWord_depth, frostmanAddressRank_rankWord]
  rfl

end Kolmogorov.PointToSet
