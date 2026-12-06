/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.SparseBinary
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic

namespace Kolmogorov.PointToSet

open Classical

noncomputable section

/-- The initial endpoint of the sparse binary block schedule is zero.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
@[simp] theorem hamelBlockEndpoint_zero :
    hamelBlockEndpoint 0 = 0 := by
  simp [hamelBlockEndpoint]

/-- The first positive endpoint of the sparse binary block schedule is one.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
@[simp] theorem hamelBlockEndpoint_one :
    hamelBlockEndpoint 1 = 1 := by
  simp [hamelBlockEndpoint]

/-- The endpoint schedule is strictly increasing on all natural block indices,
including the initial step from index zero to index one.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem hamelBlockEndpoint_strictMono :
    StrictMono hamelBlockEndpoint := by
  have hsucc : ∀ n : ℕ,
      hamelBlockEndpoint n < hamelBlockEndpoint (n + 1) := by
    intro n
    have hsquare : n ^ 2 < (n + 1) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide : 2 ≠ 0)
    have hpower : 2 ^ (n ^ 2) < 2 ^ ((n + 1) ^ 2) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hsquare
    have hpos : 0 < 2 ^ (n ^ 2) := Nat.pow_pos (by decide : 0 < 2)
    change 2 ^ (n ^ 2) - 1 < 2 ^ ((n + 1) ^ 2) - 1
    omega
  intro a b hab
  revert a
  induction b with
  | zero =>
      intro a ha
      omega
  | succ b ih =>
      intro a ha
      by_cases heq : a = b
      · subst a
        exact hsucc b
      · have ha' : a < b := by omega
        exact lt_trans (ih ha') (hsucc b)

/-- Every endpoint is at least its block index.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
private theorem hamelBlockEndpoint_ge (k : ℕ) :
    k ≤ hamelBlockEndpoint k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hs :
          hamelBlockEndpoint k < hamelBlockEndpoint (k + 1) :=
        hamelBlockEndpoint_strictMono (Nat.lt_succ_self k)
      omega

/-- Every natural position belongs to at least one half-open block
\([m_k,m_{k+1})\).
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
private theorem hamelBlock_exists (i : ℕ) :
    ∃ k : ℕ,
      hamelBlockEndpoint k ≤ i ∧
      i < hamelBlockEndpoint (k + 1) := by
  have hbound : i < hamelBlockEndpoint (i + 1) := by
    have hge := hamelBlockEndpoint_ge (i + 1)
    omega
  let p : ℕ → Prop := fun n => i < hamelBlockEndpoint (n + 1)
  have hp : ∃ n, p n := ⟨i, hbound⟩
  have hstart : hamelBlockEndpoint (Nat.find hp) ≤ i := by
    by_cases hz : Nat.find hp = 0
    · rw [hz]
      simp
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [hn]
      apply Nat.le_of_not_gt
      intro hi
      have hmin : Nat.find hp ≤ n := Nat.find_min' hp hi
      rw [hn] at hmin
      omega
  exact ⟨Nat.find hp, hstart, Nat.find_spec hp⟩

/-- Each position lies in exactly one half-open block
\([m_k,m_{k+1})\); in particular the block index is unique.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem hamelBlock_existsUnique (i : ℕ) :
    ∃! k : ℕ,
      hamelBlockEndpoint k ≤ i ∧
      i < hamelBlockEndpoint (k + 1) := by
  obtain ⟨k, hk₁, hk₂⟩ := hamelBlock_exists i
  refine ⟨k, ⟨hk₁, hk₂⟩, ?_⟩
  intro l hl
  by_contra hne
  have hlt : k < l ∨ l < k := by omega
  rcases hlt with hkl | hlk
  · have hmono :
        hamelBlockEndpoint (k + 1) ≤ hamelBlockEndpoint l :=
      hamelBlockEndpoint_strictMono.monotone (by omega)
    omega
  · have hmono :
        hamelBlockEndpoint (l + 1) ≤ hamelBlockEndpoint k :=
      hamelBlockEndpoint_strictMono.monotone (by omega)
    omega

/-- The unique index of the half-open block containing a position.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
def hamelBlockIndex (i : ℕ) : ℕ :=
  Classical.choose (hamelBlock_existsUnique i)

/-- The block index places a position between its two consecutive endpoints.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem hamelBlockIndex_spec (i : ℕ) :
    hamelBlockEndpoint (hamelBlockIndex i) ≤ i ∧
    i < hamelBlockEndpoint (hamelBlockIndex i + 1) :=
  (Classical.choose_spec (hamelBlock_existsUnique i)).1

/-- Membership in a mask is equivalent to the parity of the unique block
index containing the position.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem mem_hamelMask_iff (i : ℕ) (j : Fin 2) :
    i ∈ hamelMask j ↔ hamelBlockIndex i % 2 = j.val := by
  constructor
  · intro hi
    change ∃ k : ℕ,
      hamelBlockEndpoint k ≤ i ∧
      i < hamelBlockEndpoint (k + 1) ∧
      k % 2 = j.val at hi
    rcases hi with ⟨k, hk₁, hk₂, hk₃⟩
    have heq : k = hamelBlockIndex i :=
      (Classical.choose_spec (hamelBlock_existsUnique i)).2 k ⟨hk₁, hk₂⟩
    simpa [heq] using hk₃
  · intro h
    change ∃ k : ℕ,
      hamelBlockEndpoint k ≤ i ∧
      i < hamelBlockEndpoint (k + 1) ∧
      k % 2 = j.val
    exact ⟨hamelBlockIndex i, (hamelBlockIndex_spec i).1,
      (hamelBlockIndex_spec i).2, h⟩

/-- The two alternating sparse binary masks are disjoint.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem hamelMask_disjoint :
    hamelMask 0 ∩ hamelMask 1 = ∅ := by
  ext i
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro hi
  have h0 :
      hamelBlockIndex i % 2 = (0 : Fin 2).val :=
    (mem_hamelMask_iff i (0 : Fin 2)).mp hi.1
  have h1 :
      hamelBlockIndex i % 2 = (1 : Fin 2).val :=
    (mem_hamelMask_iff i (1 : Fin 2)).mp hi.2
  omega

/-- The two alternating sparse binary masks cover all natural positions.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem hamelMask_union :
    hamelMask 0 ∪ hamelMask 1 = Set.univ := by
  ext i
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : hamelBlockIndex i % 2 = 0
  · exact Or.inl ((mem_hamelMask_iff i (0 : Fin 2)).2 h)
  · exact Or.inr ((mem_hamelMask_iff i (1 : Fin 2)).2 (by omega))

/-- If the final block index has parity different from the mask, then the
mask occupies at most the first \(m_k\) positions below \(m_{k+1}\).
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem card_hamelMask_range_le {j : Fin 2} {k : ℕ}
    (hk : k % 2 ≠ j.val) :
    ((Finset.range (hamelBlockEndpoint (k + 1))).filter
      (· ∈ hamelMask j)).card ≤ hamelBlockEndpoint k := by
  have hsubset :
      ((Finset.range (hamelBlockEndpoint (k + 1))).filter
        (· ∈ hamelMask j)) ⊆ Finset.range (hamelBlockEndpoint k) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hirange, himask⟩
    have hirange' : i < hamelBlockEndpoint (k + 1) :=
      Finset.mem_range.mp hirange
    have hidx := hamelBlockIndex_spec i
    have hpar := (mem_hamelMask_iff i j).mp himask
    have hidx_le : hamelBlockIndex i ≤ k := by
      by_contra hnot
      have hlt : k < hamelBlockIndex i := Nat.lt_of_not_ge hnot
      have hmono :
          hamelBlockEndpoint (k + 1) ≤ hamelBlockEndpoint (hamelBlockIndex i) :=
        hamelBlockEndpoint_strictMono.monotone (by omega)
      omega
    have hidx_lt : hamelBlockIndex i < k := by
      by_contra hnot
      have hle : k ≤ hamelBlockIndex i := Nat.le_of_not_gt hnot
      have heq : hamelBlockIndex i = k := Nat.le_antisymm hidx_le hle
      exact hk (by simpa [heq] using hpar)
    have hmono :
        hamelBlockEndpoint (hamelBlockIndex i + 1) ≤ hamelBlockEndpoint k :=
      hamelBlockEndpoint_strictMono.monotone (by omega)
    exact Finset.mem_range.mpr (lt_of_lt_of_le hidx.2 hmono)
  calc
    ((Finset.range (hamelBlockEndpoint (k + 1))).filter
      (· ∈ hamelMask j)).card ≤
        (Finset.range (hamelBlockEndpoint k)).card :=
      Finset.card_le_card hsubset
    _ = hamelBlockEndpoint k := by simp

/-- For an even block index, the odd mask has at most \(m_k\) positions
below \(m_{k+1}\).
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem card_hamelMask_one_range_le_of_even {k : ℕ}
    (hk : k % 2 = 0) :
    ((Finset.range (hamelBlockEndpoint (k + 1))).filter
      (· ∈ hamelMask 1)).card ≤ hamelBlockEndpoint k := by
  apply card_hamelMask_range_le
  change k % 2 ≠ 1
  omega

/-- For an odd block index, the even mask has at most \(m_k\) positions
below \(m_{k+1}\).
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
theorem card_hamelMask_zero_range_le_of_odd {k : ℕ}
    (hk : k % 2 = 1) :
    ((Finset.range (hamelBlockEndpoint (k + 1))).filter
      (· ∈ hamelMask 0)).card ≤ hamelBlockEndpoint k := by
  apply card_hamelMask_range_le
  change k % 2 ≠ 0
  omega

end

end Kolmogorov.PointToSet
