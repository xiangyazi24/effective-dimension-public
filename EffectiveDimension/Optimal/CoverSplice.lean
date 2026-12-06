/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetDimension
import EffectiveDimension.Optimal.CoverTables
import Mathlib.Data.Finset.Card

/-!
# Splicing finite-word tables into binary streams

A binary stream is modified on the separated copying blocks of
Stull's schedule. On a copying block it reads the corresponding
consecutive segment of a table; away from the blocks it retains the
donor bit at its original coordinate.

The finite-word identities record how table matches become matches
inside the splice. The prefix determination statement records the
finite information needed to determine an initial segment.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18 and the block estimates in Lemma 19.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators Topology

noncomputable section

/-- The length of the copying block at index n in Stull's schedule.
Stull, Lemmas 18 and 19. -/
def coverBlockLength (s : ℝ) (n : ℕ) : ℕ :=
  stullBlockEnd s n - stullBlockStart s n

private theorem coverTableBlockStart_mono (l : ℕ → ℕ) :
    Monotone (tableBlockStart l) := by
  intro a b hab
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      simp [tableBlockStart]
  | succ b ih =>
      by_cases h : a ≤ b
      · have hstep :
            tableBlockStart l b ≤ tableBlockStart l (b + 1) := by
          simp [tableBlockStart]
        exact (ih h).trans hstep
      · have ha : a = b + 1 := by omega
        simp [ha]

private theorem coverSplice_block_index
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    {k n : ℕ}
    (h : ∃ m : ℕ,
      stullBlockStart s m ≤ k ∧ k < stullBlockEnd s m)
    (hk : stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    Classical.choose h = n := by
  obtain ⟨hmleft, hmright⟩ := Classical.choose_spec h
  apply stullBlock_index_unique hs hsone (r := k + 1)
  · exact Nat.lt_succ_of_le hmleft
  · exact Nat.succ_le_of_lt hmright
  · exact Nat.lt_succ_of_le hk.1
  · exact Nat.succ_le_of_lt hk.2

/-- The splice reads the table at coordinates in a copying block and
reads the donor at every other coordinate. The table segment begins
at the cumulative length of the preceding table blocks. Stull,
Lemma 18, splice construction. -/
noncomputable def coverSplice
    (s : ℝ) (own T : ℕ → Bool) (k : ℕ) : Bool := by
  classical
  exact
    if h : ∃ n : ℕ,
        stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n then
      T (tableBlockStart (coverBlockLength s)
        (Classical.choose h) +
          (k - stullBlockStart s (Classical.choose h)))
    else
      own k

/-- On a copying block the splice reads the corresponding table
coordinate. Stull, Lemma 18, block convention. -/
theorem coverSplice_on_block
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T : ℕ → Bool) (n k : ℕ)
    (hk : stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    coverSplice s own T k =
      T (tableBlockStart (coverBlockLength s) n +
        (k - stullBlockStart s n)) := by
  classical
  let h : ∃ m : ℕ,
      stullBlockStart s m ≤ k ∧ k < stullBlockEnd s m :=
    ⟨n, hk⟩
  have hi : Classical.choose h = n :=
    coverSplice_block_index hs hsone h hk
  unfold coverSplice
  rw [dite_eq_left h, hi]

/-- Off the copying blocks the splice retains the donor bit at its
original coordinate. Stull, Lemma 18, splice construction. -/
theorem coverSplice_off_block
    (s : ℝ) (own T : ℕ → Bool) (k : ℕ)
    (hk : ¬ ∃ n : ℕ,
      stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    coverSplice s own T k = own k := by
  classical
  simp [coverSplice, hk]

/-- Every coordinate outside the copying blocks is an own coordinate
of the splice. Stull, Lemma 18. -/
theorem coverSplice_own_position
    (s : ℝ) (own T : ℕ → Bool) (k : ℕ)
    (hk : ¬ ∃ n : ℕ,
      stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    coverSplice s own T k = own k :=
  coverSplice_off_block s own T k hk

/-- The word of the splice on a copying block is exactly the
corresponding finite table block. Stull, Lemma 18. -/
theorem coverSplice_block_word
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T : ℕ → Bool) (n : ℕ) :
    List.ofFn (fun j : Fin (coverBlockLength s n) =>
      coverSplice s own T (stullBlockStart s n + j.val)) =
    tableBlock (coverBlockLength s) T n := by
  change
    List.ofFn (fun j : Fin (coverBlockLength s n) =>
      coverSplice s own T (stullBlockStart s n + j.val)) =
    List.ofFn (fun j : Fin (coverBlockLength s n) =>
      T (tableBlockStart (coverBlockLength s) n + j.val))
  apply List.ofFn_inj.mpr
  funext j
  have hj :
      stullBlockStart s n ≤ stullBlockStart s n + j.val ∧
      stullBlockStart s n + j.val < stullBlockEnd s n := by
    simp only [coverBlockLength]
    omega
  rw [coverSplice_on_block hs hsone own T n
    (stullBlockStart s n + j.val) hj]
  congr 1
  omega

/-- If a table block equals a donor's initial word, the splice block
equals that same initial word, and every bit in the block agrees
with the corresponding donor bit. Stull, Lemma 18, finite-word
matching. -/
theorem coverSplice_hit
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T d : ℕ → Bool) (n : ℕ)
    (hmatch :
      tableBlock (coverBlockLength s) T n =
        List.ofFn (fun j : Fin (coverBlockLength s n) => d j.val)) :
    List.ofFn (fun j : Fin (coverBlockLength s n) =>
      coverSplice s own T (stullBlockStart s n + j.val)) =
        tableInitialWord d (coverBlockLength s n) ∧
    ∀ j : ℕ, j < coverBlockLength s n →
      coverSplice s own T (stullBlockStart s n + j) = d j := by
  have hword := coverSplice_block_word hs hsone own T n
  have hinitial :
      List.ofFn (fun j : Fin (coverBlockLength s n) =>
        coverSplice s own T (stullBlockStart s n + j.val)) =
      tableInitialWord d (coverBlockLength s n) := by
    rw [hword, hmatch]
    rfl
  refine ⟨hinitial, ?_⟩
  intro j hj
  have hfun :
      (fun i : Fin (coverBlockLength s n) =>
        coverSplice s own T (stullBlockStart s n + i.val)) =
      (fun i : Fin (coverBlockLength s n) => d i.val) := by
    apply List.ofFn_inj.mp
    simpa [tableInitialWord] using hinitial
  simpa using congrFun hfun ⟨j, hj⟩

/-- A table block consisting entirely of zero bits gives a zero
copying block in the splice. Stull, Lemma 18, zero-block upper bound. -/
theorem coverSplice_zero_hit
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T : ℕ → Bool) (n : ℕ)
    (hzero :
      tableBlock (coverBlockLength s) T n =
        List.ofFn (fun _ : Fin (coverBlockLength s n) => false)) :
    ∀ j : ℕ, j < coverBlockLength s n →
      coverSplice s own T (stullBlockStart s n + j) = false := by
  have h := coverSplice_hit hs hsone own T
    (fun _ : ℕ => false) n (by
      simpa [tableInitialWord] using hzero)
  exact h.2

/-- Two splices agreeing on the donor prefix and the table prefix
determine the same stream prefix before the indicated copying block.
A block meeting that prefix must be an earlier block, and its table
coordinates lie before the cumulative start of the current table
block. Stull, Lemmas 18 and 19. -/
theorem coverSplice_prefix_determination
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own own' T T' : ℕ → Bool) (n : ℕ)
    (hown : ∀ k, k < stullBlockStart s n → own k = own' k)
    (htable : ∀ k,
      k < tableBlockStart (coverBlockLength s) n → T k = T' k) :
    ∀ k, k < stullBlockStart s n →
      coverSplice s own T k = coverSplice s own' T' k := by
  intro k hk
  by_cases hb : ∃ m : ℕ,
      stullBlockStart s m ≤ k ∧ k < stullBlockEnd s m
  · let m : ℕ := Classical.choose hb
    have hm : stullBlockStart s m ≤ k ∧ k < stullBlockEnd s m :=
      Classical.choose_spec hb
    have hmn : m < n := by
      by_contra hnot
      have hnm : n ≤ m := by omega
      have hmono :=
        (stullBlockStart_strictMono hs hsone).monotone hnm
      omega
    have hkm : k - stullBlockStart s m <
        coverBlockLength s m := by
      simp [coverBlockLength]
      omega
    have hnext :
        tableBlockStart (coverBlockLength s) (m + 1) =
          tableBlockStart (coverBlockLength s) m +
            coverBlockLength s m := rfl
    have htableMono :=
      coverTableBlockStart_mono (coverBlockLength s)
        (by omega : m + 1 ≤ n)
    have htableIndex :
        tableBlockStart (coverBlockLength s) m +
          (k - stullBlockStart s m) <
        tableBlockStart (coverBlockLength s) n := by
      calc
        tableBlockStart (coverBlockLength s) m +
            (k - stullBlockStart s m) <
          tableBlockStart (coverBlockLength s) (m + 1) := by
            rw [hnext]
            exact Nat.add_lt_add_left hkm _
        _ ≤ tableBlockStart (coverBlockLength s) n := htableMono
    rw [coverSplice_on_block hs hsone own T m k hm,
      coverSplice_on_block hs hsone own' T' m k hm]
    exact htable _ htableIndex
  · rw [coverSplice_off_block s own T k hb,
      coverSplice_off_block s own' T' k hb]
    exact hown k hk

/-- The number of copying-block coordinates below r is the cardinality
of the finite set of such coordinates. Stull, Lemma 19, block
density bookkeeping. -/
def coverBlockCount (s : ℝ) (r : ℕ) : ℕ := by
  classical
  exact
    ((Finset.range r).filter fun k =>
      ∃ n : ℕ,
        stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n).card

/-- The number of copying-block coordinates below r never exceeds
the number of all coordinates below r. Stull, Lemma 19. -/
theorem coverBlockCount_le (s : ℝ) (r : ℕ) :
    coverBlockCount s r ≤ r := by
  classical
  unfold coverBlockCount
  calc
    _ ≤ (Finset.range r).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = r := Finset.card_range r

end

end Kolmogorov.PointToSet
