/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.MeagerCoveringHypothesis
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite-word tables for the simultaneous matching argument

A table is a binary stream divided into consecutive blocks whose lengths
are prescribed by a sequence of natural numbers. The matching property
requires each donor's initial word to occur at arbitrarily late blocks.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18; simultaneous finite-word matching in the category argument.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators Topology

/-- The starting coordinate of block n in a table with block lengths l.
The blocks are consecutive and use zero-based half-open intervals.
Stull, Lemma 18, finite-word table selection. -/
def tableBlockStart (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tableBlockStart l n + l n

/-- The finite word in block n of the binary table T. The word consists
of the l n consecutive coordinates beginning at tableBlockStart l n.
Stull, Lemma 18, finite-word table selection. -/
def tableBlock (l : ℕ → ℕ) (T : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun j : Fin (l n) => T (tableBlockStart l n + j.val)

/-- The initial word of length m in a binary stream, represented as a
finite list. Stull, Lemma 18, donor-prefix convention. -/
def tableInitialWord (d : ℕ → Bool) (m : ℕ) : List Bool :=
  List.ofFn fun j : Fin m => d j.val

/-- The table block has exactly the prescribed length. Stull, Lemma 18. -/
theorem tableBlock_length (l : ℕ → ℕ) (T : ℕ → Bool) (n : ℕ) :
    (tableBlock l T n).length = l n := by
  simp [tableBlock]

/-- The donor initial word has the prescribed length. Stull, Lemma 18. -/
theorem tableInitialWord_length (d : ℕ → Bool) (m : ℕ) :
    (tableInitialWord d m).length = m := by
  simp [tableInitialWord]

/-- A zero-length table block is the empty word, so it matches every
donor's zero-length initial word. Stull, Lemma 18. -/
theorem tableBlock_zero_length
    (l : ℕ → ℕ) (T d : ℕ → Bool) (n : ℕ) (hn : l n = 0) :
    tableBlock l T n = tableInitialWord d (l n) := by
  simp [tableBlock, tableInitialWord, hn]

/-- The starting coordinate is the sum of all preceding block lengths.
Stull, Lemma 18, consecutive table-block convention. -/
theorem tableBlockStart_eq_sum (l : ℕ → ℕ) (n : ℕ) :
    tableBlockStart l n = ∑ i ∈ Finset.range n, l i := by
  induction n with
  | zero => simp [tableBlockStart]
  | succ n ih =>
      rw [tableBlockStart, ih, Finset.sum_range_succ]

/-- The table-hitting requirement: for a donor `d` and a threshold `N`, the
set of tables whose block `n > N` equals the initial word of `d`. -/
def hitSet (l : ℕ → ℕ) (d : ℕ → Bool) (N : ℕ) : Set (ℕ → Bool) :=
  {T | ∃ n > N, tableBlock l T n = tableInitialWord d (l n)}

private theorem tableBlockStart_mono (l : ℕ → ℕ) :
    Monotone (tableBlockStart l) := by
  intro a b hab
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      simp [tableBlockStart]
  | succ b ih =>
      by_cases h : a ≤ b
      · have hstep : tableBlockStart l b ≤ tableBlockStart l (b + 1) := by
          simp [tableBlockStart]
        exact (ih h).trans hstep
      · have ha : a = b + 1 := by omega
        simp [ha]

/-- Infinitely many positive block lengths force the block starts to be
unbounded. Stull, Lemma 18, finite-word table selection. -/
theorem tableBlockStart_unbounded (l : ℕ → ℕ)
    (hpos : ∀ m, ∃ n ≥ m, 0 < l n) :
    ∀ m L, ∃ n ≥ m, L ≤ tableBlockStart l n := by
  intro m L
  induction L generalizing m with
  | zero =>
      exact ⟨m, le_rfl, Nat.zero_le _⟩
  | succ L ih =>
      obtain ⟨n, hmn, hL⟩ := ih m
      obtain ⟨k, hnk, hk⟩ := hpos n
      refine ⟨k + 1, ?_, ?_⟩
      · omega
      · have hmono := tableBlockStart_mono l hnk
        have hstep :
            tableBlockStart l (k + 1) =
              tableBlockStart l k + l k := rfl
        rw [hstep]
        omega

/-- Every family of countably many dense open subsets of Cantor space
meets, so the covering hypothesis holds at `ℵ₁`. -/
theorem meagerCoveringAtLeast_aleph1 :
    MeagerCoveringAtLeast (Cardinal.aleph 1) := by
  intro S hS hFamily
  have : BaireSpace (ℕ → Bool) := inferInstance
  have hCount : S.Countable :=
    (Cardinal.mk_le_aleph0_iff).1
      ((Cardinal.lt_aleph_one_iff).1 hS)
  have hDense : Dense (Set.sInter S) :=
    dense_sInter_of_isOpen
      (fun U hU => (hFamily U hU).1)
      hCount
      (fun U hU => (hFamily U hU).2)
  have hNonempty : (Set.sInter S).Nonempty := by
    simpa using
      (dense_iff_inter_open.mp hDense) Set.univ isOpen_univ
        ⟨(fun _ : ℕ => false), Set.mem_univ _⟩
  exact hNonempty

/-- Under the continuum hypothesis the covering hypothesis holds at the
cardinality of Cantor space. -/
theorem meagerCoveringAtLeast_of_continuum_eq_aleph1
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    MeagerCoveringAtLeast (Cardinal.mk (ℕ → Bool)) := by
  have hcard : Cardinal.mk (ℕ → Bool) = Cardinal.aleph 1 := by
    calc
      Cardinal.mk (ℕ → Bool) = 2 ^ Cardinal.aleph0 := by
        rw [Cardinal.mk_arrow, Cardinal.mk_bool]
        simp
      _ = Cardinal.mk ℝ := by
        rw [Cardinal.two_power_aleph0, Cardinal.mk_real]
      _ = Cardinal.aleph 1 := CH
  exact MeagerCoveringAtLeast.mono hcard.le
    meagerCoveringAtLeast_aleph1

/-- The requirement set is open. -/
theorem isOpen_hitSet (l : ℕ → ℕ) (d : ℕ → Bool) (N : ℕ) :
    IsOpen (hitSet l d N) := by
  have hEq (n : ℕ) :
      {T : ℕ → Bool |
        tableBlock l T n = tableInitialWord d (l n)} =
      ⋂ j : Fin (l n),
        {T : ℕ → Bool |
          T (tableBlockStart l n + j.val) = d j.val} := by
    ext T
    simp [tableBlock, tableInitialWord, List.ofFn_inj, funext_iff]
  have hOpen (n : ℕ) :
      IsOpen ({T : ℕ → Bool |
        tableBlock l T n = tableInitialWord d (l n)} : Set (ℕ → Bool)) := by
    rw [hEq n]
    exact isOpen_iInter_of_finite fun j => by
      have hc : Continuous
          (fun T : ℕ → Bool => T (tableBlockStart l n + j.val)) :=
        continuous_apply _
      convert hc.isOpen_preimage {d j.val}
        (isOpen_discrete ({d j.val} : Set Bool)) using 1
      ext T
      simp
  have hUnion :
      hitSet l d N =
        ⋃ n : {n : ℕ // n > N},
          {T : ℕ → Bool |
            tableBlock l T n.val = tableInitialWord d (l n.val)} := by
    ext T
    simp [hitSet]
  rw [hUnion]
  exact isOpen_iUnion fun n => hOpen n.val

/-- The requirement set is dense when the block lengths are positive
infinitely often. -/
theorem dense_hitSet (l : ℕ → ℕ) (hpos : ∀ m, ∃ n ≥ m, 0 < l n)
    (d : ℕ → Bool) (N : ℕ) :
    Dense (hitSet l d N) := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨T0, hT0⟩ := hUne
  obtain ⟨I, u, hu, hIU⟩ := (isOpen_pi_iff.mp hU) T0 hT0
  let L : ℕ := (∑ i ∈ I, i) + 1
  have hIbound : ∀ k, k ∈ I → k < L := by
    intro k hk
    have hle : k ≤ ∑ i ∈ I, i :=
      Finset.single_le_sum (fun i hi => Nat.zero_le i) hk
    dsimp [L]
    omega
  obtain ⟨n, hnstart, hstart⟩ :=
    tableBlockStart_unbounded l hpos (N + 1) L
  have hn : n > N := by omega
  let T1 : ℕ → Bool := fun k =>
    if h : tableBlockStart l n ≤ k ∧
        k < tableBlockStart l n + l n then
      d (k - tableBlockStart l n)
    else
      T0 k
  have hmatch : tableBlock l T1 n = tableInitialWord d (l n) := by
    change
      List.ofFn (fun j : Fin (l n) =>
        T1 (tableBlockStart l n + j.val)) =
      List.ofFn (fun j : Fin (l n) => d j.val)
    apply List.ofFn_inj.mpr
    funext j
    have hjval : j.val < l n := j.isLt
    have hj :
        tableBlockStart l n ≤ tableBlockStart l n + j.val ∧
        tableBlockStart l n + j.val <
          tableBlockStart l n + l n := by
      omega
    simp [T1, hj]
  have hsame (k : ℕ) (hk : k < L) : T1 k = T0 k := by
    have hfalse :
        ¬ (tableBlockStart l n ≤ k ∧
          k < tableBlockStart l n + l n) := by
      omega
    simp [T1, hfalse]
  have hT1I : T1 ∈ (I : Set ℕ).pi u := by
    change ∀ k ∈ I, T1 k ∈ u k
    intro k hk
    rw [hsame k (hIbound k hk)]
    exact (hu k hk).2
  have hT1U : T1 ∈ U := hIU hT1I
  have hT1hit : T1 ∈ hitSet l d N := by
    change ∃ n > N,
      tableBlock l T1 n = tableInitialWord d (l n)
    exact ⟨n, hn, hmatch⟩
  exact ⟨T1, hT1U, hT1hit⟩

/-- Fewer than `κ` donors admit one table hitting each of them in
arbitrarily late blocks, when fewer than `κ` dense open sets always
meet. -/
theorem exists_hitting_table {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hcov : MeagerCoveringAtLeast κ)
    (l : ℕ → ℕ) (hpos : ∀ m, ∃ n ≥ m, 0 < l n)
    (D : Set (ℕ → Bool)) (hD : Cardinal.mk D < κ) :
    ∃ T : ℕ → Bool, ∀ d ∈ D, ∀ N : ℕ,
      ∃ n > N, tableBlock l T n = tableInitialWord d (l n) := by
  let f : D × ℕ → Set (ℕ → Bool) :=
    fun p => hitSet l p.1 p.2
  let S : Set (Set (ℕ → Bool)) := Set.range f
  have hprod : Cardinal.mk (D × ℕ) < κ := by
    calc
      Cardinal.mk (D × ℕ) = Cardinal.mk D * Cardinal.mk ℕ := by simp
      _ < κ := Cardinal.mul_lt_of_lt hκ.le hD (by simpa using hκ)
  have hS : Cardinal.mk S < κ := by
    dsimp only [S]
    exact lt_of_le_of_lt Cardinal.mk_range_le hprod
  have hFamily : ∀ U ∈ S, IsOpen U ∧ Dense U := by
    intro U hU
    change U ∈ Set.range f at hU
    rcases hU with ⟨p, rfl⟩
    exact ⟨isOpen_hitSet l p.1 p.2,
      dense_hitSet l hpos p.1 p.2⟩
  obtain ⟨T, hT⟩ := hcov S hS hFamily
  refine ⟨T, ?_⟩
  intro d hd N
  have hhit : hitSet l d N ∈ S := by
    change hitSet l d N ∈ Set.range f
    exact ⟨(⟨d, hd⟩, N), rfl⟩
  have hmem : T ∈ hitSet l d N :=
    (Set.mem_sInter.mp hT) (hitSet l d N) hhit
  change ∃ n > N, tableBlock l T n = tableInitialWord d (l n)
  exact hmem

/-- The same with the zero stream added to the donors. -/
theorem exists_hitting_table_zero {κ : Cardinal}
    (hκ : Cardinal.aleph0 < κ) (hcov : MeagerCoveringAtLeast κ)
    (l : ℕ → ℕ) (hpos : ∀ m, ∃ n ≥ m, 0 < l n)
    (D : Set (ℕ → Bool)) (hD : Cardinal.mk D < κ) :
    ∃ T : ℕ → Bool, ∀ d ∈ insert (fun _ => false) D, ∀ N : ℕ,
      ∃ n > N, tableBlock l T n = tableInitialWord d (l n) := by
  have hD' :
      Cardinal.mk (↥(insert (fun _ : ℕ => false) D : Set (ℕ → Bool))) < κ := by
    calc
      Cardinal.mk (↥(insert (fun _ : ℕ => false) D : Set (ℕ → Bool))) ≤
          Cardinal.mk D + 1 :=
        Cardinal.mk_insert_le
      _ < κ := Cardinal.add_one_lt_of_lt hκ.le hD
  exact exists_hitting_table hκ hcov l hpos
    (insert (fun _ : ℕ => false) D) hD'

end Kolmogorov.PointToSet
