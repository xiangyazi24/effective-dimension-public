/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Joins
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Encodable.Basic

/-!
# Countable predecessor joins for transfinite oracle constructions

A well-ordered index type with countable initial segments has an explicit
natural-number code for each predecessor. Each stage can join all earlier
oracle components into one subset of the natural numbers.

The well-order assumption is essential: a well-founded relation with
countable predecessor sets need not be a linear order.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18 and Theorem 25.
-/

namespace Kolmogorov.PointToSet

open scoped Computability
open Classical

universe u

/-- A well-order together with a covering enumeration of each proper
initial segment. The indexed predecessors are the data required for the
countable oracle joins in Stull, Lemma 18 and Theorem 25. -/
structure CountablePredecessorOrder (α : Type u) where
  r : α → α → Prop
  wellFounded : WellFounded r
  isWellOrder : IsWellOrder α r
  predecessorCode : ∀ a : α, ℕ → Option {b : α // r b a}
  predecessorCode_complete :
    ∀ (a : α) (b : {b : α // r b a}),
      ∃ n : ℕ, predecessorCode a n = some b

private noncomputable def predecessorIndex {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) : ℕ :=
  Classical.choose (O.predecessorCode_complete a b)

private theorem predecessorIndex_injective {α : Type u}
    (O : CountablePredecessorOrder α) (a : α) :
    Function.Injective (predecessorIndex O a) := by
  intro b c hbc
  have hb :
      O.predecessorCode a (predecessorIndex O a b) = some b :=
    Classical.choose_spec (O.predecessorCode_complete a b)
  have hc :
      O.predecessorCode a (predecessorIndex O a c) = some c :=
    Classical.choose_spec (O.predecessorCode_complete a c)
  have hsome : (some b : Option {b : α // O.r b a}) = some c := by
    calc
      some b = O.predecessorCode a (predecessorIndex O a b) := hb.symm
      _ = O.predecessorCode a (predecessorIndex O a c) := by rw [hbc]
      _ = some c := hc
  exact Option.some.inj hsome

/-- Every proper initial segment of a countable-predecessor well-order
is countable. Stull, Lemma 18 and Theorem 25. -/
theorem CountablePredecessorOrder.predecessors_countable
    {α : Type u} (O : CountablePredecessorOrder α) (a : α) :
    Countable {b : α // O.r b a} :=
  (predecessorIndex_injective O a).countable

/-- The oracle containing every predecessor component in one countable
join. Empty enumeration slots contribute the empty oracle.
Stull, Lemma 18 and Theorem 25. -/
noncomputable def predecessorOracle {α : Type u}
    (O : CountablePredecessorOrder α) (F : α → Set ℕ)
    (a : α) : Set ℕ :=
  oracleCountableJoin fun n =>
    match O.predecessorCode a n with
    | none => ∅
    | some b => F b.1

/-- Each earlier oracle is Turing reducible to the predecessor join,
with the chosen component index hardwired into its reduction.
Stull, Lemma 18 and Theorem 25. -/
theorem predecessorOracle_computes {α : Type u}
    (O : CountablePredecessorOrder α) (F : α → Set ℕ)
    (a b : α) (hba : O.r b a) :
    charOracle (F b) ≤ᵀ charOracle (predecessorOracle O F a) := by
  obtain ⟨n, hn⟩ :=
    O.predecessorCode_complete a (⟨b, hba⟩ : {b : α // O.r b a})
  have hcomponent :=
    oracle_joins_countable
      (fun k =>
        match O.predecessorCode a k with
        | none => ∅
        | some c => F c.1) n
  simpa [predecessorOracle, hn] using hcomponent

/-- A predecessor of a predecessor is already a predecessor, so its
individual oracle component reduces to the later predecessor join.
This does not assert reducibility of the entire earlier join.
Stull, Lemma 18 and Theorem 25. -/
theorem predecessorOracle_computes_trans {α : Type u}
    (O : CountablePredecessorOrder α) (F : α → Set ℕ)
    (a b c : α) (hba : O.r b a) (hcb : O.r c b) :
    charOracle (F c) ≤ᵀ charOracle (predecessorOracle O F a) := by
  let : IsWellOrder α O.r := O.isWellOrder
  have hca : O.r c a := _root_.trans hcb hba
  exact predecessorOracle_computes O F a c hca

/-- Joining the current component with its predecessor oracle still
computes that current component. Stull, Lemma 18. -/
theorem currentPredecessorOracle_computes_current {α : Type u}
    (O : CountablePredecessorOrder α) (F : α → Set ℕ) (a : α) :
    charOracle (F a) ≤ᵀ
      charOracle (oracleJoin (F a) (predecessorOracle O F a)) :=
  oracle_joins (F a) (predecessorOracle O F a)

/-- The join of current and predecessor data computes each strictly
earlier component. Stull, Lemma 18 and Theorem 25. -/
theorem currentPredecessorOracle_computes_prior {α : Type u}
    (O : CountablePredecessorOrder α) (F : α → Set ℕ)
    (a b : α) (hba : O.r b a) :
    charOracle (F b) ≤ᵀ
      charOracle (oracleJoin (F a) (predecessorOracle O F a)) :=
  (predecessorOracle_computes O F a b hba).trans
    (oracle_joins_right (F a) (predecessorOracle O F a))

/-- A well-order with countably enumerable initial segments has
cardinality at most the first uncountable cardinal.
Stull, Lemma 18 and Theorem 25, set-theoretic indexing. -/
theorem CountablePredecessorOrder.cardinal_le_aleph_one
    {α : Type u} (O : CountablePredecessorOrder α) :
    Cardinal.mk α ≤ Cardinal.aleph 1 := by
  let : IsWellOrder α O.r := O.isWellOrder
  let : LinearOrder α := IsWellOrder.linearOrder O.r
  have : WellFoundedLT α := by
    change WellFounded O.r
    exact O.wellFounded
  refine Ordinal.mk_le_of_forall_mk_setOfPred_lt
    (fun x : α => x) (fun _ _ h => h) ?_
  intro a
  have hc : Countable {b : α // b < a} := by
    change Countable {b : α // O.r b a}
    exact O.predecessors_countable a
  exact (Cardinal.lt_aleph_one_iff).2
    ((Cardinal.mk_le_aleph0_iff).2 hc)

private noncomputable def countableCode (β : Type*) [Countable β] :
    ℕ → Option β :=
  @Encodable.decode β (Encodable.ofCountable β)

private theorem countableCode_complete (β : Type*) [Countable β]
    (b : β) : ∃ n : ℕ, countableCode β n = some b := by
  let : Encodable β := Encodable.ofCountable β
  exact ⟨Encodable.encode b, by simp [countableCode]⟩

private abbrev firstUncountableIndex : Type u :=
  (Cardinal.ord (Cardinal.aleph 1 : Cardinal.{u})).ToType

private theorem firstUncountableIndex_card :
    Cardinal.mk (firstUncountableIndex.{u}) =
      (Cardinal.aleph 1 : Cardinal.{u}) := by
  simp [firstUncountableIndex]

private theorem firstUncountableIndex_predecessors
    (a : firstUncountableIndex.{u}) :
    Countable (Set.Iio a) := by
  have htype :
      Cardinal.ord (Cardinal.mk firstUncountableIndex.{u}) =
        Ordinal.type
          (fun (x y : firstUncountableIndex.{u}) => x < y) := by
    simp [firstUncountableIndex]
  have hcard : Cardinal.mk (Set.Iio a) <
      (Cardinal.aleph 1 : Cardinal.{u}) := by
    have h := Cardinal.mk_Iio_lt a htype
    simpa only [firstUncountableIndex_card] using h
  exact (Cardinal.mk_le_aleph0_iff).1
    ((Cardinal.lt_aleph_one_iff).1 hcard)

private noncomputable def firstUncountableEmbedding {α : Type u}
    (h : Cardinal.mk α ≤ Cardinal.aleph 1) :
    α ↪ firstUncountableIndex.{u} :=
  Classical.choice <|
    (Cardinal.le_def α firstUncountableIndex).1
      (by simpa only [firstUncountableIndex_card] using h)

private noncomputable def countableOrderOfEmbedding
    {α β : Type u} [LinearOrder β] [WellFoundedLT β]
    (f : α ↪ β) (hpred : ∀ a : β, Countable (Set.Iio a)) :
    CountablePredecessorOrder α := by
  classical
  letI : LinearOrder α := LinearOrder.lift' f f.injective
  haveI : WellFoundedLT α :=
    OrderEmbedding.wellFoundedLT
      (⟨⟨fun a : α => f a, f.injective⟩, .rfl⟩ : α ↪o β)
  have hcount (a : α) : Countable {b : α // b < a} := by
    let : Countable (Set.Iio (f a)) := hpred (f a)
    have hinj : Function.Injective
        (fun b : {b : α // b < a} =>
          (⟨f b.1, b.2⟩ : Set.Iio (f a))) := by
      intro b c hbc
      apply Subtype.ext
      exact f.injective (congrArg Subtype.val hbc)
    exact hinj.countable
  exact
    { r := (· < ·)
      wellFounded := (inferInstance : WellFoundedLT α)
      isWellOrder := inferInstance
      predecessorCode := fun a =>
        @countableCode {b : α // b < a} (hcount a)
      predecessorCode_complete := fun a b =>
        @countableCode_complete {b : α // b < a} (hcount a) b }

/-- Every type of cardinality at most aleph one can be well-ordered
with explicitly enumerated countable predecessor sets. The order
is transported from the initial ordinal of aleph one.
Stull, Lemma 18 and Theorem 25, under CH for continuum-sized types. -/
noncomputable def countablePredecessorOrderOfCardinalLE
    {α : Type u} (h : Cardinal.mk α ≤ Cardinal.aleph 1) :
    CountablePredecessorOrder α :=
  countableOrderOfEmbedding (firstUncountableEmbedding h)
    firstUncountableIndex_predecessors

/-- Countable-predecessor well-orders exist exactly on types of
cardinality at most aleph one. Stull, Lemma 18 and Theorem 25. -/
theorem countablePredecessorOrder_iff_cardinal_le
    (α : Type u) :
    Nonempty (CountablePredecessorOrder α) ↔
      Cardinal.mk α ≤ Cardinal.aleph 1 := by
  constructor
  · rintro ⟨O⟩
    exact O.cardinal_le_aleph_one
  · intro h
    exact ⟨countablePredecessorOrderOfCardinalLE h⟩

/-- CH, expressed as a hypothesis rather than an axiom, yields the
well-order with countably coded predecessors for all real oracles.
Stull, Lemma 18. -/
theorem countablePredecessorOrder_sets_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    Nonempty (CountablePredecessorOrder (Set ℕ)) := by
  apply (countablePredecessorOrder_iff_cardinal_le (Set ℕ)).2
  have h : Cardinal.mk (Set ℕ) = Cardinal.aleph 1 := by
    calc
      Cardinal.mk (Set ℕ) = Cardinal.continuum := Cardinal.mk_set_nat
      _ = Cardinal.mk ℝ := Cardinal.mk_real.symm
      _ = Cardinal.aleph 1 := CH
  exact h.le

/-- A countable-predecessor well-order of every binary oracle implies
CH. Stull, Lemma 18, set-theoretic indexing. -/
theorem CH_of_countablePredecessorOrder_sets
    (O : CountablePredecessorOrder (Set ℕ)) :
    Cardinal.mk ℝ = Cardinal.aleph 1 := by
  have h := O.cardinal_le_aleph_one
  rw [Cardinal.mk_set_nat] at h
  exact Cardinal.mk_real.trans
    (le_antisymm h Cardinal.aleph_one_le_continuum)

/-- CH yields the countable-predecessor well-order of the real line.
Stull, Theorem 25, set-theoretic indexing. -/
theorem countablePredecessorOrder_real_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    Nonempty (CountablePredecessorOrder ℝ) :=
  (countablePredecessorOrder_iff_cardinal_le ℝ).2 CH.le

/-- Every real subset, including any bounded or unbounded interval,
inherits a countable-predecessor well-order under CH.
Stull, Theorem 25, direction indexing. -/
theorem countablePredecessorOrder_realSubset_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) (s : Set ℝ) :
    Nonempty (CountablePredecessorOrder s) := by
  apply (countablePredecessorOrder_iff_cardinal_le s).2
  have hsub : Cardinal.mk s ≤ Cardinal.mk ℝ :=
    Cardinal.mk_le_of_injective
      (f := fun x : s => (x : ℝ))
      (by intro x y h; exact Subtype.ext h)
  rw [CH] at hsub
  exact hsub

/-- A countable-predecessor well-order on a nondegenerate real
interval implies CH. Stull, Theorem 25. -/
theorem CH_of_countablePredecessorOrder_interval
    {a b : ℝ} (hab : a < b)
    (O : CountablePredecessorOrder (Set.Ioo a b)) :
    Cardinal.mk ℝ = Cardinal.aleph 1 := by
  have h := O.cardinal_le_aleph_one
  rw [Cardinal.mk_Ioo_real hab] at h
  exact Cardinal.mk_real.trans
    (le_antisymm h Cardinal.aleph_one_le_continuum)

private def incomparableRelation (_ _ : Fin 2) : Prop := False

private theorem incomparableRelation_wellFounded :
    WellFounded incomparableRelation := by
  refine ⟨?_⟩
  intro a
  refine Acc.intro a ?_
  intro b hb
  exact False.elim hb

private def incomparableCode (a : Fin 2) (_ : ℕ) :
    Option {b : Fin 2 // incomparableRelation b a} := none

private theorem incomparableCode_complete
    (a : Fin 2) (b : {b : Fin 2 // incomparableRelation b a}) :
    ∃ n, incomparableCode a n = some b :=
  False.elim b.2

private theorem incomparableRelation_not_total :
    ¬ (incomparableRelation (0 : Fin 2) 1 ∨
        (0 : Fin 2) = 1 ∨ incomparableRelation 1 0) := by
  simp [incomparableRelation]

end Kolmogorov.PointToSet
