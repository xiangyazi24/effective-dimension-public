/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-!
# Capped greedy selection of cells

A finite enumeration of cells is processed in order; a cell is accepted when, at each designated scale, the number of already
accepted cells sharing its ancestor is below the cap for that scale. The output is a subset of the enumeration in which every
ancestor fibre at every designated scale respects its cap, and a designated cell is kept whenever all of its fibres still have
room. This is the combinatorial step of the saturated-ancestor proof of Csörnyei–Stull, Proposition 3.4.
-/

namespace Kolmogorov.PointToSet

section

variable {Cell Scale Address : Type*} [DecidableEq Cell] [DecidableEq Address]

/-- Number of selected cells having the indicated ancestor. -/
def ancestorFibreCard (ancestor : Scale → Cell → Address)
    (i : Scale) (a : Address) (S : Finset Cell) : ℕ :=
  (S.filter fun x => ancestor i x = a).card

/-- Insert a new cell when all its capped fibres have room. -/
def capGreedyStep (scales : Finset Scale) (ancestor : Scale → Cell → Address)
    (cap : Scale → ℕ) (S : Finset Cell) (x : Cell) : Finset Cell :=
  if x ∈ S then S
  else if ∀ i ∈ scales, ancestorFibreCard ancestor i (ancestor i x) S < cap i then
    insert x S
  else S

/-- Process a finite enumeration in its given order; repeats are ignored. -/
def capGreedySelect (scales : Finset Scale) (ancestor : Scale → Cell → Address)
    (cap : Scale → ℕ) (xs : List Cell) : Finset Cell :=
  xs.foldl (capGreedyStep scales ancestor cap) ∅

variable (scales : Finset Scale) (ancestor : Scale → Cell → Address) (cap : Scale → ℕ)

omit [DecidableEq Cell] in
/-- Enlarging the set of selected cells cannot decrease the size of any ancestor fibre. -/
theorem ancestorFibreCard_mono {i : Scale} {a : Address} {S T : Finset Cell}
    (h : S ⊆ T) : ancestorFibreCard ancestor i a S ≤ ancestorFibreCard ancestor i a T :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A greedy step never removes an accepted cell. -/
theorem capGreedyStep_extends (S : Finset Cell) (x : Cell) :
    S ⊆ capGreedyStep scales ancestor cap S x := by
  unfold capGreedyStep
  split <;> rename_i hx
  · exact fun _ h => h
  · split
    · exact Finset.subset_insert _ _
    · exact fun _ h => h

/-- A greedy step adds at most the new cell. -/
theorem capGreedyStep_subset_insert (S : Finset Cell) (x : Cell) :
    capGreedyStep scales ancestor cap S x ⊆ insert x S := by
  unfold capGreedyStep
  split
  · exact Finset.subset_insert _ _
  · split
    · exact fun _ h => h
    · exact Finset.subset_insert _ _

/-- A greedy step preserves the cap on every ancestor fibre at every designated scale. -/
theorem capGreedyStep_card_le (S : Finset Cell) (x : Cell)
    (hS : ∀ i ∈ scales, ∀ a, ancestorFibreCard ancestor i a S ≤ cap i) :
    ∀ i ∈ scales, ∀ a, ancestorFibreCard ancestor i a
        (capGreedyStep scales ancestor cap S x) ≤ cap i := by
  intro i hi a
  unfold capGreedyStep
  split <;> rename_i hx
  · exact hS i hi a
  · split <;> rename_i hroom
    · by_cases ha : ancestor i x = a
      · subst a
        have hn : x ∉ S.filter (fun y => ancestor i y = ancestor i x) :=
          fun h => hx (Finset.mem_filter.mp h).1
        simpa [ancestorFibreCard, Finset.filter_insert, Finset.card_insert_of_notMem hn]
          using Nat.succ_le_of_lt (hroom i hi)
      · simpa [ancestorFibreCard, Finset.filter_insert, ha] using hS i hi a
    · exact hS i hi a

private theorem fold_spec (U : Finset Cell) (x : Cell)
    (hroom : ∀ i ∈ scales, ancestorFibreCard ancestor i (ancestor i x) U < cap i)
    (xs : List Cell) (S : Finset Cell)
    (hU : ∀ z ∈ xs, z ∈ U) (hS : S ⊆ U)
    (hcap : ∀ i ∈ scales, ∀ a, ancestorFibreCard ancestor i a S ≤ cap i) :
    let T := xs.foldl (capGreedyStep scales ancestor cap) S
    T ⊆ U ∧ (∀ i ∈ scales, ∀ a, ancestorFibreCard ancestor i a T ≤ cap i) ∧
      (x ∈ S ∨ x ∈ xs → x ∈ T) := by
  induction xs generalizing S with
  | nil =>
      exact ⟨hS, hcap, fun h => h.resolve_right List.not_mem_nil⟩
  | cons y ys ih =>
      let Sy := capGreedyStep scales ancestor cap S y
      have hy : y ∈ U := hU y (by simp)
      have hSy : Sy ⊆ U := fun z hz => by
        rcases Finset.mem_insert.mp
            (capGreedyStep_subset_insert scales ancestor cap S y hz) with h | h
        · exact h ▸ hy
        · exact hS h
      obtain ⟨h1, h2, h3⟩ := ih Sy (fun z hz => hU z (List.mem_cons_of_mem _ hz)) hSy
        (capGreedyStep_card_le scales ancestor cap S y hcap)
      refine ⟨h1, h2, fun h => h3 ?_⟩
      rcases h with hx | hx
      · exact Or.inl (capGreedyStep_extends scales ancestor cap S y hx)
      · rcases List.mem_cons.mp hx with heq | hm
        · subst y
          left
          have hsroom : ∀ i ∈ scales, ancestorFibreCard ancestor i (ancestor i x) S < cap i :=
            fun i hi => (ancestorFibreCard_mono ancestor hS).trans_lt (hroom i hi)
          by_cases hxS : x ∈ S
          · simp [Sy, capGreedyStep, hxS]
          · change x ∈ capGreedyStep scales ancestor cap S x
            unfold capGreedyStep
            rw [ite_eq_right hxS, ite_eq_left hsroom]
            exact Finset.mem_insert_self _ _
        · exact Or.inr hm

/-- A target whose fibres are below cap in the entire ambient finite set survives its
first occurrence in the input enumeration, regardless of the enumeration order. -/
theorem mem_capGreedySelect_of_fibres_lt (U : Finset Cell) (xs : List Cell) (x : Cell)
    (hU : ∀ z ∈ xs, z ∈ U) (hx : x ∈ xs)
    (hroom : ∀ i ∈ scales, ancestorFibreCard ancestor i (ancestor i x) U < cap i) :
    x ∈ capGreedySelect scales ancestor cap xs :=
  (fold_spec scales ancestor cap U x hroom xs ∅ hU (Finset.empty_subset U)
    (by simp [ancestorFibreCard])).2.2 (Or.inr hx)

private theorem fold_subset_card (U : Finset Cell) (xs : List Cell) (S : Finset Cell)
    (hU : ∀ z ∈ xs, z ∈ U) (hS : S ⊆ U)
    (hcap : ∀ i ∈ scales, ∀ a, ancestorFibreCard ancestor i a S ≤ cap i) :
    let T := xs.foldl (capGreedyStep scales ancestor cap) S
    T ⊆ U ∧ (∀ i ∈ scales, ∀ a, ancestorFibreCard ancestor i a T ≤ cap i) := by
  induction xs generalizing S with
  | nil => exact ⟨hS, hcap⟩
  | cons x xs ih =>
      apply ih
      · exact fun z hz => hU z (List.mem_cons_of_mem _ hz)
      · intro z hz
        rcases Finset.mem_insert.mp
            (capGreedyStep_subset_insert scales ancestor cap S x hz) with heq | hm
        · exact heq ▸ hU x (by simp)
        · exact hS hm
      · exact capGreedyStep_card_le scales ancestor cap S x hcap

/-- The selected cells belong to the input and every capped fibre meets its bound. -/
theorem capGreedySelect_spec (xs : List Cell) :
    capGreedySelect scales ancestor cap xs ⊆ xs.toFinset ∧
      ∀ i ∈ scales, ∀ a,
        ancestorFibreCard ancestor i a (capGreedySelect scales ancestor cap xs) ≤ cap i :=
  fold_subset_card scales ancestor cap xs.toFinset xs ∅
    (fun z hz => List.mem_toFinset.mpr hz) (Finset.empty_subset _)
    (by simp [ancestorFibreCard])

end

end Kolmogorov.PointToSet
