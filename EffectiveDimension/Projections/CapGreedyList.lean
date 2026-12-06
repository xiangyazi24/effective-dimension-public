/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CapGreedySelection

/-! # List state for capped greedy acceptance -/

namespace Kolmogorov.PointToSet

variable {Cell Scale Address : Type*} [DecidableEq Cell] [DecidableEq Address]

/-- A finite Boolean implementation of the capped step. The state is a list
without repeats; the scales may be in any order and may repeat. -/
def capGreedyListStep (scales : List Scale) (ancestor : Scale → Cell → Address)
    (cap : Scale → ℕ) (S : List Cell) (x : Cell) : List Cell :=
  if x ∈ S then S
  else if scales.all (fun i => S.countP (fun y => decide (ancestor i y = ancestor i x)) < cap i)
    then x :: S else S


/-- For a duplicate-free list, counting by `countP` equals the ancestor fibre cardinality of its underlying finset. -/
theorem countP_ancestor_eq_fibreCard
    (ancestor : Scale → Cell → Address) (i : Scale) (a : Address)
    (S : List Cell) (hS : S.Nodup) :
    S.countP (fun y => decide (ancestor i y = a)) =
      ancestorFibreCard ancestor i a S.toFinset := by
  simpa [ancestorFibreCard] using
    (hS.card_eq_countP (P := fun y => decide (ancestor i y = a))).symm

/-- A list step keeps the state free of repeats. -/
theorem capGreedyListStep_nodup (scales : List Scale) (ancestor : Scale → Cell → Address)
    (cap : Scale → ℕ) (S : List Cell) (x : Cell) (hS : S.Nodup) :
    (capGreedyListStep scales ancestor cap S x).Nodup := by
  unfold capGreedyListStep
  split
  · exact hS
  · rename_i hx
    split
    · exact List.nodup_cons.mpr ⟨hx, hS⟩
    · exact hS

/-- The list implementation computes exactly the finset capped greedy step on the underlying finset. -/
theorem capGreedyListStep_toFinset [DecidableEq Scale]
    (scales : List Scale) (ancestor : Scale → Cell → Address)
    (cap : Scale → ℕ) (S : List Cell) (x : Cell) (hS : S.Nodup) :
    (capGreedyListStep scales ancestor cap S x).toFinset =
      capGreedyStep scales.toFinset ancestor cap S.toFinset x := by
  simp only [capGreedyListStep, capGreedyStep, List.mem_toFinset]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp only [hx, ite_false]
    have hroom : (scales.all (fun i => S.countP (fun y => decide (ancestor i y = ancestor i x)) < cap i) = true) ↔
        ∀ i ∈ scales, ancestorFibreCard ancestor i (ancestor i x) S.toFinset < cap i := by
      simp only [List.all_eq_true, decide_eq_true_eq, countP_ancestor_eq_fibreCard ancestor _ _ S hS]
    by_cases h : ∀ i ∈ scales, ancestorFibreCard ancestor i (ancestor i x) S.toFinset < cap i
    · simp only [ite_eq_left h, ite_eq_left (hroom.mpr h), List.toFinset_cons]
    · simp only [ite_eq_right h, ite_eq_right (mt hroom.mp h)]

private theorem capGreedyListFold_spec [DecidableEq Scale]
    (scales : List Scale) (ancestor : Scale → Cell → Address) (cap : Scale → ℕ)
    (xs S : List Cell) (hS : S.Nodup) :
    let T := xs.foldl (capGreedyListStep scales ancestor cap) S
    T.Nodup ∧ T.toFinset = xs.foldl (capGreedyStep scales.toFinset ancestor cap) S.toFinset := by
  induction xs generalizing S with
  | nil => exact ⟨hS, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hn, hf⟩ := ih _ (capGreedyListStep_nodup scales ancestor cap S x hS)
    exact ⟨hn, hf.trans (congrArg (xs.foldl (capGreedyStep scales.toFinset ancestor cap))
      (capGreedyListStep_toFinset scales ancestor cap S x hS))⟩

/-- On every enumeration prefix, the executable list state induces
exactly the original capped selection, even with repeated arrivals. -/
theorem capGreedyListSelect_spec [DecidableEq Scale]
    (scales : List Scale) (ancestor : Scale → Cell → Address) (cap : Scale → ℕ)
    (xs : List Cell) :
    let T := xs.foldl (capGreedyListStep scales ancestor cap) []
    T.Nodup ∧ T.toFinset = capGreedySelect scales.toFinset ancestor cap xs :=
  capGreedyListFold_spec scales ancestor cap xs [] List.nodup_nil

end Kolmogorov.PointToSet
