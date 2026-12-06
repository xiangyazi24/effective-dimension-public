/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Finset.Card

/-!
# Distinct-cell cap for Cholak's repaired two-annulus argument

The input list is a finite prefix of distinct fine-cell nominations. Filtering
by the parent cell and taking the first `B` implements the cap, without
waiting for the final size of a parent fibre. This file proves the finite
combinatorial facts, not the effective complexity of ranking the resulting
overloaded cells.
-/
namespace Kolmogorov.PointToSet.Cholak

open scoped BigOperators

variable {Fine Coarse : Type*} [DecidableEq Fine] [DecidableEq Coarse]

/-- The accepted prefix of this coarse cell's fine nominations. -/
def cappedNominations (parent : Fine → Coarse) (B : ℕ) (L : List Fine) (c : Coarse) :
    List Fine :=
  (L.filter (fun x => decide (parent x = c))).take B

omit [DecidableEq Fine] in
/-- A coarse cell accepts at most `B` fine nominations. -/
theorem cappedNominations_length_le (parent : Fine → Coarse) (B : ℕ) (L : List Fine)
    (c : Coarse) : (cappedNominations parent B L c).length ≤ B := by
  simp [cappedNominations]

omit [DecidableEq Fine] in
/-- Extending the nomination stream never changes the existing accepted prefix. -/
theorem cappedNominations_prefix_append (parent : Fine → Coarse) (B : ℕ)
    (L T : List Fine) (c : Coarse) :
    cappedNominations parent B L c <+: cappedNominations parent B (L ++ T) c := by
  simp only [cappedNominations, List.filter_append, List.take_append]
  exact List.prefix_append _ _

/-- If a nominated cell is rejected, at least `B` distinct nominations in
its own coarse cell have already arrived by this prefix. -/
theorem cap_le_card_fiber_of_rejected (parent : Fine → Coarse) (B : ℕ)
    (L : List Fine) (hL : L.Nodup) {x : Fine} (hx : x ∈ L)
    (hrej : x ∉ cappedNominations parent B L (parent x)) :
    B ≤ (L.toFinset.filter (fun y => parent y = parent x)).card := by
  let F := L.filter (fun y => decide (parent y = parent x))
  have hmem : x ∈ F := by simp [F, hx]
  have hlen : B ≤ F.length := by
    by_contra! h
    apply hrej
    change x ∈ F.take B
    rw [List.take_of_length_le (Nat.le_of_lt h)]
    exact hmem
  have hn : F.Nodup := hL.filter _
  have hfin : F.toFinset = L.toFinset.filter (fun y => parent y = parent x) := by
    ext y
    simp [F]
  rw [← hfin, List.toFinset_card_of_nodup hn]
  exact hlen

omit [DecidableEq Fine] in
/-- Every listed overloaded coarse cell consumes `B` distinct fine
nominations. This works with any sublist of the overloaded cells. -/
theorem mul_card_overloaded_le_card_nominated (parent : Fine → Coarse) (B : ℕ)
    (nominated : Finset Fine) (overloaded : Finset Coarse)
    (hfull : ∀ c ∈ overloaded, B ≤ (nominated.filter (fun y => parent y = c)).card) :
    B * overloaded.card ≤ nominated.card := by
  calc
    B * overloaded.card = ∑ _c ∈ overloaded, B := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ overloaded, (nominated.filter (fun y => parent y = c)).card :=
      Finset.sum_le_sum hfull
    _ = (nominated.filter (fun y => parent y ∈ overloaded)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ nominated.card := Finset.card_filter_le _ _

end Kolmogorov.PointToSet.Cholak
