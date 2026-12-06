/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Saturated ancestor addresses

An ancestor address is saturated for a finite set of cells when at least `cap` of its cells map to it. The saturated addresses
are few: their number times the cap is at most the number of cells, so for `b ≤ a` and fewer than `2^(a+1)` cells, a cap of
`2^(a-b)` leaves fewer than `2^(b+1)` saturated addresses. This is the counting step of the saturated-ancestor proof of
Csörnyei–Stull, Proposition 3.4.
-/

namespace Kolmogorov.PointToSet

section

variable {Cell Address : Type*} [DecidableEq Address]

/-- The represented addresses with at least the requested number of distinct cells. -/
def saturatedAddresses (ancestor : Cell → Address) (U : Finset Cell) (cap : ℕ) :
    Finset Address :=
  (U.image ancestor).filter fun a => cap ≤ (U.filter fun x => ancestor x = a).card

/-- For a positive cap, an address is saturated exactly when its fibre in the input set has at least `cap` cells. -/
theorem mem_saturatedAddresses_iff (ancestor : Cell → Address)
    (U : Finset Cell) {cap : ℕ} (hcap : 0 < cap) (a : Address) :
    a ∈ saturatedAddresses ancestor U cap ↔
      cap ≤ (U.filter fun x => ancestor x = a).card := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcap.trans_le h)
    obtain ⟨hxU, hxa⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxU, hxa⟩, h⟩

/-- Once an address saturates, adding more input cells cannot undo saturation. -/
theorem saturatedAddresses_mono (ancestor : Cell → Address) (cap : ℕ)
    {U V : Finset Cell} (h : U ⊆ V) :
    saturatedAddresses ancestor U cap ⊆ saturatedAddresses ancestor V cap := by
  intro a ha
  obtain ⟨ha', hcard⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr
    ⟨Finset.image_subset_image h ha', hcard.trans
      (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩

/-- Charging the cap to each saturated address counts disjoint fibres of the input. -/
theorem card_saturatedAddresses_mul_le (ancestor : Cell → Address)
    (U : Finset Cell) (cap : ℕ) :
    (saturatedAddresses ancestor U cap).card * cap ≤ U.card := by
  let S := saturatedAddresses ancestor U cap
  calc
    S.card * cap = ∑ a ∈ S, cap := by simp
    _ ≤ ∑ a ∈ S, (U.filter fun x => ancestor x = a).card :=
      Finset.sum_le_sum fun _ ha => (Finset.mem_filter.mp ha).2
    _ = (U.filter fun x => ancestor x ∈ S).card :=
      Finset.sum_card_fiberwise_eq_card_filter U S ancestor
    _ ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)

/-- The count of saturated addresses is strict when the total budget is strict.
The hypothesis on exponents ensures natural subtraction has not truncated. -/
theorem card_saturatedAddresses_lt_pow (ancestor : Cell → Address)
    (U : Finset Cell) (a b : ℕ) (hba : b ≤ a) (hU : U.card < 2 ^ (a + 1)) :
    (saturatedAddresses ancestor U (2 ^ (a - b))).card < 2 ^ (b + 1) := by
  have he : b + 1 + (a - b) = a + 1 := by
    rw [Nat.add_right_comm, Nat.add_sub_of_le hba]
  have hmul :
      (saturatedAddresses ancestor U (2 ^ (a - b))).card * 2 ^ (a - b)
        < 2 ^ (b + 1) * 2 ^ (a - b) := by
    rw [← pow_add, he]
    exact (card_saturatedAddresses_mul_le ancestor U _).trans_lt hU
  exact Nat.lt_of_mul_lt_mul_right hmul

end

end Kolmogorov.PointToSet
