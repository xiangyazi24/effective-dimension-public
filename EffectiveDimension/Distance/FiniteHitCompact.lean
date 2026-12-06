/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order
import Mathlib.Topology.Compactness.Compact

/-! Compactness for a weighted countable or arbitrary menu of finite cuts.
Membership in a cut is a finite-coordinate condition. -/

namespace MeasureTheory

open Set
open scoped ENNReal BigOperators

/-- If every finite test family can be hit by a finite selection of cost
at most b, a single selection of (possibly infinite) support hits every
test and has total cost at most b. Each test has finitely many eligible
indices. No enumerations or sequential compactness are needed. -/
theorem exists_weighted_selection_of_finite_hits
    {I J : Type*} (w : I → ℝ≥0∞) (b : ℝ≥0∞) (eligible : J → Finset I)
    (h : ∀ qs : Finset J, ∃ cs : Finset I,
      (∑ i ∈ cs, w i) ≤ b ∧ ∀ j ∈ qs, ∃ i ∈ eligible j, i ∈ cs) :
    ∃ x : I → Bool, (∑' i, if x i = true then w i else 0) ≤ b ∧
      ∀ j, ∃ i ∈ eligible j, x i = true := by
  classical
  let C : Set (I → Bool) := {x | (∑' i, if x i = true then w i else 0) ≤ b}
  have hc : IsClosed C := by
    have hset : C = ⋂ s : Finset I,
        {x : I → Bool | (∑ i ∈ s, if x i = true then w i else 0) ≤ b} := by
      ext x
      simp [C, ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
    rw [hset]
    apply isClosed_iInter
    intro s
    exact isClosed_le (continuous_finsetSum s fun i _ =>
      (continuous_of_discreteTopology (f := fun y : Bool => if y = true then w i else 0)).comp
        (continuous_apply i)) continuous_const
  let D (j : J) : Set (I → Bool) := {x | ∃ i ∈ eligible j, x i = true}
  have hd (j : J) : IsClosed (D j) := by
    have hset : D j = ⋃ i : ↑(eligible j), (fun x : I → Bool => x i) ⁻¹' {true} := by
      ext x
      simp [D, Subtype.exists]
    rw [hset]
    exact isClosed_iUnion_of_finite fun i => isClosed_singleton.preimage (continuous_apply _)
  have hne : (C ∩ ⋂ j, D j).Nonempty := by
    refine hc.isCompact.inter_iInter_nonempty D hd ?_
    intro qs
    obtain ⟨cs, hcost, hhit⟩ := h qs
    let x (i : I) : Bool := decide (i ∈ cs)
    refine ⟨x, ?_, ?_⟩
    · change (∑' i, if x i = true then w i else 0) ≤ b
      calc
        (∑' i, if x i = true then w i else 0) = ∑ i ∈ cs, if x i = true then w i else 0 :=
          tsum_eq_sum (s := cs) (fun i hi => by simp [x, hi])
        _ = ∑ i ∈ cs, w i := Finset.sum_congr rfl (fun i hi => by simp [x, hi])
        _ ≤ b := hcost
    · simp only [mem_iInter]
      intro j hj
      obtain ⟨i, hji, hic⟩ := hhit j hj
      exact ⟨i, hji, by simp [x, hic]⟩
  obtain ⟨x, hxc, hxD⟩ := hne
  exact ⟨x, hxc, fun j => mem_iInter.mp hxD j⟩

end MeasureTheory

