/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ClopenCoverOpening

/-! Finite cylinder-cover normalization on a nested compact-open basis. -/
namespace MeasureTheory

open Set
open scoped ENNReal BigOperators

theorem exists_finset_cell_cover
    {X I : Type*} [TopologicalSpace X] (B : I → Set X) (w : I → ℝ≥0∞)
    (hBo : ∀ i, IsOpen (B i)) {A : Set X} (hA : IsCompact A)
    {b : ℝ≥0∞} (hb : cellCoverCapacity B w A < b) :
    ∃ cs : Finset I, A ⊆ ⋃ i ∈ cs, B i ∧ (∑ i ∈ cs, w i) < b := by
  classical
  rw [cellCoverCapacity, iInf_lt_iff] at hb
  obtain ⟨x, hx⟩ := hb
  rw [iInf_lt_iff] at hx
  obtain ⟨hcov, hcost⟩ := hx
  let J := {i : I // x i = true}
  have H : A ⊆ ⋃ j : J, B j.1 := by
    intro y hy
    have h := hcov hy
    simp only [mem_iUnion, exists_prop] at h
    obtain ⟨i, hi, hiy⟩ := h
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hiy⟩
  obtain ⟨f, hf⟩ := hA.elim_finite_subcover (fun j : J => B j.1) (fun _ => hBo _) H
  let cs := f.image Subtype.val
  have hcs (i : I) (hi : i ∈ cs) : x i = true := by
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hi
    rw [← h]
    exact j.2
  refine ⟨cs, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := by simpa only [mem_iUnion, exists_prop] using hf hy
    exact mem_iUnion.mpr ⟨i.1, mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hi, hiy⟩⟩
  · refine lt_of_le_of_lt ?_ hcost
    calc
      (∑ i ∈ cs, w i) = ∑ i ∈ cs, if x i = true then w i else 0 :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (hcs i hi)]
      _ ≤ ∑' i, if x i = true then w i else 0 := ENNReal.sum_le_tsum _

/-- Nestedness and the one-cell lower cost inequality let a minimal-cardinality
affordable cover be chosen to hit an ancestor of every listed cell. -/
theorem nestedCell_normalized_cover
    {X I : Type*} [TopologicalSpace X] (B : I → Set X) (w : I → ℝ≥0∞)
    (hBo : ∀ i, IsOpen (B i)) (hBc : ∀ i, IsCompact (B i))
    (hNe : ∀ i, (B i).Nonempty)
    (hNested : ∀ i j, ¬ Disjoint (B i) (B j) → B i ⊆ B j ∨ B j ⊆ B i)
    (eligible : I → Finset I)
    (hElig : ∀ i j, j ∈ eligible i ↔ B i ⊆ B j)
    (hOne : ∀ i (cs : Finset I), B i ⊆ ⋃ j ∈ cs, B j → w i ≤ ∑ j ∈ cs, w j)
    (qs : Finset I) (b : ℝ≥0∞) (hb : cellCoverCapacity B w (⋃ i ∈ qs, B i) < b) :
    ∃ cs : Finset I, (∑ i ∈ cs, w i) ≤ b ∧ ∀ i ∈ qs, ∃ j ∈ eligible i, j ∈ cs := by
  classical
  let A := ⋃ i ∈ qs, B i
  let P (n : ℕ) : Prop := ∃ cs : Finset I, cs.card = n ∧
      A ⊆ ⋃ j ∈ cs, B j ∧ (∑ j ∈ cs, w j) ≤ b
  have ex : ∃ n, P n := by
    obtain ⟨cs, hcover, hcost⟩ := exists_finset_cell_cover B w hBo
      (qs.isCompact_biUnion fun i _ => hBc i) hb
    exact ⟨cs.card, cs, rfl, hcover, hcost.le⟩
  obtain ⟨cs, hcard, hcover, hcost⟩ := Nat.find_spec ex
  refine ⟨cs, hcost, fun i hi => ?_⟩
  by_contra! hn
  have hinc : i ∉ cs := hn i ((hElig i i).mpr Subset.rfl)
  let D := cs.filter fun j => B j ⊆ B i
  have hD : D ⊆ cs := Finset.filter_subset _ _
  have hiD : B i ⊆ ⋃ j ∈ D, B j := by
    intro x hx
    have hxA : x ∈ A := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx⟩⟩
    obtain ⟨j, hj, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hcover hxA
    have hnj : ¬ B i ⊆ B j := fun H => hn j ((hElig i j).mpr H) hj
    have hdis : ¬ Disjoint (B i) (B j) := fun H => (disjoint_left.mp H) hx hxj
    have hsub := (hNested i j hdis).resolve_left hnj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hj, hsub⟩, hxj⟩⟩
  have hDpos : 0 < D.card := by
    obtain ⟨x, hx⟩ := hNe i
    obtain ⟨j, hj, _⟩ := by simpa only [mem_iUnion, exists_prop] using hiD hx
    exact Finset.card_pos.mpr ⟨j, hj⟩
  have hDone : D.card ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    have hj' : j ∈ D := by simp [hj]
    have hsub : B i ⊆ B j := by simpa [hj] using hiD
    exact hn j ((hElig i j).mpr hsub) (hD hj')
  let cs' := insert i (cs \ D)
  have hnot : i ∉ cs \ D := fun h => hinc (Finset.mem_sdiff.mp h).1
  have hc' : cs'.card < Nat.find ex := by
    change (insert i (cs \ D)).card < _
    rw [Finset.card_insert_of_notMem hnot, ← hcard]
    have H := Finset.card_sdiff_add_card_eq_card hD
    omega
  have hcov' : A ⊆ ⋃ j ∈ cs', B j := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hcover hx
    by_cases H : j ∈ D
    · have hx' := (Finset.mem_filter.mp H).2 hxj
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, hx'⟩⟩
    · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hj, H⟩), hxj⟩⟩
  have hcost' : (∑ j ∈ cs', w j) ≤ b := by
    dsimp [cs']
    rw [Finset.sum_insert hnot, add_comm]
    calc
      _ ≤ (∑ j ∈ cs \ D, w j) + ∑ j ∈ D, w j := add_le_add le_rfl (hOne i D hiD)
      _ = ∑ j ∈ cs, w j := Finset.sum_sdiff hD
      _ ≤ b := hcost
  exact (Nat.find_min ex hc') ⟨cs', rfl, hcov', hcost'⟩

end MeasureTheory

