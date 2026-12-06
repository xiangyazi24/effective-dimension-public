/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.NestedCellNormalization
import Mathlib.Order.Preorder.Finite

/-! Strong subadditivity for nested cells and the compact capacity theorem
from the one-cell cover inequality. -/
namespace MeasureTheory

open Set
open scoped ENNReal BigOperators

private theorem primitive_cover_near
    {X I : Type*} (B : I → Set X) (w : I → ℝ≥0∞) (A : Set X)
    (hA : cellCoverCapacity B w A ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ x : I → Bool, A ⊆ ⋃ i, ⋃ (_ : x i = true), B i ∧
      (∑' i, if x i = true then w i else 0) ≤ cellCoverCapacity B w A + ε := by
  have hh := ENNReal.lt_add_right hA hε
  rw [cellCoverCapacity, iInf_lt_iff] at hh
  obtain ⟨x, hx⟩ := hh
  rw [iInf_lt_iff] at hx
  obtain ⟨hcov, hcost⟩ := hx
  exact ⟨x, hcov, hcost.le⟩

/-- Strong subadditivity by distributing each selected cell between
the outermost union cover and the nested intersection cover. -/
theorem cellCoverCapacity_strong_subadditivity
    {X I : Type*} (B : I → Set X) (w : I → ℝ≥0∞)
    (hInj : Function.Injective B)
    (hNested : ∀ i j, ¬ Disjoint (B i) (B j) → B i ⊆ B j ∨ B j ⊆ B i)
    (hFiniteAnc : ∀ i, {j | B i ⊆ B j}.Finite)
    (A A' : Set X) :
    cellCoverCapacity B w (A ∪ A') + cellCoverCapacity B w (A ∩ A') ≤
      cellCoverCapacity B w A + cellCoverCapacity B w A' := by
  classical
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have hδ : δ ≠ 0 := (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')).ne'
  obtain ⟨x, hx, hxc⟩ := primitive_cover_near B w A (ENNReal.add_ne_top.mp hfin.ne).1 hδ
  obtain ⟨y, hy, hyc⟩ := primitive_cover_near B w A' (ENNReal.add_ne_top.mp hfin.ne).2 hδ
  let p (i : I) : Prop := x i = true ∨ y i = true
  let U (i : I) : Prop := p i ∧ ¬ ∃ j, p j ∧ B i < B j
  let V (i : I) : Prop :=
    (x i = true ∧ y i = true) ∨
    (x i = true ∧ ∃ j, y j = true ∧ B i < B j) ∨
    (y i = true ∧ ∃ j, x j = true ∧ B i < B j)
  let u (i : I) : Bool := decide (U i)
  let v (i : I) : Bool := decide (V i)
  have hu (i : I) : u i = true ↔ U i := by simp [u]
  have hv (i : I) : v i = true ↔ V i := by simp [v]
  have hit (i : I) (hi : p i) : ∃ j, U j ∧ B i ⊆ B j := by
    let T := {j | p j ∧ B i ⊆ B j}
    have hT : T.Finite := (hFiniteAnc i).subset fun _ h => h.2
    have hTne : T.Nonempty := ⟨i, hi, Subset.rfl⟩
    obtain ⟨j, hj⟩ := hT.exists_maximalFor B T hTne
    refine ⟨j, ⟨hj.1.1, ?_⟩, hj.1.2⟩
    rintro ⟨k, hk, hlt⟩
    exact (not_le_of_gt hlt) (hj.2 ⟨hk, hj.1.2.trans hlt.le⟩ hlt.le)
  have hucover : A ∪ A' ⊆ ⋃ i, ⋃ (_ : u i = true), B i := by
    intro z hz
    have H : ∃ i, p i ∧ z ∈ B i := by
      rcases hz with h | h
      · obtain ⟨i, hi, hzi⟩ := by simpa only [mem_iUnion, exists_prop] using hx h
        exact ⟨i, Or.inl hi, hzi⟩
      · obtain ⟨i, hi, hzi⟩ := by simpa only [mem_iUnion, exists_prop] using hy h
        exact ⟨i, Or.inr hi, hzi⟩
    obtain ⟨i, hi, hzi⟩ := H
    obtain ⟨j, hj, hsub⟩ := hit i hi
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨(hu _).mpr hj, hsub hzi⟩⟩
  have hvcover : A ∩ A' ⊆ ⋃ i, ⋃ (_ : v i = true), B i := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨i, hi, hzi⟩ := by simpa only [mem_iUnion, exists_prop] using hx hz
    obtain ⟨j, hj, hzj⟩ := by simpa only [mem_iUnion, exists_prop] using hy hz'
    have hnd : ¬ Disjoint (B i) (B j) := fun hd => (disjoint_left.mp hd) hzi hzj
    apply mem_iUnion.mpr
    by_cases he : B i = B j
    · have hij := hInj he
      subst j
      exact ⟨i, mem_iUnion.mpr ⟨(hv _).mpr (Or.inl ⟨hi, hj⟩), hzi⟩⟩
    · rcases hNested i j hnd with h | h
      · have hlt : B i < B j := lt_of_le_of_ne h he
        exact ⟨i, mem_iUnion.mpr ⟨(hv _).mpr (Or.inr (Or.inl ⟨hi, j, hj, hlt⟩)), hzi⟩⟩
      · have hlt : B j < B i := lt_of_le_of_ne h (fun hji => he hji.symm)
        exact ⟨j, mem_iUnion.mpr ⟨(hv _).mpr (Or.inr (Or.inr ⟨hj, i, hi, hlt⟩)), hzj⟩⟩
  have pointCost (i : I) :
      (if u i = true then w i else 0) + (if v i = true then w i else 0) ≤
      (if x i = true then w i else 0) + (if y i = true then w i else 0) := by
    have bnd (e : Bool) : (if e = true then w i else 0) ≤ w i := by
      split <;> simp
    by_cases hxi : x i = true
    · by_cases hyi : y i = true
      · rw [ite_eq_left hxi, ite_eq_left hyi]
        exact add_le_add (bnd _) (bnd _)
      · rw [ite_eq_left hxi, ite_eq_right hyi, add_zero]
        by_cases hvi : v i = true
        · have huu : u i ≠ true := by
            intro H
            have Hv := (hv i).mp hvi
            rcases Hv with Hh | ⟨_, j, hj, hlt⟩ | Hh
            · exact hyi Hh.2
            · exact ((hu _).mp H).2 ⟨j, Or.inr hj, hlt⟩
            · exact hyi Hh.1
          simp [huu, hvi]
        · simpa [hvi] using (bnd (u i))
    · by_cases hyi : y i = true
      · rw [ite_eq_right hxi, ite_eq_left hyi, zero_add]
        by_cases hvi : v i = true
        · have huu : u i ≠ true := by
            intro H
            have Hv := (hv i).mp hvi
            rcases Hv with Hh | Hh | ⟨_, j, hj, hlt⟩
            · exact hxi Hh.1
            · exact hxi Hh.1
            · exact ((hu _).mp H).2 ⟨j, Or.inl hj, hlt⟩
          simp [huu, hvi]
        · simpa [hvi] using (bnd (u i))
      · have huu : u i ≠ true := fun H => ((hu _).mp H).1.elim hxi hyi
        have hvv : v i ≠ true := fun H => ((hv _).mp H).elim
          (fun h => hxi h.1) (fun h => h.elim (fun h => hxi h.1) (fun h => hyi h.1))
        simp [hxi, hyi, huu, hvv]
  calc
    _ ≤ (∑' i, if u i = true then w i else 0) + (∑' i, if v i = true then w i else 0) :=
      add_le_add (cellCoverCapacity_le_of_cover B w u hucover)
        (cellCoverCapacity_le_of_cover B w v hvcover)
    _ ≤ (∑' i, if x i = true then w i else 0) + (∑' i, if y i = true then w i else 0) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum pointCost
    _ ≤ (cellCoverCapacity B w A + δ) + (cellCoverCapacity B w A' + δ) := add_le_add hxc hyc
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

/-- The two Choquet continuities for a nested compact-open basis reduce to
finite ancestors and the cost lower bound for covering one cell. -/
theorem cellCoverCapacity_isChoquet_of_nested
    {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : I → Set X) (w : I → ℝ≥0∞)
    (hBo : ∀ i, IsOpen (B i)) (hBc : ∀ i, IsCompact (B i))
    (hNe : ∀ i, (B i).Nonempty) (hInj : Function.Injective B)
    (hNested : ∀ i j, ¬ Disjoint (B i) (B j) → B i ⊆ B j ∨ B j ⊆ B i)
    (eligible : I → Finset I)
    (hElig : ∀ i j, j ∈ eligible i ↔ B i ⊆ B j)
    (hOne : ∀ i (cs : Finset I), B i ⊆ ⋃ j ∈ cs, B j → w i ≤ ∑ j ∈ cs, w j)
    (hbasis : ∀ (U : Set X), IsOpen U → ∀ x ∈ U, ∃ i, x ∈ B i ∧ B i ⊆ U)
    (hfin : cellCoverCapacity B w univ ≠ ⊤) :
    IsChoquetCapacity (cellCoverCapacity B w) :=
  IsChoquetCapacity.of_open_chain (fun ⦃s t⦄ h => cellCoverCapacity_mono B w (A := s) (A' := t) h) hfin
    (cellCoverCapacity_strong_subadditivity B w hInj hNested
      (fun i => (eligible i).finite_toSet.subset (fun j hj => (hElig i j).mpr hj)))
    (cellCoverCapacity_open_approx B w hBo)
    (cellCoverCapacity_open_chain B w hBc hbasis eligible (fun i j h => (hElig i j).mp h)
      (nestedCell_normalized_cover B w hBo hBc hNe hNested eligible hElig hOne))

end MeasureTheory

