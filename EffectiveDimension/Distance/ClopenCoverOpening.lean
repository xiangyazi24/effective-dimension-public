/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OpenCapacityCriterion
import EffectiveDimension.Distance.FiniteHitCompact

/-! Weighted covers by compact open cells. Finite normalized covers are
enough to prove increasing continuity on opens. -/

namespace MeasureTheory

open Set
open scoped ENNReal BigOperators

noncomputable def cellCoverCapacity {X I : Type*}
    (B : I → Set X) (w : I → ℝ≥0∞) (A : Set X) : ℝ≥0∞ :=
  ⨅ (x : I → Bool) (_ : A ⊆ ⋃ i, ⋃ (_ : x i = true), B i),
    ∑' i, if x i = true then w i else 0

theorem cellCoverCapacity_le_of_cover {X I : Type*}
    (B : I → Set X) (w : I → ℝ≥0∞) {A : Set X} (x : I → Bool)
    (hx : A ⊆ ⋃ i, ⋃ (_ : x i = true), B i) :
    cellCoverCapacity B w A ≤ ∑' i, if x i = true then w i else 0 :=
  iInf_le_of_le x (iInf_le_of_le hx le_rfl)

theorem cellCoverCapacity_mono {X I : Type*} (B : I → Set X) (w : I → ℝ≥0∞)
    {A A' : Set X} (h : A ⊆ A') : cellCoverCapacity B w A ≤ cellCoverCapacity B w A' :=
  le_iInf fun x => le_iInf fun hx => cellCoverCapacity_le_of_cover B w x (h.trans hx)

theorem cellCoverCapacity_open_approx
    {X I : Type*} [TopologicalSpace X] (B : I → Set X) (w : I → ℝ≥0∞)
    (hBo : ∀ i, IsOpen (B i)) (A : Set X) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ cellCoverCapacity B w U ≤ cellCoverCapacity B w A + ε := by
  by_cases hA : cellCoverCapacity B w A = ⊤
  · exact ⟨univ, isOpen_univ, subset_univ _, by simp [hA]⟩
  have hlt := ENNReal.lt_add_right hA hε.ne'
  rw [cellCoverCapacity, iInf_lt_iff] at hlt
  obtain ⟨x, hx⟩ := hlt
  rw [iInf_lt_iff] at hx
  obtain ⟨hx, hcost⟩ := hx
  exact ⟨_, isOpen_iUnion fun i => isOpen_iUnion fun _ => hBo i, hx,
    (cellCoverCapacity_le_of_cover B w x Subset.rfl).trans hcost.le⟩

/-- Open-chain continuity follows from the finite normalization rule.
The rule is combinatorial: in a finite union of cells, an affordable
finite cover can be chosen to meet an eligible ancestor of each listed
cell. The topology inside cells is not used beyond compactness. -/
theorem cellCoverCapacity_open_chain
    {X I : Type*} [TopologicalSpace X] (B : I → Set X) (w : I → ℝ≥0∞)
    (hBc : ∀ i, IsCompact (B i))
    (hbasis : ∀ (U : Set X), IsOpen U → ∀ x ∈ U, ∃ i, x ∈ B i ∧ B i ⊆ U)
    (eligible : I → Finset I)
    (hAnc : ∀ i j, j ∈ eligible i → B i ⊆ B j)
    (hNorm : ∀ (qs : Finset I) (b : ℝ≥0∞),
      cellCoverCapacity B w (⋃ i ∈ qs, B i) < b →
      ∃ cs : Finset I, (∑ i ∈ cs, w i) ≤ b ∧ ∀ i ∈ qs, ∃ j ∈ eligible i, j ∈ cs)
    (U : ℕ → Set X) (hU : Monotone U) (hUo : ∀ n, IsOpen (U n)) :
    cellCoverCapacity B w (⋃ n, U n) = ⨆ n, cellCoverCapacity B w (U n) := by
  classical
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hf
    let D := ⨆ n, cellCoverCapacity B w (U n)
    let J := {i : I // B i ⊆ ⋃ n, U n}
    let b : ℝ≥0∞ := D + ε
    have hb : D < b := ENNReal.lt_add_right hf.ne (ENNReal.coe_ne_zero.mpr hε.ne')
    have cover_stage (i : J) : ∃ n, B i.1 ⊆ U n := by
      obtain ⟨t, ht⟩ := (hBc i.1).elim_finite_subcover U hUo i.2
      refine ⟨t.sup id, fun x hx => ?_⟩
      obtain ⟨n, hn, hxn⟩ := by simpa only [mem_iUnion, exists_prop] using ht hx
      exact hU (Finset.le_sup hn) hxn
    choose n hn using cover_stage
    have hF : ∀ qs : Finset J, ∃ cs : Finset I,
        (∑ i ∈ cs, w i) ≤ b ∧ ∀ j ∈ qs, ∃ i ∈ eligible j.1, i ∈ cs := by
      intro qs
      let q := qs.image Subtype.val
      have hcover : (⋃ i ∈ q, B i) ⊆ U (qs.sup n) := by
        intro x hx
        simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact hU (Finset.le_sup hj) (hn j hxi)
      have hq : cellCoverCapacity B w (⋃ i ∈ q, B i) < b :=
        (cellCoverCapacity_mono B w hcover).trans_lt ((le_iSup
          (fun n => cellCoverCapacity B w (U n)) (qs.sup n)).trans_lt hb)
      obtain ⟨cs, hcs, hhit⟩ := hNorm q b hq
      exact ⟨cs, hcs, fun j hj => hhit _ (Finset.mem_image_of_mem _ hj)⟩
    obtain ⟨x, hxc, hhit⟩ := exists_weighted_selection_of_finite_hits w b
      (fun j : J => eligible j.1) hF
    have hx : (⋃ n, U n) ⊆ ⋃ i, ⋃ (_ : x i = true), B i := by
      intro a ha
      obtain ⟨j, haj, hj⟩ := hbasis _ (isOpen_iUnion hUo) a ha
      obtain ⟨i, hi, hxi⟩ := hhit ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hxi, hAnc j i hi haj⟩⟩
    exact (cellCoverCapacity_le_of_cover B w x hx).trans hxc
  · exact iSup_le fun n => cellCoverCapacity_mono B w (subset_iUnion _ n)

end MeasureTheory

