/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Supremal extension of finite-set contents

An increasing family of monotone, finitely subadditive finite-set contents
extends to an outer measure on any ambient space. The extension only sees the
indicated countable point presentation (the construction itself does not need
countability) and recovers the full stage supremum on finite presented sets.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal
open MeasureTheory

section

variable {Q X : Type*} [DecidableEq Q]

/-- A family of finite-set contents with common range bound and nondecreasing
stage values. All requirements are pointwise and concern finite sets only. -/
structure FiniteStageContent (Q : Type*) [DecidableEq Q] where
  /-- Value of a finite report at the indicated stage. -/
  value : ℕ → Finset Q → ℝ≥0∞
  /-- Reported value of the empty set. -/
  empty : ∀ t, value t ∅ = 0
  /-- Monotonicity within each stage. -/
  mono_set : ∀ t, Monotone (value t)
  /-- Monotonicity of each input as stages advance. -/
  mono_stage : ∀ A, Monotone (fun t => value t A)
  /-- Finite subadditivity at each stage. -/
  union_le : ∀ t A B, value t (A ∪ B) ≤ value t A + value t B
  /-- Uniform normalization. -/
  le_one : ∀ t A, value t A ≤ 1

private theorem content_biUnion_le {ι : Type*} (c : FiniteStageContent Q)
    (t : ℕ) (I : Finset ι) (f : ι → Finset Q) :
    c.value t (I.biUnion f) ≤ ∑ i ∈ I, c.value t (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [c.empty]
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (c.union_le _ _ _).trans (add_le_add_right ih _)

/-- Extend a staged content by taking the supremum over stages and all finite
point sets whose images are contained in the requested ambient set. -/
noncomputable def FiniteStageContent.toOuterMeasure (c : FiniteStageContent Q)
    (point : Q → X) : OuterMeasure X where
  measureOf E := ⨆ t : ℕ, ⨆ A : {A : Finset Q // ∀ q ∈ A, point q ∈ E}, c.value t A.1
  empty := by
    apply le_antisymm _ (zero_le)
    apply iSup_le
    intro t
    apply iSup_le
    intro A
    have he : A.1 = ∅ := Finset.eq_empty_iff_forall_notMem.2
      (fun q hq => A.2 q hq)
    rw [he, c.empty]
  mono := by
    intro E F h
    apply iSup_le
    intro t
    apply iSup_le
    intro A
    exact (le_iSup (fun B : {B : Finset Q // ∀ q ∈ B, point q ∈ F} => c.value t B.1)
      ⟨A.1, fun q hq => h (A.2 q hq)⟩).trans
        (le_iSup (fun s : ℕ => ⨆ B : {B : Finset Q // ∀ q ∈ B, point q ∈ F}, c.value s B.1) t)
  iUnion_nat := by
    classical
    intro E _
    apply iSup_le
    intro t
    apply iSup_le
    intro A
    have hA : (point '' (A.1 : Set Q)).Finite := A.1.finite_toSet.image _
    have hcover : point '' (A.1 : Set Q) ⊆ ⋃ i, E i := by
      rintro _ ⟨q, hq, rfl⟩
      exact A.2 q hq
    obtain ⟨I₀, hI₀, hI⟩ := Set.finite_subset_iUnion hA hcover
    let I := hI₀.toFinset
    let f (i : ℕ) := A.1.filter (fun q => point q ∈ E i)
    have hsub : A.1 ⊆ I.biUnion f := by
      intro q hq
      have hm := hI ⟨q, hq, rfl⟩
      simp only [Set.mem_iUnion] at hm
      obtain ⟨i, hi, hqi⟩ := hm
      exact Finset.mem_biUnion.2 ⟨i, hI₀.mem_toFinset.2 hi,
        Finset.mem_filter.2 ⟨hq, hqi⟩⟩
    calc
      _ ≤ c.value t (I.biUnion f) := c.mono_set _ hsub
      _ ≤ ∑ i ∈ I, c.value t (f i) := content_biUnion_le c t I f
      _ ≤ ∑ i ∈ I, (⨆ s : ℕ, ⨆ B : {B : Finset Q // ∀ q ∈ B, point q ∈ E i},
          c.value s B.1) := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_iSup (fun B : {B : Finset Q // ∀ q ∈ B, point q ∈ E i} =>
          c.value t B.1) ⟨f i, fun q hq => (Finset.mem_filter.1 hq).2⟩).trans
            (le_iSup (fun s : ℕ => ⨆ B : {B : Finset Q // ∀ q ∈ B, point q ∈ E i},
              c.value s B.1) t)
      _ ≤ _ := ENNReal.sum_le_tsum I

/-- Evaluation of the supremal extension on an arbitrary set. -/
theorem FiniteStageContent.toOuterMeasure_apply (c : FiniteStageContent Q)
    (point : Q → X) (E : Set X) :
    c.toOuterMeasure point E =
      ⨆ t : ℕ, ⨆ A : {A : Finset Q // ∀ q ∈ A, point q ∈ E}, c.value t A.1 := rfl

/-- The outer measure of any set is at most one. -/
theorem FiniteStageContent.toOuterMeasure_le_one (c : FiniteStageContent Q)
    (point : Q → X) (E : Set X) : c.toOuterMeasure point E ≤ 1 := by
  rw [c.toOuterMeasure_apply]
  exact iSup_le fun t => iSup_le fun A => c.le_one t A.1

/-- The extension vanishes outside the range of the presented points. -/
theorem FiniteStageContent.toOuterMeasure_range_compl (c : FiniteStageContent Q)
    (point : Q → X) : c.toOuterMeasure point (Set.range point)ᶜ = 0 := by
  rw [c.toOuterMeasure_apply]
  apply le_antisymm _ (zero_le)
  refine iSup_le fun t => iSup_le fun A => ?_
  have he : A.1 = ∅ := Finset.eq_empty_iff_forall_notMem.2
    (fun q hq => A.2 q hq ⟨q, rfl⟩)
  rw [he, c.empty]

/-- If the point map is injective, the extension agrees on finite presented
sets with the supremum of the finite stage values. -/
theorem FiniteStageContent.toOuterMeasure_image (c : FiniteStageContent Q)
    (point : Q → X) (hp : Function.Injective point) (A : Finset Q) :
    c.toOuterMeasure point (point '' (A : Set Q)) = ⨆ t, c.value t A := by
  rw [c.toOuterMeasure_apply]
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun B => ?_
    refine (c.mono_set t (show B.1 ⊆ A from ?_)).trans (le_iSup (fun s : ℕ => c.value s A) t)
    intro q hq
    obtain ⟨q', hq', he⟩ := B.2 q hq
    exact (hp he) ▸ hq'
  · refine iSup_le fun t => ?_
    exact (le_iSup (fun B : {B : Finset Q // ∀ q ∈ B, point q ∈ point '' (A : Set Q)} =>
      c.value t B.1) ⟨A, fun q hq => ⟨q, hq, rfl⟩⟩).trans
        (le_iSup (fun s : ℕ =>
          ⨆ B : {B : Finset Q // ∀ q ∈ B, point q ∈ point '' (A : Set Q)}, c.value s B.1) t)

end

end Kolmogorov.PointToSet
