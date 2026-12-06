/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeValid
import EffectiveDimension.Distance.FiedlerStullMarkerTarget

/-!
# Points of the limit set of the marker tree are marker targets

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

A point in every level union of the tree lies on an infinite branch of good stages: for each depth
choose a node whose ball contains the point, and take, along an ultrafilter finer than the
cofinite filter, the limit of the ancestors of that node at each fixed depth (a finite set).
The branch is a chain of good stages, so the point is a marker-stage target.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal

noncomputable section

namespace MarkerTree

theorem tail_iterate {α : Type*} (k : ℕ) (l : List α) : List.tail^[k] l = l.drop k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases l <;> simp

/-- A point of the limit set lies on an infinite branch of the tree. -/
theorem exists_branch (A : Set ℕ) {y : PlanePoint} (hy : y ∈ (tree A).limitSet) :
    ∃ b : ℕ → List RawStage, b 0 = [] ∧ (∀ d, b d ∈ treeNodes A d) ∧
      (∀ d, (b (d + 1)).tail = b d) ∧ ∀ d, y ∈ (tree A).ball (b d) := by
  classical
  have hlevel : ∀ D, ∃ l ∈ treeNodes A D, y ∈ (tree A).ball l := fun D => by
    have := Set.mem_iInter.mp hy D
    simpa [WeightedTree.level, tree] using this
  choose lD hlD hyD using hlevel
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let anc : ℕ → ℕ → List RawStage := fun d D => (lD D).drop (D - d)
  have hanc : ∀ d D, d ≤ D → anc d D ∈ treeNodes A d ∧ y ∈ (tree A).ball (anc d D) := by
    intro d D hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hv := (tree_valid A).iter_mem k d (lD (d + k)) (hlD _)
    have hb := (tree_valid A).ball_subset k d (lD (d + k)) (hlD _)
    have hiter : (tree A).par^[k] = List.tail^[k] := rfl
    rw [hiter, tail_iterate] at hv hb
    have e : d + k - d = k := by omega
    refine ⟨?_, ?_⟩
    · show (lD (d + k)).drop (d + k - d) ∈ treeNodes A d
      rw [e]; exact hv
    · show y ∈ (tree A).ball ((lD (d + k)).drop (d + k - d))
      rw [e]; exact hb (hyD _)
  have hex : ∀ d, ∃ a ∈ treeNodes A d, {D | anc d D = a} ∈ (𝒰 : Filter ℕ) := by
    intro d
    have hev : {D | d ≤ D} ∈ (𝒰 : Filter ℕ) := hU (mem_atTop d)
    have hsub : {D | d ≤ D} ⊆ ⋃ a ∈ ((treeNodes A d : Finset (List RawStage)) : Set (List RawStage)),
        {D | anc d D = a} := by
      intro D hD
      simp only [Set.mem_iUnion]
      exact ⟨anc d D, (hanc d D hD).1, rfl⟩
    have hbig := mem_of_superset hev hsub
    exact (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hbig
  choose b hb hbU using hex
  have hle : ∀ d, ∃ D, d ≤ D ∧ anc d D = b d := by
    intro d
    obtain ⟨D, hD1, hD2⟩ := Filter.nonempty_of_mem
      (inter_mem (hbU d) (hU (mem_atTop d)))
    exact ⟨D, hD2, hD1⟩
  refine ⟨b, ?_, hb, ?_, ?_⟩
  · simpa [treeNodes] using hb 0
  · intro d
    obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ := Filter.nonempty_of_mem
      (inter_mem (inter_mem (hbU (d + 1)) (hbU d)) (hU (mem_atTop (d + 1))))
    have hD1' : anc (d + 1) D = b (d + 1) := hD1
    have hD2' : anc d D = b d := hD2
    have hD3' : d + 1 ≤ D := hD3
    rw [← hD1', ← hD2']
    show ((lD D).drop (D - (d + 1))).tail = (lD D).drop (D - d)
    rw [List.tail_drop]
    congr 1
    omega
  · intro d
    obtain ⟨D, hD, hDe⟩ := hle d
    have := (hanc d D hD).2
    rwa [hDe] at this

/-- A point of the limit set is the limit of a chain of good stages. -/
theorem exists_chain (A : Set ℕ) {y : PlanePoint} (hy : y ∈ (tree A).limitSet) :
    ∃ c : ∀ m, StageCentre (m + 1),
      (∀ m, ParentOK (m + 1) (chainParentR c m) (chainParentP c m)) ∧
      (∀ m, StageGood A (m + 1) (chainParentR c m) (chainParentP c m) (c m) 16 12) ∧
      (∀ m, dist y ((euclideanPresentation 2).ι (ratVecCode (c m).R)) ≤
        dyadicRadius (stageCeiling (c m).L + 2)) := by
  obtain ⟨b, hb0, hb, htail, hball⟩ := exists_branch A hy
  have hstep : ∀ m, ∃ c : StageCentre (m + 1), c.R = (chainState (b (m + 1))).1 ∧
      stageCeiling c.L = (chainState (b (m + 1))).2 ∧
      StageGood A (m + 1) (chainState (b m)).1 (chainState (b m)).2 c 16 12 := by
    intro m
    obtain ⟨t, l, hbl, hl, ht⟩ := mem_treeNodes_succ.mp (hb (m + 1))
    have hl' : l = b m := by
      have := htail m
      rw [hbl] at this
      simpa using this
    subst hl'
    obtain ⟨c, h1, h2, h3⟩ := exists_centre_of_mem A hl (parentOK_of_mem A m _ hl) ht
    rw [← hbl] at h1 h2
    exact ⟨c, h1, h2, h3⟩
  choose c hcR hck hcg using hstep
  have hR : ∀ m, chainParentR c m = (chainState (b m)).1 := by
    intro m
    cases m with
    | zero => rw [hb0]; rfl
    | succ m => exact hcR m
  have hP : ∀ m, chainParentP c m = (chainState (b m)).2 := by
    intro m
    cases m with
    | zero => rw [hb0]; rfl
    | succ m => exact hck m
  refine ⟨c, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [hR, hP]; exact parentOK_of_mem A m _ (hb m)
  · rw [hR, hP]; exact hcg m
  · have h := hball (m + 1)
    have h' : dist y ((euclideanPresentation 2).ι (ratVecCode (chainState (b (m + 1))).1)) ≤
        dyadicRadius ((chainState (b (m + 1))).2 + 2) := Metric.mem_closedBall.mp h
    rw [hcR m, hck m]
    exact h'

/-- Every point of the limit set of the marker tree is a marker-stage target. -/
theorem markerStageTarget_of_mem_limitSet (A : Set ℕ) {y : PlanePoint}
    (hy : y ∈ (tree A).limitSet) : MarkerStageTarget A y := by
  obtain ⟨c, hpar, hgood, hball⟩ := exists_chain A hy
  obtain ⟨E, hE⟩ := limit_contract_of_chain A 16 12
  obtain ⟨h1, h2⟩ := hE c y hpar hgood hball
  exact ⟨fun n => (c n).L, fun n => oracleNatComplexity A (ratVecCode (c n).P),
    fun n => 2 * (n + 3) + E, fun n => 2 * (stageLog (n + 1) + 1) + E,
    fun n => stageLog (n + 1), E + 1, h1, h2⟩

end MarkerTree

end

end Kolmogorov.PointToSet
