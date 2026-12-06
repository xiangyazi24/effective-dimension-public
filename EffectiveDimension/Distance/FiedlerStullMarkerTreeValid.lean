/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeGood
import EffectiveDimension.Distance.WeightedTreeMeasure

/-!
# The marker tree is a weighted nested tree

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

The nodes of depth `d` carry admissible parent data, their balls are nested, the weights of the
children of a node add up to the weight of the node, and the weight of the root is one. So the
abstract construction of `WeightedTreeMeasure` applies to the tree of good marker stages.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

namespace MarkerTree

/-- The tree of good marker stages as a weighted tree in the plane. -/
def tree (A : Set ℕ) : WeightedTree (List RawStage) where
  V := treeNodes A
  par := List.tail
  cen := fun l => (euclideanPresentation 2).ι (ratVecCode (chainState l).1)
  rad := fun l => dyadicRadius ((chainState l).2 + 2)
  wt := listWeight A

theorem parentOK_root : ParentOK 1 (chainState []).1 (chainState []).2 := by
  refine ⟨fun t => ⟨0, by simp [chainState]⟩, ?_⟩
  have h0 : (chainState []).2 = 0 := rfl
  rw [h0, Nat.mul_zero]
  exact Nat.zero_le _

/-- The stage centre realising a good move of a node, with the facts the tree needs. -/
theorem exists_centre_of_mem (A : Set ℕ) {d : ℕ} {l : List RawStage} {t : RawStage}
    (hl : l ∈ treeNodes A d) (hpar : ParentOK (d + 1) (chainState l).1 (chainState l).2)
    (ht : t ∈ goodMoves A (d + 1) (chainState l)) :
    ∃ c : StageCentre (d + 1), c.R = (chainState (t :: l)).1 ∧
      stageCeiling c.L = (chainState (t :: l)).2 ∧
      StageGood A (d + 1) (chainState l).1 (chainState l).2 c 16 12 := by
  obtain ⟨c, hP, hL, hi, hj, hg⟩ := goodMove_stageGood A (by omega) hpar (t := t)
    (by simpa using ht)
  refine ⟨c, ?_, ?_, hg⟩
  · have : chainState (t :: l) = stageStep (l.length + 1) (chainState l) t := rfl
    rw [this, length_of_mem_treeNodes hl]
    simp only [stageStep]
    unfold StageCentre.R
    rw [hP, hL, hi, hj]
  · have : chainState (t :: l) = stageStep (l.length + 1) (chainState l) t := rfl
    rw [this, length_of_mem_treeNodes hl]
    simp only [stageStep]
    rw [hL]

/-- Every node carries an admissible parent datum. -/
theorem parentOK_of_mem (A : Set ℕ) :
    ∀ d, ∀ l ∈ treeNodes A d, ParentOK (d + 1) (chainState l).1 (chainState l).2 := by
  intro d
  induction d with
  | zero =>
    intro l hl
    have : l = [] := by simpa [treeNodes] using hl
    subst this
    exact parentOK_root
  | succ d ih =>
    intro v hv
    obtain ⟨t, l, rfl, hl, ht⟩ := mem_treeNodes_succ.mp hv
    obtain ⟨c, hR, hk, hg⟩ := exists_centre_of_mem A hl (ih l hl) ht
    have := hg.parentOK_next (by omega : 1 ≤ d + 1)
    rw [hR, hk] at this
    exact this

/-- The balls of the tree are nested. -/
theorem ball_subset_of_mem (A : Set ℕ) {d : ℕ} {t : RawStage} {l : List RawStage}
    (hl : l ∈ treeNodes A d) (ht : t ∈ goodMoves A (d + 1) (chainState l)) :
    (tree A).ball (t :: l) ⊆ (tree A).ball l := by
  have hpar := parentOK_of_mem A d l hl
  obtain ⟨c, hR, hk, hg⟩ := exists_centre_of_mem A hl hpar ht
  intro y hy
  have hy' : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2) := by
    have := Metric.mem_closedBall.mp hy
    simpa [tree, hR, hk] using this
  have hpm : (chainState l).2 ≤ stageScale (d + 1) := by
    have := hpar.small
    omega
  have := hg.nested (by omega : 1 ≤ d + 1) hpm hy'
  exact Metric.mem_closedBall.mpr (by simpa [tree] using this)

/-- The tree of good marker stages is a valid weighted tree. -/
theorem tree_valid (A : Set ℕ) : (tree A).Valid := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [tree, treeNodes, listWeight]
  · intro d v hv
    obtain ⟨t, l, rfl, hl, -⟩ := mem_treeNodes_succ.mp hv
    simpa [tree] using hl
  · intro d u hu
    have hsum : ∑ v ∈ (goodMoves A (d + 1) (chainState u)).image (fun t => t :: u),
        listWeight A v = listWeight A u := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      exact sum_listWeight_children A u (d + 1) (by rw [length_of_mem_treeNodes hu])
    refine Eq.trans (Finset.sum_congr ?_ (fun _ _ => rfl)) hsum
    ext v
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hv, hp⟩
      obtain ⟨t, l, rfl, hl, ht⟩ := mem_treeNodes_succ.mp hv
      have : l = u := hp
      subst this
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_treeNodes_succ.mpr ⟨t, u, rfl, hu, ht⟩, rfl⟩
  · intro d v _
    exact (dyadicRadius_pos' _).le
  · intro d v hv
    obtain ⟨t, l, rfl, hl, ht⟩ := mem_treeNodes_succ.mp hv
    exact ball_subset_of_mem A hl ht

end MarkerTree

end

end Kolmogorov.PointToSet
