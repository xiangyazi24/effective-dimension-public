/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanFrostmanContent
import Mathlib.MeasureTheory.Measure.Sum

/-! A finite dyadic cut and its measure in Mattila, Theorem 8.8. -/

namespace Kolmogorov.PointToSet.EuclideanFrostmanDyadic

open Set MeasureTheory
variable {d : ℕ}

open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The finite coordinatewise dyadic children of a label. -/
def children (a : Index d) : Finset (Index d) :=
  Fintype.piFinset fun i => Finset.Icc (2 * a i) (2 * a i + 1)

/-- A label is a child exactly when its parent is the given label. -/
theorem mem_children_iff {a b : Index d} : b ∈ children a ↔ parent b = a := by
  simp only [children, Fintype.mem_piFinset, Finset.mem_Icc, parent, funext_iff]
  have h (z q : ℤ) : (2 * q ≤ z ∧ z ≤ 2 * q + 1) ↔ z / 2 = q := by omega
  simp only [h]

/-- Every fine cell lies in a cell at any preceding level. -/
theorem cell_subset_ancestor {n j : ℕ} (h : n ≤ j) (a : Index d) :
    ∃ b, cell j a ⊆ cell n b := by
  induction j, h using Nat.le_induction generalizing a with
  | base => exact ⟨a, Subset.rfl⟩
  | succ k hk ih =>
    obtain ⟨b, hb⟩ := ih (parent a)
    exact ⟨b, (cell_subset_parent k a).trans hb⟩

/-- Distinct cells at the same level are disjoint. -/
theorem cell_subset_compl {n : ℕ} {a b : Index d} (h : a ≠ b) :
    cell n a ⊆ (cell n b)ᶜ := by
  intro p hp hpb
  exact h (hp.symm.trans hpb)

/-- At most one coarse-cell component contributes to any given finer cell. -/
theorem sum_measure_cell_le {S : Finset (Index d)} (μ : Index d → Measure (EuclideanSpace ℝ (Fin d)))
    {n j : ℕ} (hnj : n ≤ j) (b : Index d) (c : ℝ≥0∞)
    (hμ : ∀ a ∈ S, μ a (cell n a)ᶜ = 0)
    (hcell : ∀ a ∈ S, μ a (cell j b) ≤ c) :
    (∑ a ∈ S, μ a) (cell j b) ≤ c := by
  rw [Measure.finsetSum_apply _ _ (cell j b)]
  obtain ⟨a, ha⟩ := cell_subset_ancestor hnj b
  have hz : ∀ z ∈ S, z ≠ a → μ z (cell j b) = 0 := by
    intro z hz hza
    have hm := measure_mono (μ := μ z) (ha.trans (cell_subset_compl hza.symm))
    exact le_antisymm (hm.trans (le_of_eq (hμ z hz))) bot_le
  by_cases hs : a ∈ S
  · rw [Finset.sum_eq_single_of_mem a hs hz]
    exact hcell a hs
  · rw [Finset.sum_eq_zero (fun z hz' => hz z hz' (fun he => hs (he ▸ hz')))]
    exact bot_le

/-- A union of finite cuts costs at most the sum of their separate costs. -/
theorem cost_biUnion_le (t : ℝ≥0) (S : Finset (Index d)) (F : Index d → Finset (Square d)) :
    cost t (S.biUnion F) ≤ ∑ a ∈ S, cost t (F a) := by
  classical
  have hu (A B : Finset (Square d)) : cost t (A ∪ B) ≤ cost t A + cost t B := by
    have he : cost t (A ∪ B) + cost t (A ∩ B) = cost t A + cost t B :=
      Finset.sum_union_inter
    rw [← he]
    exact le_add_of_nonneg_right bot_le
  induction S using Finset.induction_on with
  | empty => simp [cost]
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (hu _ _).trans (add_le_add_right ih _)

private structure CutMeasure (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (n depth : ℕ) (a : Index d) where
  mass : Measure (EuclideanSpace ℝ (Fin d))
  cut : Finset (Square d)
  covers : covering (K ∩ cell n a) cut
  cost_le : cost t cut ≤ mass univ
  total : mass univ ≤ capacity t n
  onK : mass Kᶜ = 0
  onCell : mass (cell n a)ᶜ = 0
  bounds : ∀ j, n ≤ j → j ≤ n + depth → ∀ b, mass (cell j b) ≤ capacity t j

private theorem singleton_cover (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (a : Index d) :
    covering (K ∩ cell n a) {(n, a)} := by
  intro x hx
  simp [hx.2]

private def pointMass (v : ℝ≥0∞) (x : (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  v • Measure.dirac x

private theorem pointMass_apply (v : ℝ≥0∞) (x : (EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin d))) [Decidable (x ∈ U)] : pointMass v x U = if x ∈ U then v else 0 := by
  classical
  rw [pointMass, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases hx : x ∈ U <;> simp [hx]

private theorem CutMeasure.base (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (n : ℕ) (a : Index d) :
    Nonempty (CutMeasure K t n 0 a) := by
  classical
  by_cases H : (K ∩ cell n a).Nonempty
  · obtain ⟨x, hx⟩ := H
    refine ⟨⟨pointMass (capacity t n) x, {(n, a)}, singleton_cover K n a, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [cost, pointMass_apply]
    · simp [pointMass_apply]
    · simp [pointMass_apply, hx.1]
    · simp [pointMass_apply, hx.2]
    · intro j hj hj' b
      obtain rfl : j = n := by omega
      rw [pointMass_apply]
      split <;> simp
  · refine ⟨⟨0, ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have h := Set.not_nonempty_iff_eq_empty.mp H
      rw [h]
      exact empty_subset _
    all_goals simp [cost]

private theorem CutMeasure.combine (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0)
    (n depth : ℕ) (a : Index d) (f : ∀ b, CutMeasure K t (n + 1) depth b) :
    Nonempty (CutMeasure K t n (depth + 1) a) := by
  classical
  let S := children a
  let M : Measure (EuclideanSpace ℝ (Fin d)) := ∑ b ∈ S, (f b).mass
  let F : Finset (Square d) := S.biUnion fun b => (f b).cut
  have MF : cost t F ≤ M univ := by
    dsimp only [M]
    rw [Measure.finsetSum_apply _ _ univ]
    exact (cost_biUnion_le _ _ _).trans (Finset.sum_le_sum fun b _ => (f b).cost_le)
  have Mfin : M univ ≠ ⊤ := by
    dsimp only [M]
    rw [Measure.finsetSum_apply _ _ univ]
    exact ENNReal.sum_ne_top.mpr
      (fun b _ => ne_top_of_le_ne_top (capacity_ne_top _ _) (f b).total)
  have MFcovers : covering (K ∩ cell n a) F := by
    intro x hx
    let b := label (n + 1) x
    have hb : b ∈ S := mem_children_iff.mpr ((label_parent n x).trans hx.2)
    have hcover := (f b).covers ⟨hx.1, (rfl : x ∈ cell (n + 1) b)⟩
    simp only [mem_iUnion] at hcover ⊢
    rcases hcover with ⟨q, hq, hxq⟩
    exact ⟨q, Finset.mem_biUnion.mpr ⟨b, hb, hq⟩, hxq⟩
  have MK : M Kᶜ = 0 := by
    dsimp only [M]
    rw [Measure.finsetSum_apply _ _ Kᶜ]
    simp only [CutMeasure.onK, Finset.sum_const_zero]
  have MC : M (cell n a)ᶜ = 0 := by
    dsimp only [M]
    rw [Measure.finsetSum_apply _ _ (cell n a)ᶜ]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hsub := cell_subset_parent n b
    rw [mem_children_iff.mp hb] at hsub
    exact le_antisymm ((measure_mono (compl_subset_compl.mpr hsub)).trans (le_of_eq (f b).onCell))
      bot_le
  have MB (j : ℕ) (hj : n + 1 ≤ j) (hj' : j ≤ n + (depth + 1)) (b : Index d) :
      M (cell j b) ≤ capacity t j :=
    sum_measure_cell_le (fun q => (f q).mass) hj _ _
      (fun q _ => (f q).onCell) (fun q _ => (f q).bounds j hj (by omega) b)
  by_cases hs : M univ ≤ capacity t n
  · refine ⟨⟨M, F, MFcovers, MF, hs, MK, MC, ?_⟩⟩
    intro j hj hj' b
    by_cases h : j = n
    · subst j
      exact (measure_mono (subset_univ _)).trans hs
    · exact MB j (by omega) hj' b
  · let c := capacity t n / M univ
    have hM0 : M univ ≠ 0 := ne_of_gt ((capacity_pos t n).trans (lt_of_not_ge hs))
    have hc : c ≤ 1 := by
      exact (ENNReal.div_le_iff hM0 Mfin).mpr (by simpa using le_of_not_ge hs)
    have hcM : (c • M) univ = capacity t n := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.div_mul_cancel hM0 Mfin
    refine ⟨⟨c • M, {(n, a)}, singleton_cover K n a, ?_, hcM.le, ?_, ?_, ?_⟩⟩
    · simp [cost, hcM]
    · rw [Measure.smul_apply, smul_eq_mul, MK, mul_zero]
    · rw [Measure.smul_apply, smul_eq_mul, MC, mul_zero]
    · intro j hj hj' b
      by_cases h : j = n
      · subst j
        exact (measure_mono (subset_univ _)).trans hcM.le
      · rw [Measure.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left bot_le hc).trans (MB j (by omega) hj' b)

private theorem exists_cutMeasure (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0)
    (depth n : ℕ) (a : Index d) : Nonempty (CutMeasure K t n depth a) := by
  induction depth generalizing n a with
  | zero => exact CutMeasure.base K t n a
  | succ depth ih =>
    exact CutMeasure.combine K t n depth a (fun b => Classical.choice (ih (n + 1) b))

private theorem exists_root_finset {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ S : Finset (Index d), ∀ x ∈ K, label 0 x ∈ S := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let I : Finset ℤ := Finset.Icc ⌊-R⌋ ⌊R⌋
  refine ⟨Fintype.piFinset fun _ => I, ?_⟩
  intro x hx
  have H (i : Fin d) : coord 0 x i ∈ I := by
    have hb : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (hR x hx)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    have h₁ := Int.floor_mono hl
    have h₂ := Int.floor_mono hu
    simpa [I, coord, side, Finset.mem_Icc] using And.intro h₁ h₂
  simpa only [Fintype.mem_piFinset, label] using H

/-- A positive dyadic content lower bound yields finite measures with bounded cell masses through any prescribed depth. -/
theorem exists_finite_measure_of_content {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (t : ℝ≥0)
    {c : ℝ≥0∞} (hc : ∀ F, covering K F → c ≤ cost t F) (N : ℕ) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), c ≤ μ univ ∧ μ univ ≠ ⊤ ∧ μ Kᶜ = 0 ∧
      ∀ j ≤ N, ∀ b, μ (cell j b) ≤ capacity t j := by
  classical
  obtain ⟨S, hS⟩ := exists_root_finset hK
  let f (a : Index d) : CutMeasure K t 0 N a := Classical.choice
    (exists_cutMeasure K t N 0 a)
  let M : Measure (EuclideanSpace ℝ (Fin d)) := ∑ a ∈ S, (f a).mass
  let F : Finset (Square d) := S.biUnion fun a => (f a).cut
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · have hF : covering K F := by
      intro x hx
      let b := label 0 x
      have hb := hS x hx
      have hcover := (f b).covers ⟨hx, (rfl : x ∈ cell 0 b)⟩
      simp only [mem_iUnion] at hcover ⊢
      rcases hcover with ⟨q, hq, hxq⟩
      exact ⟨q, Finset.mem_biUnion.mpr ⟨b, hb, hq⟩, hxq⟩
    dsimp only [M]
    rw [Measure.finsetSum_apply _ _ univ]
    exact ((hc F hF).trans (cost_biUnion_le _ _ _)).trans
      (Finset.sum_le_sum fun b _ => (f b).cost_le)
  · dsimp only [M]
    rw [Measure.finsetSum_apply _ _ univ]
    exact ENNReal.sum_ne_top.mpr
      (fun b _ => ne_top_of_le_ne_top (capacity_ne_top _ _) (f b).total)
  · dsimp only [M]
    rw [Measure.finsetSum_apply _ _ Kᶜ]
    simp only [CutMeasure.onK, Finset.sum_const_zero]
  · intro j hj b
    exact sum_measure_cell_le (fun q => (f q).mass) (Nat.zero_le j) _ _
      (fun q _ => (f q).onCell)
      (fun q _ => (f q).bounds j (Nat.zero_le j) (by simpa using hj) b)

end
end Kolmogorov.PointToSet.EuclideanFrostmanDyadic
