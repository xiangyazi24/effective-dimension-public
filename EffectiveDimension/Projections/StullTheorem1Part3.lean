/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullJoycePreissLimit
import EffectiveDimension.Projections.StullPackingCompact

/-! # Stull, optimal oracles, Theorem 1(3)

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2), Theorem 1(3):
if `E ⊆ ℝⁿ` is compact and `𝓟ˢ(E) > 0`, then there is a compact `F ⊆ E` with
`0 < 𝓟ˢ(F) < ∞`. Here `𝓟ˢ` is Stull's packing measure `stullDiamPackingMeasure`, built from
closed balls of diameter at most `δ` with weight `diamˢ` exactly as printed.

* `stull_optimal_theorem1_part3`: the statement for `0 ≤ s`.
* `stull_optimal_theorem1_part3_false_of_neg`: for `s < 0` the statement is false, since
  `𝓟ˢ(S) = ∞` for every nonempty `S`.
-/

set_option linter.unusedSectionVars false

namespace Kolmogorov.PointToSet

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

section General

variable {X : Type*} [MetricSpace X]

theorem stullPackingContent_mono (s : ℝ) {E E' : Set X} (h : E ⊆ E') (δ : ℝ) :
    stullPackingContent s E δ ≤ stullPackingContent s E' δ := by
  refine iSup₂_le fun F hF => ?_
  have hF' : IsStullPacking E' δ F := by
    refine ⟨fun B hB => ?_, hF.2⟩
    obtain ⟨x, hx, r, hr, hB', hd⟩ := hF.1 hB
    exact ⟨x, h hx, r, hr, hB', hd⟩
  exact le_iSup₂ (f := fun F (_ : IsStullPacking E' δ F) =>
    ∑' B : F, Metric.ediam (B : Set X) ^ s) F hF'

theorem stullPackingPremeasure_le_content (s : ℝ) (E : Set X) {δ : ℝ} (hδ : 0 < δ) :
    stullPackingPremeasure s E ≤ stullPackingContent s E δ := by
  unfold stullPackingPremeasure
  exact iInf₂_le δ hδ

/-- The single ball `closedBall x 0` centred in `E`. -/
theorem ediam_singleton_rpow_le_content (s : ℝ) {E : Set X} {x : X} (hx : x ∈ E) (δ : ℝ) : Metric.ediam ({x} : Set X) ^ s ≤ stullPackingContent s E δ := by
  have hF : IsStullPacking E δ {closedBall x 0} := by
    refine ⟨?_, Set.pairwiseDisjoint_singleton _ _⟩
    intro B hB
    rw [Set.mem_singleton_iff] at hB
    subst hB
    refine ⟨x, hx, 0, le_rfl, rfl, ?_⟩
    rw [closedBall_zero, Metric.ediam_singleton]
    exact zero_le
  refine le_trans ?_ (le_iSup₂ (f := fun F (_ : IsStullPacking E δ F) =>
    ∑' B : F, Metric.ediam (B : Set X) ^ s) _ hF)
  rw [tsum_singleton (closedBall x 0) (fun B => Metric.ediam B ^ s), closedBall_zero]

/-- For `s < 0` every nonempty set has infinite premeasure. -/
theorem stullPackingPremeasure_eq_top_of_neg {s : ℝ} (hs : s < 0) {E : Set X}
    (hE : E.Nonempty) : stullPackingPremeasure s E = ⊤ := by
  obtain ⟨x, hx⟩ := hE
  unfold stullPackingPremeasure
  refine le_antisymm le_top (le_iInf₂ fun δ hδ => ?_)
  have := ediam_singleton_rpow_le_content s hx δ
  rwa [Metric.ediam_singleton, ENNReal.zero_rpow_of_neg hs] at this

/-- For `s < 0` every nonempty set has infinite packing measure. -/
theorem stullDiamPackingMeasure_eq_top_of_neg {s : ℝ} (hs : s < 0) {E : Set X}
    (hE : E.Nonempty) : stullDiamPackingMeasure s E = ⊤ := by
  obtain ⟨x, hx⟩ := hE
  unfold stullDiamPackingMeasure
  refine le_antisymm le_top (le_iInf₂ fun U hU => ?_)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hU hx)
  refine le_trans ?_ (ENNReal.le_tsum n)
  exact (stullPackingPremeasure_eq_top_of_neg hs ⟨x, hn⟩).symm.le

theorem stullPackingContent_singleton_zero_le (x : X) (δ : ℝ) :
    stullPackingContent 0 ({x} : Set X) δ ≤ 1 := by
  refine iSup₂_le fun F hF => ?_
  have hsub : F.Subsingleton := by
    intro B hB B' hB'
    by_contra hne
    obtain ⟨y, hy, r, hr, rfl, -⟩ := hF.1 hB
    obtain ⟨y', hy', r', hr', rfl, -⟩ := hF.1 hB'
    rw [Set.mem_singleton_iff] at hy hy'
    subst hy hy'
    have := hF.2 hB hB' hne
    simp only [Function.onFun, id] at this
    exact Set.disjoint_left.1 this (mem_closedBall_self hr) (mem_closedBall_self hr')
  rcases hsub.eq_empty_or_singleton with h | ⟨B, h⟩
  · subst h; simp
  · subst h
    rw [tsum_singleton B (fun B => Metric.ediam B ^ (0 : ℝ))]
    simp

/-- For `s = 0` a point has packing measure `1`. -/
theorem stullDiamPackingMeasure_singleton_zero (x : X) :
    stullDiamPackingMeasure 0 ({x} : Set X) = 1 := by
  refine le_antisymm ((stullDiamPackingMeasure_le_premeasure 0 _).trans
    ((stullPackingPremeasure_le_content 0 _ one_pos).trans
      (stullPackingContent_singleton_zero_le x 1))) ?_
  unfold stullDiamPackingMeasure
  refine le_iInf₂ fun U hU => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hU (Set.mem_singleton x))
  refine le_trans ?_ (ENNReal.le_tsum n)
  unfold stullPackingPremeasure
  refine le_iInf₂ fun δ hδ => ?_
  have := ediam_singleton_rpow_le_content 0 hn δ
  simpa using this

/-- In a subsingleton space, the packing measure vanishes for `s > 0`. -/
theorem stullDiamPackingMeasure_eq_zero_of_subsingleton [Subsingleton X] {s : ℝ} (hs : 0 < s)
    (E : Set X) : stullDiamPackingMeasure s E = 0 := by
  refine le_antisymm ((stullDiamPackingMeasure_le_premeasure s E).trans
    ((stullPackingPremeasure_le_content s E one_pos).trans ?_)) zero_le
  refine iSup₂_le fun F _ => ?_
  have h0 : ∀ B : Set X, Metric.ediam B ^ s = 0 := fun B => by
    rw [Metric.ediam_subsingleton Set.subsingleton_of_subsingleton, ENNReal.zero_rpow_of_pos hs]
  simp [h0]

end General

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The main case `s > 0` in a nontrivial second countable real normed space. -/
theorem stull_theorem1_part3_pos [Nontrivial V] [SecondCountableTopology V] {s : ℝ}
    (hs : 0 < s) {E : Set V} (hE : IsCompact E) (hpos : 0 < stullDiamPackingMeasure s E) :
    ∃ F ⊆ E, IsCompact F ∧ 0 < stullDiamPackingMeasure s F ∧ stullDiamPackingMeasure s F < ⊤ := by
  by_cases hcase : ∃ x ∈ E, ∃ ε > 0, 0 < stullDiamPackingMeasure s (E ∩ closedBall x ε) ∧
      stullDiamPackingMeasure s (E ∩ closedBall x ε) < ⊤
  · obtain ⟨x, -, ε, -, h1, h2⟩ := hcase
    exact ⟨E ∩ closedBall x ε, inter_subset_left, hE.inter_right isClosed_closedBall, h1, h2⟩
  have hnull : ∀ x ∈ E, ∀ ε > 0, stullDiamPackingMeasure s (E ∩ closedBall x ε) < ⊤ →
      stullDiamPackingMeasure s (E ∩ closedBall x ε) = 0 := fun x hx ε hε hlt => by
    by_contra h0
    exact hcase ⟨x, hx, ε, hε, pos_iff_ne_zero.2 h0, hlt⟩
  set G : Set V := {x | ∃ ρ > 0, stullDiamPackingMeasure s (E ∩ ball x ρ) < ⊤} with hG
  have hGo : IsOpen G := by
    rw [Metric.isOpen_iff]
    rintro x ⟨ρ, hρ, hlt⟩
    refine ⟨ρ / 2, half_pos hρ, fun y hy => ⟨ρ / 2, half_pos hρ, lt_of_le_of_lt
      (stullDiamPackingMeasure_mono s (inter_subset_inter_right _ (ball_subset_ball' ?_))) hlt⟩⟩
    linarith [mem_ball.1 hy]
  have hnullG : stullDiamPackingMeasure s (E ∩ G) = 0 := by
    rw [stullDiamPackingMeasure_eq_ofFunction]
    refine measure_null_of_locally_null (E ∩ G) fun x hx => ?_
    obtain ⟨ρ, hρ, hlt⟩ := hx.2
    have h0 := hnull x hx.1 (ρ / 2) (half_pos hρ) (lt_of_le_of_lt (stullDiamPackingMeasure_mono s
      (inter_subset_inter_right _ (closedBall_subset_ball (half_lt_self hρ)))) hlt)
    refine ⟨E ∩ ball x (ρ / 2), mem_nhdsWithin.2 ⟨ball x (ρ / 2), isOpen_ball,
      mem_ball_self (half_pos hρ), fun y hy => ⟨hy.2.1, hy.1⟩⟩, ?_⟩
    rw [← stullDiamPackingMeasure_eq_ofFunction]
    exact le_antisymm ((stullDiamPackingMeasure_mono s
      (inter_subset_inter_right _ ball_subset_closedBall)).trans h0.le) zero_le
  set E' := E \ G with hE'
  have hE'c : IsCompact E' := hE.diff hGo
  have hsplit : ∀ T : Set V, T ⊆ E → T ⊆ (T ∩ E') ∪ (E ∩ G) := by
    intro T hT y hy
    by_cases hyG : y ∈ G
    · exact Or.inr ⟨hT hy, hyG⟩
    · exact Or.inl ⟨hy, hT hy, hyG⟩
  have hle : ∀ T : Set V, T ⊆ E → stullDiamPackingMeasure s T ≤ stullDiamPackingMeasure s (T ∩ E') := by
    intro T hT
    calc stullDiamPackingMeasure s T ≤ stullDiamPackingMeasure s ((T ∩ E') ∪ (E ∩ G)) :=
          stullDiamPackingMeasure_mono s (hsplit T hT)
      _ ≤ stullDiamPackingMeasure s (T ∩ E') + stullDiamPackingMeasure s (E ∩ G) :=
          stullDiamPackingMeasure_union_le s _ _
      _ = stullDiamPackingMeasure s (T ∩ E') := by rw [hnullG, add_zero]
  have hE'pos : 0 < stullDiamPackingMeasure s E' := by
    have := hle E subset_rfl
    rw [inter_eq_right.2 sdiff_subset] at this
    exact lt_of_lt_of_le hpos this
  have hE'ne : E'.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, stullDiamPackingMeasure_empty] at hE'pos
    exact lt_irrefl _ hE'pos
  have hinf : ∀ x ∈ E', ∀ ρ > 0, ppre s (E' ∩ ball x ρ) = ⊤ := by
    intro x hx ρ hρ
    have htop : stullDiamPackingMeasure s (E ∩ ball x ρ) = ⊤ := by
      by_contra h
      exact hx.2 ⟨ρ, hρ, lt_top_iff_ne_top.2 h⟩
    have h1 := hle (E ∩ ball x ρ) inter_subset_left
    rw [htop] at h1
    have h2 : E ∩ ball x ρ ∩ E' = E' ∩ ball x ρ := by
      ext y
      simp only [mem_inter_iff, hE', Set.mem_sdiff]
      tauto
    rw [h2] at h1
    rw [← stullPackingPremeasure_eq_ppre hs]
    exact top_le_iff.1 (h1.trans (stullDiamPackingMeasure_le_premeasure s _))
  obtain ⟨K, hKE', hKc, hK0, hKt⟩ := exists_compact_ppre_pos_lt_top hs hE'c hE'ne hinf
  have hpre : stullPackingPremeasure s K = ppre s K := stullPackingPremeasure_eq_ppre hs K
  have hmeas := stullDiamPackingMeasure_eq_premeasure_of_isCompact hs hKc
    (by rw [hpre]; exact hKt.ne)
  refine ⟨K, hKE'.trans sdiff_subset, hKc, ?_, ?_⟩
  · rw [hmeas, hpre]; exact hK0
  · rw [hmeas, hpre]; exact hKt

/-- Theorem 1(3) for `0 ≤ s` in any second countable real normed space. -/
theorem stull_theorem1_part3 [SecondCountableTopology V] {s : ℝ} (hs : 0 ≤ s) {E : Set V}
    (hE : IsCompact E) (hpos : 0 < stullDiamPackingMeasure s E) :
    ∃ F ⊆ E, IsCompact F ∧ 0 < stullDiamPackingMeasure s F ∧ stullDiamPackingMeasure s F < ⊤ := by
  rcases hs.lt_or_eq with hs | hs
  · rcases subsingleton_or_nontrivial V with hV | hV
    · rw [stullDiamPackingMeasure_eq_zero_of_subsingleton hs] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact stull_theorem1_part3_pos hs hE hpos
  · subst hs
    have hne : E.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      rw [h, stullDiamPackingMeasure_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨x, hx⟩ := hne
    refine ⟨{x}, singleton_subset_iff.2 hx, isCompact_singleton, ?_, ?_⟩ <;>
      rw [stullDiamPackingMeasure_singleton_zero] <;> simp

end Normed

/-- **Stull, optimal oracles, Theorem 1(3)** (arXiv:2101.11152v2), for `0 ≤ s`: a compact
`E ⊆ ℝⁿ` with `𝓟ˢ(E) > 0` contains a compact `F` with `0 < 𝓟ˢ(F) < ∞`. -/
theorem stull_optimal_theorem1_part3 (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsCompact E)
    (hpos : 0 < stullDiamPackingMeasure s E) :
    ∃ F ⊆ E, IsCompact F ∧ 0 < stullDiamPackingMeasure s F ∧ stullDiamPackingMeasure s F < ⊤ :=
  stull_theorem1_part3 hs hE hpos

/-- Theorem 1(3) as printed places no sign condition on `s`. For `s < 0` it is false:
`𝓟ˢ(S) = ∞` for every nonempty `S`, so no set has finite positive measure, while `{0}` has
positive measure. -/
theorem stull_optimal_theorem1_part3_false_of_neg (n : ℕ) {s : ℝ} (hs : s < 0) :
    ¬ ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsCompact E → 0 < stullDiamPackingMeasure s E →
      ∃ F ⊆ E, IsCompact F ∧ 0 < stullDiamPackingMeasure s F ∧ stullDiamPackingMeasure s F < ⊤ := by
  intro h
  obtain ⟨F, -, -, hF0, hFt⟩ := h {0} isCompact_singleton (by
    rw [stullDiamPackingMeasure_eq_top_of_neg hs (singleton_nonempty 0)]
    exact ENNReal.zero_lt_top)
  have hne : F.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, stullDiamPackingMeasure_empty] at hF0
    exact lt_irrefl _ hF0
  rw [stullDiamPackingMeasure_eq_top_of_neg hs hne] at hFt
  exact lt_irrefl _ hFt

end Kolmogorov.PointToSet
