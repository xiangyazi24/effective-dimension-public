/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-! # Stull's packing measure

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2), §2:
`C(E, δ)` is the set of closed balls of diameter at most `δ` centred in `E`,
`𝓟ˢ_δ(E) = sup Σ diam(Bᵢ)ˢ` over sets of pairwise disjoint balls of `C(E, δ)`,
`𝓟ˢ₀(E) = lim_{δ → 0} 𝓟ˢ_δ(E)` (an infimum by monotonicity) and
`𝓟ˢ(E) = inf {Σ 𝓟ˢ₀(Eᵢ) : E ⊆ ⋃ Eᵢ}`.

This is the printed diameter convention. `stullPackingMeasure` (StullPackingMeasure.lean) is the
specified-radius packing outer measure of the classical point-to-set principle, a different
definition used for Theorem 39.

In a nontrivial real normed space the content equals a finite-family form with
centres and radii (`stullPackingContent_eq_pc`), which the later files use.

-/

set_option linter.unusedSectionVars false

namespace Kolmogorov.PointToSet

open Set Metric MeasureTheory
open scoped ENNReal NNReal

section Defs

variable {X : Type*} [PseudoMetricSpace X]

/-- `C(E, δ)`: closed balls of diameter at most `δ` centred in `E` (Stull §2). -/
def stullBallFamily (E : Set X) (δ : ℝ) : Set (Set X) :=
  {B | ∃ x ∈ E, ∃ r : ℝ, 0 ≤ r ∧ B = closedBall x r ∧ Metric.ediam B ≤ ENNReal.ofReal δ}

/-- A set of pairwise disjoint balls of `C(E, δ)`. -/
def IsStullPacking (E : Set X) (δ : ℝ) (F : Set (Set X)) : Prop :=
  F ⊆ stullBallFamily E δ ∧ F.PairwiseDisjoint id

/-- `𝓟ˢ_δ(E)`. -/
noncomputable def stullPackingContent (s : ℝ) (E : Set X) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (F : Set (Set X)) (_ : IsStullPacking E δ F), ∑' B : F, Metric.ediam (B : Set X) ^ s

/-- `𝓟ˢ₀(E) = lim_{δ → 0} 𝓟ˢ_δ(E)`. -/
noncomputable def stullPackingPremeasure (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), stullPackingContent s E δ

/-- `𝓟ˢ(E)`, the infimum over countable covers. -/
noncomputable def stullDiamPackingMeasure (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n, U n), ∑' n, stullPackingPremeasure s (U n)

theorem stullPackingContent_empty (s δ : ℝ) :
    stullPackingContent s (∅ : Set X) δ = 0 := by
  unfold stullPackingContent
  refine le_antisymm (iSup₂_le fun F hF => ?_) zero_le
  have : F = ∅ := by
    ext B; constructor
    · intro hB
      obtain ⟨x, hx, -⟩ := hF.1 hB
      exact absurd hx (notMem_empty x)
    · intro h; exact absurd h (notMem_empty B)
  subst this
  simp

theorem stullPackingPremeasure_empty (s : ℝ) :
    stullPackingPremeasure s (∅ : Set X) = 0 := by
  unfold stullPackingPremeasure
  refine le_antisymm ?_ zero_le
  exact (iInf₂_le 1 one_pos).trans (stullPackingContent_empty s 1).le

theorem stullDiamPackingMeasure_eq_ofFunction (s : ℝ) (E : Set X) :
    stullDiamPackingMeasure s E =
      OuterMeasure.ofFunction (stullPackingPremeasure s) (stullPackingPremeasure_empty s) E := by
  rw [OuterMeasure.ofFunction_apply]; rfl

theorem stullDiamPackingMeasure_mono (s : ℝ) {E F : Set X} (h : E ⊆ F) :
    stullDiamPackingMeasure s E ≤ stullDiamPackingMeasure s F := by
  simp only [stullDiamPackingMeasure_eq_ofFunction]; exact measure_mono h

theorem stullDiamPackingMeasure_iUnion_le (s : ℝ) (E : ℕ → Set X) :
    stullDiamPackingMeasure s (⋃ n, E n) ≤ ∑' n, stullDiamPackingMeasure s (E n) := by
  simp only [stullDiamPackingMeasure_eq_ofFunction]; exact measure_iUnion_le E

theorem stullDiamPackingMeasure_union_le (s : ℝ) (E F : Set X) :
    stullDiamPackingMeasure s (E ∪ F) ≤ stullDiamPackingMeasure s E + stullDiamPackingMeasure s F := by
  simp only [stullDiamPackingMeasure_eq_ofFunction]; exact measure_union_le E F

theorem stullDiamPackingMeasure_empty (s : ℝ) : stullDiamPackingMeasure s (∅ : Set X) = 0 := by
  simp only [stullDiamPackingMeasure_eq_ofFunction]; exact measure_empty

theorem stullDiamPackingMeasure_le_premeasure (s : ℝ) (E : Set X) :
    stullDiamPackingMeasure s E ≤ stullPackingPremeasure s E := by
  simp only [stullDiamPackingMeasure_eq_ofFunction]; exact OuterMeasure.ofFunction_le E

end Defs

section Work

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finite packings recorded by centres and radii. -/
def PairPack (E : Set V) (δ : ℝ) (F : Finset (V × ℝ)) : Prop :=
  (∀ p ∈ F, p.1 ∈ E ∧ 0 < p.2 ∧ 2 * p.2 ≤ δ) ∧
    (F : Set (V × ℝ)).Pairwise fun p q => Disjoint (closedBall p.1 p.2) (closedBall q.1 q.2)

/-- The weight `(2r)ˢ` of a ball of radius `r`. -/
noncomputable def pw (s : ℝ) (p : V × ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * p.2) ^ s

/-- The finite-family packing content. -/
noncomputable def pc (s : ℝ) (E : Set V) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (F : Finset (V × ℝ)) (_ : PairPack E δ F), ∑ p ∈ F, pw s p

/-- The finite-family packing premeasure. -/
noncomputable def ppre (s : ℝ) (E : Set V) : ℝ≥0∞ := ⨅ (δ : ℝ) (_ : 0 < δ), pc s E δ

theorem ediam_closedBall_eq [Nontrivial V] (x : V) {r : ℝ} (hr : 0 ≤ r) :
    Metric.ediam (closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [← Metric.diam_closedBall_eq x hr, Metric.diam, ENNReal.ofReal_toReal]
  exact (isBounded_closedBall).ediam_ne_top

theorem le_pc {s : ℝ} {E : Set V} {δ : ℝ} {F : Finset (V × ℝ)} (hF : PairPack E δ F) :
    ∑ p ∈ F, pw s p ≤ pc s E δ :=
  le_iSup₂ (f := fun F (_ : PairPack E δ F) => ∑ p ∈ F, pw s p) F hF

theorem PairPack.mono {E E' : Set V} {δ δ' : ℝ} {F : Finset (V × ℝ)} (hF : PairPack E δ F)
    (hE : E ⊆ E') (hδ : δ ≤ δ') : PairPack E' δ' F :=
  ⟨fun p hp => ⟨hE (hF.1 p hp).1, (hF.1 p hp).2.1, (hF.1 p hp).2.2.trans hδ⟩, hF.2⟩

theorem PairPack.subset {E : Set V} {δ : ℝ} {F G : Finset (V × ℝ)} (hF : PairPack E δ F)
    (hG : G ⊆ F) : PairPack E δ G :=
  ⟨fun p hp => hF.1 p (hG hp), hF.2.mono (by exact_mod_cast hG)⟩

theorem pc_mono {s : ℝ} {E E' : Set V} {δ δ' : ℝ} (hE : E ⊆ E') (hδ : δ ≤ δ') :
    pc s E δ ≤ pc s E' δ' :=
  iSup₂_le fun _ hF => le_pc (hF.mono hE hδ)

theorem PairPack.fst_injOn {E : Set V} {δ : ℝ} {F : Finset (V × ℝ)} (hF : PairPack E δ F) :
    Set.InjOn Prod.fst (F : Set (V × ℝ)) := by
  intro p hp q hq hpq
  by_contra hne
  have := hF.2 hp hq hne
  have hp0 := (hF.1 p hp).2.1
  have hq0 := (hF.1 q hq).2.1
  exact Set.disjoint_left.1 this (mem_closedBall_self hp0.le)
    (by rw [hpq]; exact mem_closedBall_self hq0.le)

theorem pc_union_le (s : ℝ) (E E' : Set V) (δ : ℝ) :
    pc s (E ∪ E') δ ≤ pc s E δ + pc s E' δ := by
  classical
  refine iSup₂_le fun F hF => ?_
  rw [← Finset.sum_filter_add_sum_filter_not F (fun p => p.1 ∈ E)]
  refine add_le_add (le_pc ⟨fun p hp => ?_, hF.2.mono (by intro x hx; simp at hx; exact hx.1)⟩)
    (le_pc ⟨fun p hp => ?_, hF.2.mono (by intro x hx; simp at hx; exact hx.1)⟩)
  · rw [Finset.mem_filter] at hp
    exact ⟨hp.2, (hF.1 p hp.1).2⟩
  · rw [Finset.mem_filter] at hp
    exact ⟨((hF.1 p hp.1).1).resolve_left hp.2, (hF.1 p hp.1).2⟩

theorem ppre_le_pc {s : ℝ} {E : Set V} {δ : ℝ} (hδ : 0 < δ) : ppre s E ≤ pc s E δ :=
  iInf₂_le δ hδ

theorem ppre_mono {s : ℝ} {E E' : Set V} (h : E ⊆ E') : ppre s E ≤ ppre s E' :=
  iInf₂_mono fun _ _ => pc_mono h le_rfl

theorem exists_pc_lt {s : ℝ} {E : Set V} {a : ℝ≥0∞} (h : ppre s E < a) :
    ∃ δ > 0, pc s E δ < a := by
  unfold ppre at h
  simp only [iInf_lt_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, h⟩

theorem ppre_union_le (s : ℝ) (E E' : Set V) : ppre s (E ∪ E') ≤ ppre s E + ppre s E' := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have h1 : ppre s E < ppre s E + (ε / 2 : ℝ≥0) := by
    have hlt' : ppre s E < ⊤ := lt_of_le_of_lt le_self_add hlt
    exact ENNReal.lt_add_right hlt'.ne (by simpa using hε.ne')
  have h2 : ppre s E' < ppre s E' + (ε / 2 : ℝ≥0) := by
    have hlt' : ppre s E' < ⊤ := lt_of_le_of_lt le_add_self hlt
    exact ENNReal.lt_add_right hlt'.ne (by simpa using hε.ne')
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_pc_lt h1
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_pc_lt h2
  calc ppre s (E ∪ E') ≤ pc s (E ∪ E') (min δ₁ δ₂) := ppre_le_pc (lt_min hδ₁ hδ₂)
    _ ≤ pc s E (min δ₁ δ₂) + pc s E' (min δ₁ δ₂) := pc_union_le s E E' _
    _ ≤ pc s E δ₁ + pc s E' δ₂ :=
        add_le_add (pc_mono le_rfl (min_le_left _ _)) (pc_mono le_rfl (min_le_right _ _))
    _ ≤ (ppre s E + (ε / 2 : ℝ≥0)) + (ppre s E' + (ε / 2 : ℝ≥0)) := add_le_add h1.le h2.le
    _ = ppre s E + ppre s E' + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

theorem ppre_biUnion_le (s : ℝ) {ι : Type*} (t : Finset ι) (E : ι → Set V) :
    ppre s (⋃ i ∈ t, E i) ≤ ∑ i ∈ t, ppre s (E i) := by
  classical
  have h0 : ppre s (∅ : Set V) = 0 := by
    refine le_antisymm ((ppre_le_pc one_pos).trans (iSup₂_le fun F hF => ?_)) zero_le
    have : F = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => (hF.1 p hp).1
    simp [this]
  induction t using Finset.induction_on with
  | empty => simp [h0]
  | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      exact (ppre_union_le s _ _).trans (add_le_add le_rfl ih)

/-- In a nontrivial real normed space Stull's content equals the finite-family content
(for `s > 0`; balls of radius zero weigh `0ˢ = 0`). -/
theorem stullPackingContent_eq_pc [Nontrivial V] {s : ℝ} (hs : 0 < s) (E : Set V) (δ : ℝ) :
    stullPackingContent s E δ = pc s E δ := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun F hF => ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    have hmem : ∀ B : F, ∃ p : V × ℝ, p.1 ∈ E ∧ 0 ≤ p.2 ∧ (B : Set V) = closedBall p.1 p.2 ∧
        Metric.ediam (B : Set V) ≤ ENNReal.ofReal δ := by
      intro B
      obtain ⟨x, hx, r, hr, hB, hd⟩ := hF.1 B.2
      exact ⟨(x, r), hx, hr, hB, hd⟩
    choose c hcE hc0 hcB hcd using hmem
    set t' := t.filter fun B => 0 < (c B).2 with ht'
    have hsum : ∑ B ∈ t, Metric.ediam (B : Set V) ^ s = ∑ B ∈ t', Metric.ediam (B : Set V) ^ s := by
      rw [ht', Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs with h
      · rfl
      · have h0 : (c B).2 = 0 := le_antisymm (not_lt.1 h) (hc0 B)
        rw [hcB B, h0, closedBall_zero, Metric.ediam_singleton, ENNReal.zero_rpow_of_pos hs]
    rw [hsum]
    have hinj : Set.InjOn c (t' : Set F) := by
      intro B _ B' _ h
      apply Subtype.ext
      rw [hcB B, hcB B', h]
    have himg : ∑ B ∈ t', Metric.ediam (B : Set V) ^ s = ∑ p ∈ t'.image c, pw s p := by
      rw [Finset.sum_image (fun B hB B' hB' h => hinj hB hB' h)]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [pw]; rw [hcB B, ediam_closedBall_eq _ (hc0 B)]
    rw [himg]
    refine le_pc ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hp
      have hpos : 0 < (c B).2 := (Finset.mem_filter.1 hB).2
      refine ⟨hcE B, hpos, ?_⟩
      have := hcd B
      rw [hcB B, ediam_closedBall_eq _ hpos.le] at this
      by_contra hlt
      push Not at hlt
      have hδ : ENNReal.ofReal δ < ENNReal.ofReal (2 * (c B).2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt
      exact absurd this (not_le.2 hδ)
    · intro p hp q hq hne
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨B', -, rfl⟩ := Finset.mem_image.1 hq
      have hBB' : B ≠ B' := fun h => hne (by rw [h])
      have := hF.2 B.2 B'.2 (fun h => hBB' (Subtype.ext h))
      simpa [Function.onFun, hcB B, hcB B'] using this
  · refine iSup₂_le fun F hF => ?_
    set g : V × ℝ → Set V := fun p => closedBall p.1 p.2
    have hginj : Set.InjOn g (F : Set (V × ℝ)) := by
      intro p hp q hq h
      by_contra hne
      have hd := hF.2 hp hq hne
      have hp0 := (hF.1 p hp).2.1
      have hq0 := (hF.1 q hq).2.1
      have h1 : p.1 ∈ g p := mem_closedBall_self hp0.le
      rw [h] at h1
      exact Set.disjoint_left.1 hd (mem_closedBall_self hp0.le) h1
    have hpack : IsStullPacking E δ (↑(F.image g) : Set (Set V)) := by
      refine ⟨fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
        obtain ⟨hpE, hp0, hpδ⟩ := hF.1 p hp
        refine ⟨p.1, hpE, p.2, hp0.le, rfl, ?_⟩
        rw [ediam_closedBall_eq _ hp0.le]
        exact ENNReal.ofReal_le_ofReal hpδ
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB')
        have : p ≠ q := fun h => hne (by rw [h])
        exact hF.2 hp hq this
    refine le_trans ?_ (le_iSup₂ (f := fun F (_ : IsStullPacking E δ F) =>
      ∑' B : F, Metric.ediam (B : Set V) ^ s) _ hpack)
    rw [Finset.tsum_subtype' (F.image g) (fun B => Metric.ediam B ^ s),
      Finset.sum_image (fun p hp q hq h => hginj hp hq h)]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [pw, g]
    rw [ediam_closedBall_eq _ (hF.1 p hp).2.1.le]

theorem stullPackingPremeasure_eq_ppre [Nontrivial V] {s : ℝ} (hs : 0 < s) (E : Set V) :
    stullPackingPremeasure s E = ppre s E := by
  unfold stullPackingPremeasure ppre
  simp only [stullPackingContent_eq_pc hs]

end Work

end Kolmogorov.PointToSet
