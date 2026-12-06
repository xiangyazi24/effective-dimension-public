/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanPositive
import EffectiveDimension.Distance.PinnedFrostmanWitness
import EffectiveDimension.Projections.UniformProjectionIntegerDichotomy

/-!
# Pinned witnesses from a fixed measure oracle

Stull, arXiv:2207.12501v2, Lemmas 30 and 33. An endpoint Frostman
measure transfers the fixed-oracle retention estimate from the restricted
Hausdorff measure and preserves the exponent in the target complexity bound.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

/-- An endpoint Frostman measure supported on a closed set is absolutely continuous
with respect to the corresponding restricted Hausdorff measure. -/
theorem FrostmanMeasureWitness.absolutelyContinuous_restrict_hausdorff
    {E : Set PlanePoint} {s : ℝ≥0} (m : FrostmanMeasureWitness E s)
    (hE : IsClosed E) :
    m.measure ≪ (Measure.hausdorffMeasure (s : ℝ)).restrict E := by
  intro U hU
  rw [Measure.restrict_apply' hE.measurableSet] at hU
  have hUE : m.measure (U ∩ E) = 0 :=
    m.growth.absolutelyContinuous_hausdorff hU
  have hUEc : m.measure (U ∩ Eᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right m.supported
  have hdecomp : (U ∩ E) ∪ (U ∩ Eᶜ) = U := by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  exact le_antisymm (calc
    m.measure U = m.measure ((U ∩ E) ∪ (U ∩ Eᶜ)) := by rw [hdecomp]
    _ ≤ m.measure (U ∩ E) + m.measure (U ∩ Eᶜ) := measure_union_le _ _
    _ = 0 := by rw [hUE, hUEc, add_zero]) bot_le

private theorem stullPins_exponent_le_two {E : Set PlanePoint} {s : ℝ≥0}
    (hpos : 0 < Measure.hausdorffMeasure (s : ℝ) E) : (s : ℝ) ≤ 2 := by
  have hdim : (s : ℝ≥0∞) ≤ dimH E :=
    le_dimH_of_hausdorffMeasure_ne_zero hpos.ne'
  have hplane : dimH E ≤ (2 : ℝ≥0∞) := by
    calc
      _ ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ E)
      _ = _ := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  exact_mod_cast hdim.trans hplane

private theorem stullPins_oneMeasure
    {E : Set PlanePoint} {s : ℝ≥0}
    (hE : IsClosed E) (m : FrostmanMeasureWitness E s) {A : Set ℕ}
    {x : PlanePoint} (hx : x ∉ m.measure.support) (hC1 : PinnedConditionC1 A x)
    (hproj : radialPushforward m.measure x ≪ planarArcLength)
    (hret : ∀ᵐ y ∂((Measure.hausdorffMeasure (s : ℝ)).restrict E),
      PinnedConditionC4 A x y) :
    ∃ y ∈ E, PinnedConditions (s : ℝ) A x y := by
  have hret' : ∀ᵐ y ∂m.measure, PinnedConditionC4 A x y := by
    rw [ae_iff] at hret ⊢
    exact m.absolutelyContinuous_restrict_hausdorff hE hret
  obtain ⟨y, hy, hconditions⟩ :=
    pinnedCompactWitness_oneMeasure m (ENNReal.ofReal_coe_nnreal (p := s)).le
      pinnedArcDirectionConull x hx hC1 hproj hret'
  exact ⟨y, hy, pinned28Lemma31_of_projection hconditions (stullProjectionUniform_allPoints A x)⟩

/-- For a given oracle with almost-everywhere retention on the restricted
Hausdorff measure, the witnesses of Lemma 33 use that same oracle and
reach the full Hausdorff exponent. -/
theorem stullPinned_lemma33_of_retention
    {E : Set PlanePoint} {s : ℝ≥0} (hE : IsCompact E) (hs : 1 < (s : ℝ))
    (hpos : 0 < Measure.hausdorffMeasure (s : ℝ) E) (A : Set ℕ)
    (hret : ∀ x : PlanePoint, ∀ᵐ y ∂((Measure.hausdorffMeasure (s : ℝ)).restrict E),
      PinnedConditionC4 A x y) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B ∪ ((Measure.hausdorffMeasure (s : ℝ)).restrict E).support →
        ∃ y ∈ E, PinnedConditions (s : ℝ) A x y := by
  have hspos : 0 < s := by exact_mod_cast (show (0 : ℝ) < s by linarith)
  obtain ⟨m⟩ := frostmanMeasureExists_of_hausdorffMeasure_pos hE hspos hpos
  let _ : IsFiniteMeasure m.measure := m.finite
  have hsE : m.measure.support ⊆ E :=
    Measure.support_subset_of_isClosed hE.isClosed (mem_ae_iff.mpr m.supported)
  have hcompact : IsCompact m.measure.support := hE.of_isClosed_subset Measure.isClosed_support hsE
  obtain ⟨B, _, hB, hrad⟩ := orponen_radial_exceptional_frostman m.measure hcompact
    m.growth hs (stullPins_exponent_le_two hpos)
  let Bad := {x : PlanePoint | ¬ PinnedConditionC1 A x}
  have hbound : ENNReal.ofReal (2 - (s : ℝ)) ≤ (1 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal (show 2 - (s : ℝ) ≤ (1 : ℝ) by linarith)
  refine ⟨B ∪ Bad, ?_, ?_⟩
  · rw [dimH_union]
    exact max_le (hB.trans hbound) (pinnedBadPin_dimH_le_one A)
  · intro x hx
    have hxB : x ∉ B := fun h => hx (Or.inl (Or.inl h))
    have hxC1 : PinnedConditionC1 A x := Classical.not_not.mp fun h => hx (Or.inl (Or.inr h))
    have hxs : x ∉ m.measure.support := by
      intro hxm
      apply hx
      right
      rw [Measure.mem_support_iff_forall] at hxm ⊢
      intro U hU
      apply pos_iff_ne_zero.mpr
      intro hz
      exact (ne_of_gt (hxm U hU)) (m.absolutelyContinuous_restrict_hausdorff hE.isClosed hz)
    exact stullPins_oneMeasure hE.isClosed m hxs hxC1
      (hrad x (fun h => h.elim hxB hxs)) (hret x)

/-- The separated Frostman supports yield the all-pins conclusion of Lemma 30
under almost-everywhere retention for the specified measure and oracle. -/
theorem stullPinned_lemma30_of_retention
    {E : Set PlanePoint} {s : ℝ≥0} (hE : IsCompact E) (hs : 1 < (s : ℝ))
    (hpos : 0 < Measure.hausdorffMeasure (s : ℝ) E) (A : Set ℕ)
    (hret : ∀ x : PlanePoint, ∀ᵐ y ∂((Measure.hausdorffMeasure (s : ℝ)).restrict E),
      PinnedConditionC4 A x y) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B → ∃ y ∈ E, PinnedConditions (s : ℝ) A x y := by
  have hspos : 0 < s := by exact_mod_cast (show (0 : ℝ) < s by linarith)
  have hs₂ := stullPins_exponent_le_two hpos
  obtain ⟨m₀, m₁, h₀, h₁, hdis⟩ := pinnedFrostman_disjoint_supports hE
    (frostmanMeasureExists_of_hausdorffMeasure_pos hE hspos hpos)
  let _ : IsFiniteMeasure m₀.measure := m₀.finite
  let _ : IsFiniteMeasure m₁.measure := m₁.finite
  obtain ⟨B₀, _, hB₀, hp₀⟩ := orponen_radial_exceptional_frostman m₀.measure h₀
    m₀.growth hs hs₂
  obtain ⟨B₁, _, hB₁, hp₁⟩ := orponen_radial_exceptional_frostman m₁.measure h₁
    m₁.growth hs hs₂
  let Bad := {x : PlanePoint | ¬ PinnedConditionC1 A x}
  have hbound : ENNReal.ofReal (2 - (s : ℝ)) ≤ (1 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal (show 2 - (s : ℝ) ≤ (1 : ℝ) by linarith)
  refine ⟨(B₀ ∪ B₁) ∪ Bad, ?_, ?_⟩
  · rw [dimH_union, dimH_union]
    exact max_le (max_le (hB₀.trans hbound) (hB₁.trans hbound)) (pinnedBadPin_dimH_le_one A)
  · intro x hx
    have hxb₀ : x ∉ B₀ := fun h => hx (Or.inl (Or.inl h))
    have hxb₁ : x ∉ B₁ := fun h => hx (Or.inl (Or.inr h))
    have hC1 : PinnedConditionC1 A x := Classical.not_not.mp fun h => hx (Or.inr h)
    by_cases hxs : x ∈ m₀.measure.support
    · have hns : x ∉ m₁.measure.support := fun h => Set.disjoint_left.mp hdis hxs h
      exact stullPins_oneMeasure hE.isClosed m₁ hns hC1
        (hp₁ x (fun h => h.elim hxb₁ hns)) (hret x)
    · exact stullPins_oneMeasure hE.isClosed m₀ hxs hC1
        (hp₀ x (fun h => h.elim hxb₀ hxs)) (hret x)

end

end Kolmogorov.PointToSet
