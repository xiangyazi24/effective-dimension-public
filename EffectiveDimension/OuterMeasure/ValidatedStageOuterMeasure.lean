/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.EnumerationStageBudget
import EffectiveDimension.OuterMeasure.FiniteContentExtension
import EffectiveDimension.OuterMeasure.FiniteCoverEnvelope
/-!
# Outer measures from validated stages

A monotone finite gate of consistent, budgeted reports defines a normalized
outer measure supported by the point presentation. The construction preserves
the singleton budget. A gate that eventually admits each stage of a complete
witness recovers its outer measure on finite input sets.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal
open MeasureTheory Filter
open scoped Topology

variable {Q X : Type*} [DecidableEq Q]

/-- A sequence of finite gates, each containing only consistent reports whose
finite singleton mass is within a fixed budget. -/
structure ValidatedReport (Q : Type*) [DecidableEq Q] where
  /-- Finite rational-point windows (abstractly, finite sets of names). -/
  window : ℕ → Finset Q
  /-- Internal candidate table. Only entries in completed prefixes matter. -/
  table : ℕ → Finset Q → ℝ≥0∞
  /-- The finite set of accepted internal stages at each external stage. -/
  gate : ℕ → Finset ℕ
  /-- Uniform singleton bound. -/
  budget : ℝ≥0∞
  /-- The finite windows increase. -/
  mono_window : Monotone window
  /-- Accepting a report is permanent. -/
  mono_gate : Monotone gate
  /-- Every accepted stage has a consistent completed prefix. -/
  consistent : ∀ t s, s ∈ gate t → ConsistentStagePrefix window table s
  /-- Every accepted stage respects the budget on its entire window. -/
  bounded : ∀ t s, s ∈ gate t → ∑ q ∈ window s, table s {q} ≤ budget

/-- Raw stage cost before optimization over finite covers. -/
noncomputable def ValidatedReport.envelope (m : ValidatedReport Q) (t : ℕ)
    (A : Finset Q) : ℝ≥0∞ :=
  acceptedStageEnvelope m.window m.table (m.gate t) A

/-- The raw cost is monotone in the finite input. -/
theorem ValidatedReport.envelope_mono_set (m : ValidatedReport Q) (t : ℕ) :
    Monotone (m.envelope t) := by
  intro A B hAB
  apply iSup_le
  intro s
  have h := (m.consistent t s.1 s.2).2.2 s.1 le_rfl s.1 le_rfl le_rfl
    (A ∩ m.window s.1) Finset.inter_subset_right
    (B ∩ m.window s.1) Finset.inter_subset_right
    (Finset.inter_subset_inter hAB (by rfl))
  exact h.trans (le_iSup
    (fun z : {z // z ∈ m.gate t} => m.table z.1 (B ∩ m.window z.1)) s)

/-- The raw cost is monotone in the external stage. -/
theorem ValidatedReport.envelope_mono_stage (m : ValidatedReport Q) (A : Finset Q) :
    Monotone (fun t => m.envelope t A) :=
  (acceptedStageEnvelope_mono_gate A).comp m.mono_gate

/-- Staged finite-cover contents of the validated reports. -/
noncomputable def ValidatedReport.content (m : ValidatedReport Q) : FiniteStageContent Q where
  value t := finiteCoverEnvelope (m.envelope t)
  empty t := finiteCoverEnvelope_empty (m.envelope t)
  mono_set t := finiteCoverEnvelope_mono_set (m.envelope_mono_set t)
  mono_stage A := fun _ _ h =>
    finiteCoverEnvelope_mono_report (fun B => m.envelope_mono_stage B h) A
  union_le t := finiteCoverEnvelope_union_le (m.envelope t)
  le_one t A := (finiteCoverEnvelope_le_report _ _).trans
    (acceptedStageEnvelope_le_one _ (m.consistent t) A)

/-- An accepted report family defines a normalized ambient outer measure. -/
noncomputable def ValidatedReport.toOuterMeasure (m : ValidatedReport Q)
    (point : Q → X) : OuterMeasure X :=
  m.content.toOuterMeasure point

/-- The total singleton mass of the validated construction is bounded by the
candidate budget. This theorem does not assume completeness of the gates. -/
theorem ValidatedReport.toOuterMeasure_singleton_budget (m : ValidatedReport Q)
    (point : Q → X) (hp : Function.Injective point) :
    (∑' q, m.toOuterMeasure point {point q}) ≤ m.budget := by
  have he (q : Q) : m.toOuterMeasure point {point q} = ⨆ t, m.content.value t {q} := by
    simpa [ValidatedReport.toOuterMeasure] using m.content.toOuterMeasure_image point hp {q}
  simp_rw [he]
  exact tsum_iSup_le_of_acceptedStageEnvelope m.gate m.budget m.mono_window
    m.consistent m.bounded (fun q t => m.content.value t {q})
    (fun q => m.content.mono_stage {q}) (fun q t => finiteCoverEnvelope_le_report _ {q})

private theorem finiteCoverEnvelope_uSup (cost : ℕ → Finset Q → ℝ≥0∞)
    (hm : ∀ B, Monotone (fun t => cost t B)) (A : Finset Q) :
    (⨆ t, finiteCoverEnvelope (cost t) A) =
      finiteCoverEnvelope (fun B => ⨆ t, cost t B) A := by
  classical
  apply le_antisymm
  · exact iSup_le fun t => finiteCoverEnvelope_mono_report (fun B => le_iSup (cost · B) t) A
  · apply le_of_forall_lt
    intro b hb
    have hx (S : Finset (Finset Q)) (hS : S ∈ finiteCovers A) :
        ∃ t, b < ∑ B ∈ S, cost t B := by
      have h₁ := lt_of_lt_of_le hb (finiteCoverEnvelope_le_cost (fun B => ⨆ t, cost t B) hS)
      rw [ENNReal.finsetSum_iSup_of_monotone hm] at h₁
      exact lt_iSup_iff.1 h₁
    let time (S : Finset (Finset Q)) := if h : S ∈ finiteCovers A then (hx S h).choose else 0
    let t := (finiteCovers A).sup time
    obtain ⟨S, hS, he⟩ := finiteCoverEnvelope_attained (cost t) A
    have hs : time S ≤ t := Finset.le_sup hS
    have ht : b < ∑ B ∈ S, cost (time S) B := by
      simpa only [time, dite_eq_left hS] using (hx S hS).choose_spec
    have ht' : b < finiteCoverEnvelope (cost t) A := by
      rw [he]
      exact ht.trans_le (Finset.sum_le_sum fun B _ => hm B hs)
    exact ht'.trans_le (le_iSup (fun t => finiteCoverEnvelope (cost t) A) t)

private theorem outerMeasure_image_biUnion_le (μ : OuterMeasure X) (point : Q → X)
    (S : Finset (Finset Q)) :
    μ (point '' ((S.biUnion id : Finset Q) : Set Q)) ≤
      ∑ B ∈ S, μ (point '' (B : Set Q)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert B S hB ih =>
    rw [Finset.biUnion_insert, Finset.coe_union, Set.image_union, Finset.sum_insert hB]
    exact (measure_union_le _ _).trans (add_le_add_right ih _)

private theorem finiteCoverEnvelope_outerMeasure (μ : OuterMeasure X) (point : Q → X)
    (A : Finset Q) :
    finiteCoverEnvelope (fun B => μ (point '' (B : Set Q))) A = μ (point '' (A : Set Q)) := by
  apply le_antisymm (finiteCoverEnvelope_le_report _ _)
  obtain ⟨S, hS, he⟩ := finiteCoverEnvelope_attained (fun B => μ (point '' (B : Set Q))) A
  rw [he]
  exact (measure_mono (Set.image_mono (mem_finiteCovers.1 hS).2)).trans
    (outerMeasure_image_biUnion_le μ point S)

/-- Complete accepted reports recover the original outer measure on every
finite set of names. The premises distinguish boundedness of all reports from
the lower approximation supplied by the eventually accepted reports. -/
theorem ValidatedReport.toOuterMeasure_eq_on_finite (m : ValidatedReport Q)
    (point : Q → X) (hp : Function.Injective point) (μ : OuterMeasure X)
    (hfull : ∀ B, (⨆ t, m.envelope t B) = μ (point '' (B : Set Q)))
    (A : Finset Q) :
    m.toOuterMeasure point (point '' (A : Set Q)) = μ (point '' (A : Set Q)) := by
  rw [ValidatedReport.toOuterMeasure, m.content.toOuterMeasure_image point hp A]
  change (⨆ t, finiteCoverEnvelope (m.envelope t) A) = _
  rw [finiteCoverEnvelope_uSup m.envelope m.envelope_mono_stage]
  simp_rw [hfull]
  exact finiteCoverEnvelope_outerMeasure μ point A


/-- An outer measure supported by a countable point presentation, with finite
total singleton mass, is determined from below by finite presented subsets.
No additivity or measurability of the target set is required. -/
theorem outerMeasure_eq_iSup_finiteImages [Countable Q] (μ : OuterMeasure X)
    (point : Q → X) (hsupport : μ (Set.range point)ᶜ = 0)
    (hfinite : (∑' q : Q, μ {point q}) ≠ ∞) (E : Set X) :
    μ E = ⨆ A : {A : Finset Q // ∀ q ∈ A, point q ∈ E},
      μ (point '' (A.1 : Set Q)) := by
  classical
  apply le_antisymm
  · let L := ⨆ A : {A : Finset Q // ∀ q ∈ A, point q ∈ E},
      μ (point '' (A.1 : Set Q))
    change μ E ≤ L
    let tail (J : Finset Q) := ∑' q : {q : Q // q ∉ J}, μ {point q.1}
    have hlim : Tendsto (fun J => L + tail J) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds.add (ENNReal.tendsto_tsum_compl_atTop_zero hfinite) :
        Tendsto (fun J : Finset Q => L + tail J) atTop (𝓝 (L + 0)))
    apply ge_of_tendsto' hlim
    intro J
    let A := J.filter (fun q => point q ∈ E)
    let R := ⋃ q : {q : Q // q ∉ J}, ({point q.1} : Set X)
    have hcover : E ⊆ (point '' (A : Set Q) ∪ R) ∪ (Set.range point)ᶜ := by
      intro x hx
      by_cases hr : x ∈ Set.range point
      · obtain ⟨q, rfl⟩ := hr
        apply Set.mem_union_left
        by_cases hq : q ∈ J
        · exact Set.mem_union_left _ ⟨q, Finset.mem_filter.2 ⟨hq, hx⟩, rfl⟩
        · exact Set.mem_union_right _ (Set.mem_iUnion.2 ⟨⟨q, hq⟩, rfl⟩)
      · exact Set.mem_union_right _ hr
    have hA : μ (point '' (A : Set Q)) ≤ L := le_iSup
      (fun B : {B : Finset Q // ∀ q ∈ B, point q ∈ E} => μ (point '' (B.1 : Set Q)))
      ⟨A, fun q hq => (Finset.mem_filter.1 hq).2⟩
    have hR : μ R ≤ tail J := measure_iUnion_le (fun q : {q : Q // q ∉ J} => {point q.1})
    calc
      _ ≤ μ ((point '' (A : Set Q) ∪ R) ∪ (Set.range point)ᶜ) := measure_mono hcover
      _ ≤ μ (point '' (A : Set Q) ∪ R) + μ (Set.range point)ᶜ := measure_union_le _ _
      _ ≤ L + tail J := by
        rw [hsupport, add_zero]
        exact (measure_union_le _ _).trans (add_le_add hA hR)
  · apply iSup_le
    intro A
    apply measure_mono
    rintro _ ⟨q, hq, rfl⟩
    exact A.2 q hq

/-- A complete validated witness recovers every set of a strongly finite
outer measure supported by the presentation, not merely its finite sets. -/
theorem ValidatedReport.toOuterMeasure_eq_of_complete [Countable Q]
    (m : ValidatedReport Q) (point : Q → X) (hp : Function.Injective point) (μ : OuterMeasure X)
    (hsupport : μ (Set.range point)ᶜ = 0) (hfinite : (∑' q : Q, μ {point q}) ≠ ∞)
    (hfull : ∀ B, (⨆ t, m.envelope t B) = μ (point '' (B : Set Q))) :
    m.toOuterMeasure point = μ := by
  ext E
  rw [outerMeasure_eq_iSup_finiteImages μ point hsupport hfinite E]
  apply le_antisymm
  · rw [ValidatedReport.toOuterMeasure, m.content.toOuterMeasure_apply]
    refine iSup_le fun t => iSup_le fun A => ?_
    calc
      _ ≤ ⨆ s, m.content.value s A.1 := le_iSup (fun s => m.content.value s A.1) t
      _ = μ (point '' (A.1 : Set Q)) := by
        rw [← m.content.toOuterMeasure_image point hp,
          ← ValidatedReport.toOuterMeasure, m.toOuterMeasure_eq_on_finite point hp μ hfull]
      _ ≤ _ := le_iSup (fun A : {A : Finset Q // ∀ q ∈ A, point q ∈ E} =>
        μ (point '' (A.1 : Set Q))) A
  · refine iSup_le fun A => ?_
    rw [← m.toOuterMeasure_eq_on_finite point hp μ hfull]
    exact measure_mono (by rintro _ ⟨q, hq, rfl⟩; exact A.2 q hq)

end Kolmogorov.PointToSet
