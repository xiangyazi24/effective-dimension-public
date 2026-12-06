/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.Real

/-! # Finite improvement with additive loss of good pairs -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory

/-- Removing a forbidden set costs at most its measure, without rescaling
the ambient finite measure or the good relation. -/
theorem measureReal_diff_ge_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (G E : Set X) :
    μ.real G - μ.real E ≤ μ.real (G \ E) := by
  have hsub : G ⊆ (G \ E) ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inr he
    · exact Or.inl ⟨hx,he⟩
  have h := (measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le (μ:=μ) (G \ E) E)
  linarith

/-- Iterate any measurable relation improvement with an additive loss bound.
The schedule and the allowable loss are chosen once. -/
theorem exists_relation_after_additive_steps {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) (loss : ℝ)
    (Good : ℕ → Set X → Prop) (G : Set X) (hG : MeasurableSet G) (hgood : Good 0 G)
    (hstep : ∀ k < N, ∀ S, MeasurableSet S → Good k S →
      ∃ T ⊆ S, MeasurableSet T ∧ Good (k+1) T ∧ μ.real S - loss ≤ μ.real T) :
    ∃ T ⊆ G, MeasurableSet T ∧ Good N T ∧ μ.real G - (N:ℝ)*loss ≤ μ.real T := by
  have hAt : ∀ k ≤ N, ∃ T ⊆ G, MeasurableSet T ∧ Good k T ∧
      μ.real G - (k:ℝ)*loss ≤ μ.real T := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨G,subset_rfl,hG,hgood,?_⟩
      simp
    | succ k ih =>
      intro hk
      obtain ⟨S,hSG,hmS,hgoodS,hLS⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨T,hTS,hmT,hgoodT,hLT⟩ :=
        hstep k (Nat.lt_of_succ_le hk) S hmS hgoodS
      refine ⟨T,hTS.trans hSG,hmT,hgoodT,?_⟩
      push_cast
      linarith
  exact hAt N le_rfl

/-- Spend a fraction 1/(N+1) of the available mass slack at each step.
This preserves a strictly larger final mass than the requested threshold. -/
theorem exists_relation_after_steps_above {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) (threshold : ℝ)
    (Good : ℕ → Set X → Prop) (G : Set X) (hG : MeasurableSet G) (hgood : Good 0 G)
    (hthreshold : threshold < μ.real G)
    (hstep : ∀ k < N, ∀ S, MeasurableSet S → Good k S → ∀ ε : ℝ, 0 < ε →
      ∃ T ⊆ S, MeasurableSet T ∧ Good (k+1) T ∧ μ.real S - ε ≤ μ.real T) :
    ∃ T ⊆ G, MeasurableSet T ∧ Good N T ∧ threshold < μ.real T := by
  let loss := (μ.real G-threshold)/((N:ℝ)+1)
  have hden : 0 < (N:ℝ)+1 := by positivity
  have hloss : 0 < loss := div_pos (sub_pos.mpr hthreshold) hden
  have heq : loss*((N:ℝ)+1) = μ.real G-threshold :=
    (div_mul_cancel₀ _ hden.ne')
  obtain ⟨T,hT,hmT,hgoodT,hLT⟩ :=
    exists_relation_after_additive_steps μ N loss Good G hG hgood
      (fun k hk S hS hGS => hstep k hk S hS hGS loss hloss)
  refine ⟨T,hT,hmT,hgoodT,?_⟩
  linarith only [hloss,heq,hLT]

end Kolmogorov.PointToSet
