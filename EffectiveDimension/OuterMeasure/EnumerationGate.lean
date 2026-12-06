/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.ValidatedStageOuterMeasure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

/-!
# A finite gate for bounded rational programs

The validator uses only bounded simulation; the semantic table is used
only in its proof. A later candidate is admitted after checking all
earlier rows of its finite prefix.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal

variable {Q : Type*} [DecidableEq Q]

/-- A coherent bounded rational evaluator. Longer waits can supply missing
answers but cannot change any answer that was already produced. -/
structure BoundedRationalTable (Q : Type*) where
  /-- Optional semantic output of the corresponding unbounded machine. -/
  output : ℕ → Finset Q → Option ℚ
  /-- Bounded internal evaluation with given time, row and finite input. -/
  eval : ℕ → ℕ → Finset Q → Option ℚ
  /-- Each bounded answer is semantically correct. -/
  sound : ∀ t s A r, eval t s A = some r → output s A = some r
  /-- Bounded answers persist with more time. -/
  persistent : ∀ t t' s A r, t ≤ t' → eval t s A = some r → eval t' s A = some r
  /-- Each actual answer appears at a finite waiting time. -/
  complete : ∀ s A r, output s A = some r → ∃ t, eval t s A = some r

private def reportValue (m : BoundedRationalTable Q) (t s : ℕ) (A : Finset Q) : ℚ :=
  (m.eval t s A).getD 0

private def prefixChecks (window : ℕ → Finset Q) (r : ℕ → Finset Q → ℚ)
    (budget : ℕ) (u : ℕ) : Prop :=
  (∀ s ∈ Finset.range (u + 1), r s ∅ = 0) ∧
  (∀ s ∈ Finset.range (u + 1), ∀ A ∈ (window u).powerset, 0 ≤ r s A ∧ r s A ≤ 1) ∧
  (∀ s ∈ Finset.range (u + 1), ∀ t ∈ Finset.range (u + 1), s ≤ t →
    ∀ A ∈ (window u).powerset, ∀ B ∈ (window u).powerset, A ⊆ B → r s A ≤ r t B) ∧
  (∑ q ∈ window u, r u {q}) ≤ budget

private instance decidePrefixChecks (window : ℕ → Finset Q)
    (r : ℕ → Finset Q → ℚ) (budget u : ℕ) :
    Decidable (prefixChecks window r budget u) := by
  unfold prefixChecks
  infer_instance

private def validAt (window : ℕ → Finset Q) (m : BoundedRationalTable Q)
    (budget wait u : ℕ) : Prop :=
  (∀ s ∈ Finset.range (u + 1), ∀ A ∈ (window u).powerset, (m.eval wait s A).isSome = true) ∧
    prefixChecks window (reportValue m wait) budget u

private instance decideValidAt (window : ℕ → Finset Q)
    (m : BoundedRationalTable Q) (budget wait u : ℕ) :
    Decidable (validAt window m budget wait u) := by
  unfold validAt
  infer_instance

/-- A candidate is retained exactly when it is within the current bounded
range, all required entries have halted, and the finite checks pass. -/
def BoundedRationalTable.accepted (m : BoundedRationalTable Q) (window : ℕ → Finset Q)
    (budget wait : ℕ) : Finset ℕ :=
  (Finset.range (wait + 1)).filter (validAt window m budget wait)

omit [DecidableEq Q] in
private lemma report_agree_of_valid (m : BoundedRationalTable Q) {window : ℕ → Finset Q}
    {budget wait u s : ℕ} {A : Finset Q} (h : validAt window m budget wait u)
    (hs : s ∈ Finset.range (u + 1)) (hA : A ∈ (window u).powerset) :
    reportValue m wait s A = (m.output s A).getD 0 := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h.1 s hs A hA)
  unfold reportValue
  rw [hr, m.sound wait s A r hr]

omit [DecidableEq Q] in
private lemma checks_congr {window : ℕ → Finset Q} {r r' : ℕ → Finset Q → ℚ} {b u : ℕ}
    (he : ∀ s ∈ Finset.range (u + 1), ∀ A ∈ (window u).powerset, r s A = r' s A)
    (h : prefixChecks window r b u) : prefixChecks window r' b u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← he s hs ∅ (Finset.empty_mem_powerset _)]
    exact h.1 s hs
  · intro s hs A hA
    rw [← he s hs A hA]
    exact h.2.1 s hs A hA
  · intro s hs t ht hst A hA B hB hAB
    rw [← he s hs A hA, ← he t ht B hB]
    exact h.2.2.1 s hs t ht hst A hA B hB hAB
  · have he' : (∑ q ∈ window u, r u {q}) = ∑ q ∈ window u, r' u {q} :=
      Finset.sum_congr rfl (fun q hq => he u (Finset.mem_range.2 (by omega)) {q}
        (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hq)))
    exact he' ▸ h.2.2.2

/-- Gates increase with the waiting time; all checks on a completed prefix
retain the same answers. -/
theorem BoundedRationalTable.accepted_mono (m : BoundedRationalTable Q)
    (window : ℕ → Finset Q) (budget : ℕ) : Monotone (m.accepted window budget) := by
  intro t t' htt' u hu
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_filter.1 hu
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 hu₁; omega), ?_⟩
  have hper (s : ℕ) (hs : s ∈ Finset.range (u + 1))
      (A : Finset Q) (hA : A ∈ (window u).powerset) :
      ∃ r, m.eval t s A = some r ∧ m.eval t' s A = some r := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hu₂.1 s hs A hA)
    exact ⟨r, hr, m.persistent t t' s A r htt' hr⟩
  refine ⟨?_, checks_congr ?_ hu₂.2⟩
  · intro s hs A hA
    obtain ⟨r, _, hr'⟩ := hper s hs A hA
    simp [hr']
  · intro s hs A hA
    obtain ⟨r, hr, hr'⟩ := hper s hs A hA
    simp [reportValue, hr, hr']

/-- The updater obtained from a bounded simulator supplies exactly the
soundness fields of a validated report. -/
noncomputable def BoundedRationalTable.validated (m : BoundedRationalTable Q)
    (window : ℕ → Finset Q) (hw : Monotone window) (budget : ℕ) : ValidatedReport Q where
  window := window
  table s A := ENNReal.ofReal ((m.output s A).getD 0 : ℚ)
  gate := m.accepted window budget
  budget := budget
  mono_window := hw
  mono_gate := m.accepted_mono window budget
  consistent := by
    intro wait u hu
    have hv : validAt window m budget wait u := (Finset.mem_filter.1 hu).2
    have hk := checks_congr (fun _ hs _ hA => report_agree_of_valid m hv hs hA) hv.2
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have hz := hk.1 s (Finset.mem_range.2 (by omega))
      simp [hz]
    · intro s hs A hA
      have ht := (hk.2.1 s (Finset.mem_range.2 (by omega)) A (Finset.mem_powerset.2 hA)).2
      simpa using ENNReal.ofReal_le_ofReal (show ((m.output s A).getD 0 : ℝ) ≤ 1 by exact_mod_cast ht)
    · intro s hs t ht hst A hA B hB hAB
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast hk.2.2.1 s (Finset.mem_range.2 (by omega))
        t (Finset.mem_range.2 (by omega)) hst A (Finset.mem_powerset.2 hA)
        B (Finset.mem_powerset.2 hB) hAB
  bounded := by
    intro wait u hu
    have hv : validAt window m budget wait u := (Finset.mem_filter.1 hu).2
    have hk := checks_congr (fun _ hs _ hA => report_agree_of_valid m hv hs hA) hv.2
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · simpa using ENNReal.ofReal_le_ofReal
        (show (∑ q ∈ window u, ((m.output u {q}).getD 0 : ℝ)) ≤ budget by
          have hh := hk.2.2.2
          dsimp only at hh
          rw [← Rat.cast_sum]
          exact_mod_cast hh)
    · intro q hq
      exact_mod_cast (hk.2.1 u (Finset.mem_range.2 (by omega)) {q}
        (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hq))).1


/-- A total coherent report table that satisfies the range, monotonicity and
budget requirements has every internal stage eventually accepted. -/
theorem BoundedRationalTable.accepted_of_total (m : BoundedRationalTable Q)
    (window : ℕ → Finset Q) (budget : ℕ) (r : ℕ → Finset Q → ℚ)
    (htotal : ∀ s A, m.output s A = some (r s A))
    (hempty : ∀ s, r s ∅ = 0)
    (hrange : ∀ s A, 0 ≤ r s A ∧ r s A ≤ 1)
    (hmono : ∀ s t, s ≤ t → ∀ A B, A ⊆ B → r s A ≤ r t B)
    (hbudget : ∀ s, (∑ q ∈ window s, r s {q}) ≤ budget) (u : ℕ) :
    ∃ wait, u ∈ m.accepted window budget wait := by
  classical
  let time (s : ℕ) (A : Finset Q) := (m.complete s A (r s A) (htotal s A)).choose
  let pairs := (Finset.range (u + 1)) ×ˢ (window u).powerset
  let wait := max u (pairs.sup (fun z => time z.1 z.2))
  refine ⟨wait, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by dsimp [wait]; omega), ?_⟩⟩
  have hc (s : ℕ) (hs : s ∈ Finset.range (u + 1)) (A : Finset Q)
      (hA : A ∈ (window u).powerset) : m.eval wait s A = some (r s A) := by
    have hz : (s, A) ∈ pairs := Finset.mem_product.2 ⟨hs, hA⟩
    exact m.persistent _ _ _ _ _
      ((Finset.le_sup (f := fun z => time z.1 z.2) hz).trans (le_max_right _ _))
      (m.complete s A (r s A) (htotal s A)).choose_spec
  refine ⟨?_, checks_congr ?_ ⟨fun s _ => hempty s, fun s _ A _ => hrange s A,
    fun s _ t _ hst A _ B _ hAB => hmono s t hst A B hAB, hbudget u⟩⟩
  · intro s hs A hA
    simp [hc s hs A hA]
  · intro s hs A hA
    simp [reportValue, hc s hs A hA]

end Kolmogorov.PointToSet
