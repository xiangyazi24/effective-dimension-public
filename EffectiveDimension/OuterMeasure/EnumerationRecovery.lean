/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.EnumerationGate
import Mathlib.Computability.PartrecCode

/-!
# Universal simulation and recovery of complete tables

The bounded evaluation of a partial-recursive index supplies a coherent
rational table. Valid complete reports are recovered on their entire ambient
space, provided their finite windows exhaust every finite input.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal
open MeasureTheory

variable {Q X : Type*} [DecidableEq Q]

/-- Decode the eventual rational output of a partial-recursive index. This
partial semantics is used only for the specification, not for bounded runs. -/
def rationalCodeOutput (code : Nat.Partrec.Code) (input : ℕ) : Part ℚ :=
  (code.eval input).bind (fun n => Part.ofOption (Encodable.decode n))

/-- Execute the bounded evaluator and decode any returned rational. -/
def rationalCodeEval (code : Nat.Partrec.Code) (wait input : ℕ) : Option ℚ :=
  (code.evaln wait input).bind Encodable.decode

/-- A bounded run returns an output only if it is an actual semantic output. -/
theorem rationalCodeEval_sound (code : Nat.Partrec.Code) (wait input : ℕ) (r : ℚ)
    (h : rationalCodeEval code wait input = some r) : r ∈ rationalCodeOutput code input := by
  obtain ⟨n, hn, hr⟩ := Option.bind_eq_some_iff.1 h
  exact Part.mem_bind_iff.2 ⟨n, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hn), Part.mem_ofOption.2 hr⟩

/-- A successful bounded run keeps giving the same result at longer waits. -/
theorem rationalCodeEval_persistent (code : Nat.Partrec.Code) {wait wait' input : ℕ} {r : ℚ}
    (hw : wait ≤ wait') (h : rationalCodeEval code wait input = some r) :
    rationalCodeEval code wait' input = some r := by
  obtain ⟨n, hn, hr⟩ := Option.bind_eq_some_iff.1 h
  apply Option.bind_eq_some_iff.2
  exact ⟨n, Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hw (Option.mem_def.mpr hn)), hr⟩

/-- Every eventual rational output is returned at some bounded wait. -/
theorem rationalCodeEval_complete (code : Nat.Partrec.Code) {input : ℕ} {r : ℚ}
    (h : r ∈ rationalCodeOutput code input) : ∃ wait, rationalCodeEval code wait input = some r := by
  obtain ⟨n, hn, hr⟩ := Part.mem_bind_iff.1 h
  obtain ⟨wait, hw⟩ := Nat.Partrec.Code.evaln_complete.1 hn
  exact ⟨wait, Option.bind_eq_some_iff.2 ⟨n, Option.mem_def.mp hw, Part.mem_ofOption.1 hr⟩⟩

/-- The rational evaluation of one indexed code on canonically encoded inputs
is a coherent bounded table. The encoding is shared by bounded and
unbounded semantics. -/
noncomputable def boundedRationalTableOfCode (code : Nat.Partrec.Code)
    (input : ℕ → Finset Q → ℕ) : BoundedRationalTable Q := by
  classical
  exact {
    output := fun s A => (rationalCodeOutput code (input s A)).toOption
    eval := fun wait s A => rationalCodeEval code wait (input s A)
    sound := fun wait s A r h => Part.toOption_eq_some_iff.2
      (rationalCodeEval_sound code wait (input s A) r h)
    persistent := fun _ _ _ _ _ hw h => rationalCodeEval_persistent code hw h
    complete := fun _ _ _ h => rationalCodeEval_complete code (Part.toOption_eq_some_iff.1 h) }

private theorem validatedEnvelope_eq_iSup (m : BoundedRationalTable Q)
    (window : ℕ → Finset Q) (hw : Monotone window)
    (hexhaust : ∀ A : Finset Q, ∃ u, A ⊆ window u) (b : ℕ)
    (r : ℕ → Finset Q → ℚ)
    (htotal : ∀ s A, m.output s A = some (r s A))
    (hempty : ∀ s, r s ∅ = 0)
    (hrange : ∀ s A, 0 ≤ r s A ∧ r s A ≤ 1)
    (hmono : ∀ s t, s ≤ t → ∀ A B, A ⊆ B → r s A ≤ r t B)
    (hbudget : ∀ s, (∑ q ∈ window s, r s {q}) ≤ b) (A : Finset Q) :
    (⨆ t, (m.validated window hw b).envelope t A) = ⨆ s, ENNReal.ofReal (r s A : ℝ) := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun z => ?_
    change ENNReal.ofReal ((m.output z.1 (A ∩ window z.1)).getD 0 : ℚ) ≤ _
    rw [htotal]
    exact (ENNReal.ofReal_le_ofReal (by
      exact_mod_cast hmono z.1 z.1 le_rfl _ _ (Finset.inter_subset_left))).trans
        (le_iSup (fun s => ENNReal.ofReal (r s A : ℝ)) z.1)
  · refine iSup_le fun s => ?_
    obtain ⟨u₀, hu₀⟩ := hexhaust A
    let u := max u₀ s
    have hu : A ⊆ window u := hu₀.trans (hw (le_max_left _ _))
    obtain ⟨t, ht⟩ := m.accepted_of_total window b r htotal hempty hrange hmono hbudget u
    have heq : A ∩ window u = A := Finset.inter_eq_left.2 hu
    let C (z : {z // z ∈ m.accepted window b t}) :=
      ENNReal.ofReal ((m.output z.1 (A ∩ window z.1)).getD 0 : ℚ)
    have hc : ENNReal.ofReal (r u A : ℝ) = C ⟨u, ht⟩ := by simp [C, heq, htotal]
    calc
      _ ≤ ENNReal.ofReal (r u A : ℝ) := ENNReal.ofReal_le_ofReal
        (by exact_mod_cast hmono s u (le_max_right _ _) A A (by rfl))
      _ = C ⟨u, ht⟩ := hc
      _ ≤ (m.validated window hw b).envelope t A := le_iSup C ⟨u, ht⟩
      _ ≤ _ := le_iSup (fun t => (m.validated window hw b).envelope t A) t

/-- Any total, bounded, consistent rational witness with exhaustive windows
recovers its strongly finite supported outer measure on all sets. -/
theorem BoundedRationalTable.toOuterMeasure_eq_of_total [Countable Q]
    (m : BoundedRationalTable Q) (window : ℕ → Finset Q) (hw : Monotone window)
    (hexhaust : ∀ A : Finset Q, ∃ u, A ⊆ window u)
    (b : ℕ) (r : ℕ → Finset Q → ℚ) (point : Q → X) (hp : Function.Injective point)
    (μ : OuterMeasure X) (hsupport : μ (Set.range point)ᶜ = 0)
    (hfinite : (∑' q, μ {point q}) ≠ ∞)
    (htotal : ∀ s A, m.output s A = some (r s A))
    (hempty : ∀ s, r s ∅ = 0)
    (hrange : ∀ s A, 0 ≤ r s A ∧ r s A ≤ 1)
    (hmono : ∀ s t, s ≤ t → ∀ A B, A ⊆ B → r s A ≤ r t B)
    (hbudget : ∀ s, (∑ q ∈ window s, r s {q}) ≤ b)
    (hfull : ∀ A : Finset Q, (⨆ s, ENNReal.ofReal (r s A : ℝ)) = μ (point '' (A : Set Q))) :
    (m.validated window hw b).toOuterMeasure point = μ := by
  apply (m.validated window hw b).toOuterMeasure_eq_of_complete point hp μ hsupport hfinite
  intro A
  rw [validatedEnvelope_eq_iSup m window hw hexhaust b r htotal hempty hrange hmono hbudget, hfull]

end Kolmogorov.PointToSet
