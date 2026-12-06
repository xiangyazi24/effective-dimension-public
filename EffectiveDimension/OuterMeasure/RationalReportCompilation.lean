/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.EnumerationRecovery
import Mathlib.Data.Rat.Denumerable

/-!
# Compiling computable rational reports

Typed total rational reports embed in the same universal evaluator used by
the finite validator. Bounded evaluation is primitive recursive uniformly in
the encoded program, the input and the waiting bound.
-/

namespace Kolmogorov.PointToSet

open Encodable

private def primRatDecode (n : ℕ) : Option ℚ :=
  @Encodable.decode ℚ (@Primcodable.toEncodable ℚ _) n

/-- Bounded code evaluation with the rational encoding used by
Mathlib's computability predicate. -/
def primRationalCodeEval (code : Nat.Partrec.Code) (wait input : ℕ) : Option ℚ :=
  (code.evaln wait input).bind primRatDecode

/-- Partial code semantics with the same rational encoding as the bounded
evaluator and Mathlib's computability predicate. -/
def primRationalCodeOutput (code : Nat.Partrec.Code) (input : ℕ) : Part ℚ :=
  (code.eval input).bind (fun n => Part.ofOption (primRatDecode n))

/-- Bounded rational evaluation is primitive recursive, uniformly in the
partial-recursive program index, waiting budget and encoded input. -/
theorem primrec_rationalCodeEval :
    Primrec (fun a : (ℕ × Nat.Partrec.Code) × ℕ => primRationalCodeEval a.1.2 a.1.1 a.2) := by
  have hd : Primrec primRatDecode := Primrec.decode
  exact Primrec.option_bind Nat.Partrec.Code.primrec_evaln
    ((hd.comp Primrec.snd).to₂)

/-- The bounded evaluator on the computability coding supplies a verified
rational table for any typed input encoder. -/
noncomputable def boundedPrimRationalTableOfCode {Q : Type*} (code : Nat.Partrec.Code)
    (input : ℕ → Finset Q → ℕ) : BoundedRationalTable Q := by
  classical
  exact {
    output := fun s A => (primRationalCodeOutput code (input s A)).toOption
    eval := fun wait s A => primRationalCodeEval code wait (input s A)
    sound := by
      intro wait s A r h
      apply Part.toOption_eq_some_iff.2
      obtain ⟨n, hn, hr⟩ := Option.bind_eq_some_iff.1 h
      exact Part.mem_bind_iff.2 ⟨n, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hn),
        Part.mem_ofOption.2 hr⟩
    persistent := by
      intro wait wait' s A r hw h
      obtain ⟨n, hn, hr⟩ := Option.bind_eq_some_iff.1 h
      apply Option.bind_eq_some_iff.2
      exact ⟨n, Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hw (Option.mem_def.mpr hn)), hr⟩
    complete := by
      intro s A r h
      obtain ⟨n, hn, hr⟩ := Part.mem_bind_iff.1 (Part.toOption_eq_some_iff.1 h)
      obtain ⟨wait, hw⟩ := Nat.Partrec.Code.evaln_complete.1 hn
      exact ⟨wait, Option.bind_eq_some_iff.2 ⟨n, Option.mem_def.mp hw, Part.mem_ofOption.1 hr⟩⟩ }

/-- Every computable rational function has a code that returns exactly its
rational value on every correctly encoded typed input. -/
theorem exists_rationalCodeOutput_of_computable {α : Type*} [Primcodable α]
    {r : α → ℚ} (hr : Computable r) :
    ∃ code : Nat.Partrec.Code, ∀ a, primRationalCodeOutput code (encode a) = Part.some (r a) := by
  obtain ⟨code, hc⟩ := Nat.Partrec.Code.exists_code.1
    (Partrec.bind_decode₂_iff.1 hr.partrec)
  refine ⟨code, fun a => ?_⟩
  apply Part.eq_some_iff.2
  let n := @Encodable.encode ℚ (@Primcodable.toEncodable ℚ _) (r a)
  refine Part.mem_bind_iff.2 ⟨n, ?_, Part.mem_ofOption.2 (@Encodable.encodek ℚ (@Primcodable.toEncodable ℚ _) (r a))⟩
  rw [hc]
  simp [n]

/-- Any computable rational list report yields exactly that table when run
on the chosen list names of finite sets. In particular, canonical names
give a set-extensional table rather than one indexed by list permutations. -/
theorem exists_boundedRationalTable_of_computable {Q : Type*} [Primcodable Q]
    (names : Finset Q → List Q) {r : ℕ → List Q → ℚ} (hr : Computable₂ r) :
    ∃ code : Nat.Partrec.Code,
      ∀ s A, (boundedPrimRationalTableOfCode code
        (fun t B => encode (t, names B))).output s A = some (r s (names A)) := by
  classical
  obtain ⟨code, hc⟩ := exists_rationalCodeOutput_of_computable hr
  refine ⟨code, fun s A => ?_⟩
  apply Part.toOption_eq_some_iff.2
  rw [hc (s, names A)]
  exact Part.mem_some _

end Kolmogorov.PointToSet
