/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.SelfSimilar.VariableRatioCandidateComputabilityIn
import EffectiveDimension.SelfSimilar.VariableRatioRankDecoder
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-relative rank decoding for variable-ratio stopping words

The finite list of nearby stopping words is computable relative to the
oracle computing the rational approximation table and the rational hub.
Its rank decoder is therefore a partial machine relative to that same
oracle.

Lutz–Mayordomo (2008), Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability Topology ENNReal BigOperators

noncomputable section

private abbrev variableRatioRankParameters := (ℕ × ℕ) × ℕ

private def variableRatioRankPointDecode (n : ℕ) (i : ℕ) :
    Fin n → ℚ :=
  (@Encodable.decode (Fin n → ℚ)
    (@Primcodable.toEncodable _ _) i).getD 0

private def variableRatioRankArguments (n : ℕ)
    (z : variableRatioRankParameters) :
    ℕ × (Fin n → ℚ) :=
  (z.1.2, variableRatioRankPointDecode n z.1.1)

private def variableRatioRankRun {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (z : variableRatioRankParameters) :
    Option (List (Fin k)) :=
  (variableRatioNearbyStoppingList S A m₀ hm₀ l
    (variableRatioRankArguments n z).1 hub
    (variableRatioRankArguments n z).2)[z.2]?

private def variableRatioRankParse
    (xs : List BitString) : variableRatioRankParameters :=
  ((decodeBits (xs.getD 0 ([] : BitString)),
    decodeBits (xs.getD 1 ([] : BitString))),
    decodeBits (xs.getD 2 ([] : BitString)))

private def variableRatioRankProgram {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (xs : List BitString) : Option BitString :=
  (variableRatioRankRun S A m₀ hm₀ l hub
    (variableRatioRankParse xs)).map (wordBits (Fin k))

private def variableRatioRankPartialMachine {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ) :
    List BitString →. BitString :=
  fun xs => (variableRatioRankProgram S A m₀ hm₀ l hub xs : Part BitString)

/-- The fixed-width binary code of a finite-alphabet word is
computable as a function of that word.
Lutz–Mayordomo (2008), Section 3. -/
private theorem variableRatioRankWordBits_computable (k : ℕ) :
    Computable (wordBits (Fin k)) := by
  let table : List BitString :=
    List.ofFn (fun a : Fin k => alphabetCode (Fin k) a)
  have hlookup : Primrec
      (fun a : Fin k => table.getD a.val ([] : BitString)) :=
    (Primrec.list_getD ([] : BitString)).comp
      (Primrec.const table) Primrec.fin_val
  have hletter : Primrec (alphabetCode (Fin k)) := by
    apply hlookup.of_eq
    intro a
    have ha : a.val < table.length := by
      simpa only [table, List.length_ofFn] using a.isLt
    rw [List.getD_eq_getElem table ([] : BitString) ha]
    simp [table]
  have hmap : Primrec
      (fun w : List (Fin k) => w.map (alphabetCode (Fin k))) :=
    Primrec.list_map Primrec.id (hletter.comp Primrec.snd).to₂
  have hflatten : Primrec
      (fun w : List (Fin k) =>
        (w.map (alphabetCode (Fin k))).flatten) :=
    Primrec.list_flatten.comp hmap
  exact hflatten.to_comp.of_eq (fun _ => rfl)

private theorem variableRatioRankGetBits_computable (j : ℕ) :
    Computable (fun xs : List BitString =>
      decodeBits (xs.getD j ([] : BitString))) := by
  have hlookup :=
    (Primrec.list_getD ([] : BitString)).to_comp.comp
      (Computable.id : Computable (@id (List BitString)))
      (Computable.const j)
  have h := decodeBits_computable.comp hlookup
  exact h.of_eq (fun _ => rfl)

/-- A rational hub and a rational approximation table computable in
the same oracle give a rank decoder relative to that oracle.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioRankDecoderIn_of_computable_hub_relative
    {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    VariableRatioRankDecoderIn O S A m₀ hm₀ l hub := by
  have hdecode : Computable (variableRatioRankPointDecode n) :=
    Computable.option_getD Computable.decode (Computable.const 0)
  have hnearby : ComputableIn {charOracle O}
      (fun z : ℕ × (Fin n → ℚ) =>
        variableRatioNearbyStoppingList S A m₀ hm₀ l z.1 hub z.2) :=
    variableRatioNearbyStoppingList_computableIn
      O S A hA m₀ hm₀ l hub hhub
  have hparameters : Computable
      (fun z : variableRatioRankParameters => z.1) :=
    Computable.fst (α := ℕ × ℕ) (β := ℕ)
  have hprecision : Computable (fun z : ℕ × ℕ => z.2) :=
    Computable.snd (α := ℕ) (β := ℕ)
  have hindex : Computable (fun z : ℕ × ℕ => z.1) :=
    Computable.fst (α := ℕ) (β := ℕ)
  have hargs : Computable (variableRatioRankArguments n) :=
    (hprecision.comp hparameters).pair
      (hdecode.comp (hindex.comp hparameters))
  have hlist := hnearby.comp hargs.computableIn
  have hindexIn : ComputableIn {charOracle O}
      (fun z : variableRatioRankParameters => z.2) :=
    ComputableIn.snd (O := {charOracle O})
      (α := ℕ × ℕ) (β := ℕ)
  have hrunComp :=
    (Computable.list_getElem?.computableIn₂
      (O := {charOracle O})).comp hlist hindexIn
  have hrun : ComputableIn {charOracle O}
      (variableRatioRankRun S A m₀ hm₀ l hub) :=
    hrunComp.of_eq (fun _ => rfl)
  have hparse : Computable variableRatioRankParse :=
    ((variableRatioRankGetBits_computable 0).pair
      (variableRatioRankGetBits_computable 1)).pair
      (variableRatioRankGetBits_computable 2)
  have harg : Computable
      (fun z : Option (List (Fin k)) × List (Fin k) => z.2) :=
    Computable.snd
      (α := Option (List (Fin k))) (β := List (Fin k))
  have hwordBase :=
    (variableRatioRankWordBits_computable k).comp harg
  have hword := hwordBase.to₂
  have hwordMap := Computable.option_map Computable.id hword
  have hwordOption : Computable
      (fun u : Option (List (Fin k)) =>
        u.map (wordBits (Fin k))) :=
    hwordMap.of_eq (fun _ => rfl)
  have hrunParsed := hrun.comp hparse.computableIn
  have hprogramComp := hwordOption.computableIn.comp hrunParsed
  have hprogram : ComputableIn {charOracle O}
      (variableRatioRankProgram S A m₀ hm₀ l hub) :=
    hprogramComp.of_eq (fun _ => rfl)
  have hoption : Partrec
      (fun x : Option BitString => (x : Part BitString)) :=
    Computable.ofOption
      (Computable.id : Computable (@id (Option BitString)))
  have hFComp := hoption.partrecIn.comp hprogram
  have hF : PartrecIn {charOracle O}
      (variableRatioRankPartialMachine S A m₀ hm₀ l hub) :=
    hFComp.of_eq (fun _ => rfl)
  refine ⟨variableRatioRankPartialMachine S A m₀ hm₀ l hub, hF, ?_⟩
  intro i r e w hw
  have hi : decodeBits (natBits i) = i :=
    decodeBits_natBits i
  have hr : decodeBits (natBits r) = r :=
    decodeBits_natBits r
  have he : decodeBits (natBits e) = e :=
    decodeBits_natBits e
  have hparsed :
      variableRatioRankParse [natBits i, natBits r, natBits e] =
        ((i, r), e) := by
    simp only [variableRatioRankParse, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hi, hr, he]
  have hrunWord :
      variableRatioRankRun S A m₀ hm₀ l hub ((i, r), e) =
        some w := by
    change
      (variableRatioNearbyStoppingList S A m₀ hm₀ l
        r hub
        ((@Encodable.decode (Fin n → ℚ)
          (@Primcodable.toEncodable _ _) i).getD 0))[e]? = some w
    exact hw
  have hprogramWord :
      variableRatioRankProgram S A m₀ hm₀ l hub
        [natBits i, natBits r, natBits e] =
          some (wordBits (Fin k) w) := by
    simp only [variableRatioRankProgram, hparsed, hrunWord,
      Option.map_some]
  change wordBits (Fin k) w ∈
    (variableRatioRankProgram S A m₀ hm₀ l hub
      [natBits i, natBits r, natBits e] : Part BitString)
  rw [hprogramWord]
  exact Part.mem_some _

end

end Kolmogorov.PointToSet
