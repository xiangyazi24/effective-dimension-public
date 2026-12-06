/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioCandidateComputability
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative rank decoding for variable-ratio stopping words

The rational stopping-word candidate list is computable relative
to its rational hub and the rational ratio approximation. One
relative partial machine recovers the encoded word from a rational
point index, precision, and rank.

Lutz–Mayordomo (2008), Theorem 4.6, effective source coding.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability Topology ENNReal BigOperators

noncomputable section

/-- One partial relative three-input machine recovers a word from
its rank in the finite rational stopping-word candidate list.
Lutz–Mayordomo (2008), Theorem 4.6. -/
def VariableRatioRankDecoderIn {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ) : Prop :=
  ∃ F : List BitString →. BitString,
    PartrecIn {charOracle O} F ∧
    ∀ (i r e : ℕ) (w : List (Fin k)),
      variableRatioNearbyStoppingDecoder S A m₀ hm₀ l r hub
        ((@Encodable.decode (Fin n → ℚ)
          (@Primcodable.toEncodable _ _) i).getD 0) e = some w →
      wordBits (Fin k) w ∈
        F [natBits i, natBits r, natBits e]

/-- The fixed-width binary code of a finite-alphabet word is
computable as a function of that word.
Lutz–Mayordomo (2008), Section 3. -/
private theorem variableRatioWordBits_computable (k : ℕ) :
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

/-- A relative-computable rational hub yields the single
relative rank-decoder machine, uniformly in the rational center,
precision and rank. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioRankDecoderIn_of_computable_hub {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    VariableRatioRankDecoderIn O S A m₀ hm₀ l hub := by
  let Q := Fin n → ℚ
  let Input := (ℕ × ℕ) × ℕ
  let decode : ℕ → Q := fun i =>
    (@Encodable.decode Q (@Primcodable.toEncodable _ _) i).getD 0
  have hdecode : Computable decode :=
    Computable.option_getD Computable.decode (Computable.const 0)
  have hnearby : ComputableIn {charOracle O}
      (fun z : ℕ × Q =>
        variableRatioNearbyStoppingList
          S A m₀ hm₀ l z.1 hub z.2) :=
    variableRatioNearbyStoppingList_computable
      O S A hA m₀ hm₀ l hub hhub
  let args : Input → ℕ × Q :=
    fun z => (z.1.2, decode z.1.1)
  have hargs : Computable args := by
    have hr : Computable (fun z : Input => z.1.2) := by
      exact (Computable.snd.comp Computable.fst).of_eq (fun _ => rfl)
    have hi : Computable (fun z : Input => z.1.1) := by
      exact (Computable.fst.comp Computable.fst).of_eq (fun _ => rfl)
    exact hr.pair (hdecode.comp hi)
  let run : Input → Option (List (Fin k)) :=
    fun z =>
      (variableRatioNearbyStoppingList S A m₀ hm₀ l
        (args z).1 hub (args z).2)[z.2]?
  have hrun : ComputableIn {charOracle O} run := by
    have hlist : ComputableIn {charOracle O}
        (fun z : Input =>
          variableRatioNearbyStoppingList S A m₀ hm₀ l
            (args z).1 hub (args z).2) := by
      exact (hnearby.comp hargs.computableIn).of_eq (fun _ => rfl)
    have hindex : ComputableIn {charOracle O}
        (fun z : Input => z.2) :=
      ComputableIn.snd
    exact (Computable.list_getElem?.computableIn₂.comp hlist hindex).of_eq (fun _ => rfl)
  let parse : List BitString → Input :=
    fun xs =>
      ((decodeBits (xs.getD 0 []), decodeBits (xs.getD 1 [])),
        decodeBits (xs.getD 2 []))
  have hparse : Computable parse := by
    have hget (j : ℕ) : Computable
        (fun xs : List BitString =>
          decodeBits (xs.getD j ([] : BitString))) := by
      have hlookup : Computable
          (fun xs : List BitString => xs.getD j ([] : BitString)) :=
        (Primrec.list_getD ([] : BitString)).to_comp.comp
          (Computable.id : Computable (@id (List BitString)))
          (Computable.const j)
      exact decodeBits_computable.comp hlookup
    exact ((hget 0).pair (hget 1)).pair (hget 2)
  have hwordOption : Computable
      (fun u : Option (List (Fin k)) =>
        u.map (wordBits (Fin k))) := by
    have harg : Computable
        (fun z : Option (List (Fin k)) × List (Fin k) => z.2) :=
      Computable.snd
    have hwordBase := (variableRatioWordBits_computable k).comp harg
    have hword := hwordBase.to₂
    exact (Computable.option_map Computable.id hword).of_eq (fun _ => rfl)
  let program : List BitString → Option BitString :=
    fun xs => (run (parse xs)).map (wordBits (Fin k))
  have hprogram : ComputableIn {charOracle O} program := by
    have hrunParsed : ComputableIn {charOracle O}
        (fun xs : List BitString => run (parse xs)) := by
      exact (hrun.comp hparse.computableIn).of_eq (fun _ => rfl)
    exact (hwordOption.computableIn.comp hrunParsed).of_eq (fun _ => rfl)
  let F : List BitString →. BitString :=
    fun xs => (program xs : Part BitString)
  have hF : PartrecIn {charOracle O} F := by
    have hoption : Partrec
        (fun x : Option BitString => (x : Part BitString)) :=
      Computable.ofOption
        (Computable.id : Computable (@id (Option BitString)))
    exact (hoption.partrecIn.comp hprogram).of_eq (fun _ => rfl)
  refine ⟨F, hF, ?_⟩
  intro i r e w hw
  have hi : decodeBits (natBits i) = i :=
    decodeBits_natBits i
  have hr : decodeBits (natBits r) = r :=
    decodeBits_natBits r
  have he : decodeBits (natBits e) = e :=
    decodeBits_natBits e
  have hparsed :
      parse [natBits i, natBits r, natBits e] = ((i, r), e) := by
    simp only [parse, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some,
      hi, hr, he]
  have hrunWord : run ((i, r), e) = some w := by
    change
      (variableRatioNearbyStoppingList S A m₀ hm₀ l
        r hub (decode i))[e]? = some w
    exact hw
  have hprogramWord :
      program [natBits i, natBits r, natBits e] =
        some (wordBits (Fin k) w) := by
    simp only [program, hparsed, hrunWord, Option.map_some]
  change wordBits (Fin k) w ∈
    (program [natBits i, natBits r, natBits e] : Part BitString)
  rw [hprogramWord]
  exact Part.mem_some _

end

end Kolmogorov.PointToSet
