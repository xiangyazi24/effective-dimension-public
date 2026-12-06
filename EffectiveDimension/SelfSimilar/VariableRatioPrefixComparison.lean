/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioLimits
import EffectiveDimension.Dimension.RelativeKaryMayordomo
import EffectiveDimension.Dimension.BillingsleyGale
import Mathlib.Computability.Primrec.List
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse prefix comparison for k-ary word complexity

Truncating a word by at most a fixed number of symbols changes its
relativized Kolmogorov complexity by at most a constant: a description
of the longer word together with a code for the number of dropped
symbols describes the shorter word. Used for the crossing estimate in
Lutz–Mayordomo (2008), Theorem 4.6, equations (4.19)–(4.21).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators Computability

noncomputable section

private def variableRatioDropCode (j : ℕ) : BitString :=
  List.replicate j false ++ [true]

private def variableRatioDropEncodedSuffix
    (k : ℕ) (xs : List BitString) : BitString :=
  let bits := xs.getD 0 []
  let code := xs.getD 1 []
  bits.take (bits.length - ((code.length - 1) * alphabetWidth (Fin k)))

private theorem variableRatioDropEncodedSuffix_computable (k : ℕ) :
    Computable (variableRatioDropEncodedSuffix k) := by
  unfold variableRatioDropEncodedSuffix
  have h :=
    (Primrec.list_take.comp
      (Primrec.nat_sub.comp
        (Primrec.list_length.comp
          ((Primrec.list_getD ([] : BitString)).comp
            Primrec.id (Primrec.const 0)))
        (Primrec.nat_mul.comp
          (Primrec.nat_sub.comp
            (Primrec.list_length.comp
              ((Primrec.list_getD ([] : BitString)).comp
                Primrec.id (Primrec.const 1)))
            (Primrec.const 1))
          (Primrec.const (alphabetWidth (Fin k)))))
      ((Primrec.list_getD ([] : BitString)).comp
        Primrec.id (Primrec.const 0))).to_comp
  exact h.of_eq fun xs => rfl

private theorem variableRatio_wordBits_append {k : ℕ}
    (u v : List (Fin k)) :
    wordBits (Fin k) (u ++ v) =
      wordBits (Fin k) u ++ wordBits (Fin k) v := by
  induction u with
  | nil => simp [wordBits]
  | cons a u ih =>
      change alphabetCode (Fin k) a ++ wordBits (Fin k) (u ++ v) =
        (alphabetCode (Fin k) a ++ wordBits (Fin k) u) ++ wordBits (Fin k) v
      rw [ih, List.append_assoc]

private theorem variableRatioDropEncodedSuffix_spec {k : ℕ}
    (u v : List (Fin k)) (huv : u <+: v) :
    variableRatioDropEncodedSuffix k
      [wordBits (Fin k) v, variableRatioDropCode (v.length - u.length)] =
      wordBits (Fin k) u := by
  let j := v.length - u.length
  have htake : u = v.take u.length :=
    (List.prefix_iff_eq_take).mp huv
  have hdecomp : v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length := by rw [← htake]
  have htailLen : (v.drop u.length).length = j := by
    simp [j, List.length_drop]
  have hword : wordBits (Fin k) v =
      wordBits (Fin k) u ++ wordBits (Fin k) (v.drop u.length) := by
    calc
      wordBits (Fin k) v =
          wordBits (Fin k) (u ++ v.drop u.length) :=
        congrArg (wordBits (Fin k)) hdecomp
      _ = wordBits (Fin k) u ++ wordBits (Fin k) (v.drop u.length) :=
        variableRatio_wordBits_append u _
  have hcodeLength : (variableRatioDropCode j).length = j + 1 := by
    simp [variableRatioDropCode]
  have htailBitsLength :
      (wordBits (Fin k) (v.drop u.length)).length =
        j * alphabetWidth (Fin k) := by
    rw [kAryWordBits_length, htailLen]
  have hcut :
      ((wordBits (Fin k) u ++ wordBits (Fin k) (v.drop u.length)).length -
        ((variableRatioDropCode j).length - 1) * alphabetWidth (Fin k)) =
        (wordBits (Fin k) u).length := by
    rw [hcodeLength]
    simp [List.length_append, htailBitsLength]
  have htakeBits :
      (wordBits (Fin k) v).take
        ((wordBits (Fin k) v).length -
          ((variableRatioDropCode j).length - 1) * alphabetWidth (Fin k)) =
        wordBits (Fin k) u := by
    rw [hword, hcut]
    simp
  change
    (wordBits (Fin k) v).take
      ((wordBits (Fin k) v).length -
        ((variableRatioDropCode j).length - 1) * alphabetWidth (Fin k)) =
      wordBits (Fin k) u
  exact htakeBits

/-- A bounded increase in prefix length gives a reverse comparison
of k-ary prefix complexities. The suffix length is supplied by one
of finitely many prefix-free unary delimiter codes.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem kAryWordComplexity_prefix_le_extension
    (O : Set ℕ) (k L : ℕ) :
    ∃ C : ℕ, ∀ u v : List (Fin k),
      u <+: v → v.length ≤ u.length + L →
      kAryWordComplexity k O u ≤ kAryWordComplexity k O v + C := by
  classical
  have hF :
      PartrecIn {charOracle O}
        (fun xs : List BitString =>
          Part.some (variableRatioDropEncodedSuffix k xs)) :=
    (variableRatioDropEncodedSuffix_computable k).computableIn.partrecIn
  obtain ⟨cDrop, hcDrop⟩ :=
    oracle_tuple_bounds_composition O 2
      (fun xs : List BitString =>
        Part.some (variableRatioDropEncodedSuffix k xs)) hF
  let cTable : ℕ :=
    (Finset.range (L + 1)).sup
      (fun j => oracleComplexity O (variableRatioDropCode j))
  refine ⟨cTable + cDrop, ?_⟩
  intro u v huv hlen
  let j := v.length - u.length
  have hj : j ≤ L := by omega
  have hcode :
      oracleComplexity O (variableRatioDropCode j) ≤ cTable :=
    Finset.le_sup
      (f := fun t : ℕ => oracleComplexity O (variableRatioDropCode t))
      (Finset.mem_range.mpr (by omega))
  have hmem :
      wordBits (Fin k) u ∈
        Part.some
          (variableRatioDropEncodedSuffix k
            [wordBits (Fin k) v, variableRatioDropCode j]) := by
    rw [Part.mem_some_iff]
    exact (variableRatioDropEncodedSuffix_spec u v huv).symm
  have htuple :=
    hcDrop
      [wordBits (Fin k) v, variableRatioDropCode j]
      (wordBits (Fin k) u) (by simp) hmem
  have htuple' :
      kAryWordComplexity k O u ≤
        kAryWordComplexity k O v +
          oracleComplexity O (variableRatioDropCode j) + cDrop := by
    simpa only [kAryWordComplexity, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] using htuple
  change kAryWordComplexity k O u ≤
    kAryWordComplexity k O v + (cTable + cDrop)
  omega

end

end Kolmogorov.PointToSet
