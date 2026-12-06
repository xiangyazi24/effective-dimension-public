/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetDimension
import KolmogorovMathlib.Foundation.NatEncoding

/-!
# Reconstruction complexity in Stull's transfinite construction

The two finite-prefix decoders from Stull's first and second interval
regimes are converted into uniform relative prefix-complexity inequalities.
The additive constants depend only on the fixed oracle and decoder, and are
chosen before the source index, block index, and precision.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 19 and 20.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

universe u

private theorem stullListGetD_computable (i : ℕ) :
    Computable (fun xs : List BitString => xs.getD i []) := by
  have h := (Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const i)
  exact h.to_comp

private def stullFreshPrefixFamily (xs : List BitString) : BitString :=
  stullFreshPrefixDecoder
    ((xs.getD 0 [], xs.getD 1 []), decodeBits (xs.getD 2 []))

private theorem stullFreshPrefixFamily_computable :
    Computable stullFreshPrefixFamily := by
  have hspliced := stullListGetD_computable 0
  have hhead := stullListGetD_computable 1
  have hscaleCode := stullListGetD_computable 2
  have hscale := decodeBits_computable.comp hscaleCode
  have hpair := hspliced.pair hhead
  have hargs := hpair.pair hscale
  have h := stullFreshPrefixDecoder_computable.comp hargs
  exact h.of_eq fun _ => rfl

private def stullAfterBlockPrefixFamily
    (xs : List BitString) : BitString :=
  stullAfterBlockPrefixDecoder
    ((xs.getD 0 [], xs.getD 1 [], xs.getD 2 []),
      (decodeBits (xs.getD 3 []), decodeBits (xs.getD 4 [])))

private theorem stullAfterBlockPrefixFamily_computable :
    Computable stullAfterBlockPrefixFamily := by
  have hspliced := stullListGetD_computable 0
  have hhead := stullListGetD_computable 1
  have hblock := stullListGetD_computable 2
  have hstartCode := stullListGetD_computable 3
  have hendCode := stullListGetD_computable 4
  have hstart := decodeBits_computable.comp hstartCode
  have hend := decodeBits_computable.comp hendCode
  have htriple := hspliced.pair (hhead.pair hblock)
  have hbounds := hstart.pair hend
  have hargs := htriple.pair hbounds
  have h := stullAfterBlockPrefixDecoder_computable.comp hargs
  exact h.of_eq fun _ => rfl

/-- In the first interval regime, the complexity of the source prefix at
the left endpoint is bounded by the complexities of the observed spliced
prefix, the preceding source prefix, and the encoded endpoint, up to one
constant fixed before all indices. Stull, Lemma 19. -/
theorem stullFreshPrefix_reconstructionComplexity
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (a : α) (n r : ℕ),
      stullBlockStart s n ≤ r →
      oracleComplexity A
          (binaryPrefix (signedBinaryBit (X a 0))
            (stullBlockStart s n)) ≤
        oracleComplexity A
            (binaryPrefix
              (stullSplicedBits O (stullBlockStart s)
                (stullBlockEnd s) X a) r) +
          oracleComplexity A
            (binaryPrefix (signedBinaryBit (X a 0))
              (stullPreviousBlockEnd s n)) +
          oracleComplexity A (natBits (stullBlockStart s n)) + c := by
  let F : List BitString →. BitString :=
    fun xs => Part.some (stullFreshPrefixFamily xs)
  have hF : PartrecIn {charOracle A} F :=
    stullFreshPrefixFamily_computable.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 3 F hF
  refine ⟨c, ?_⟩
  intro a n r hr
  let spliced : BitString :=
    binaryPrefix
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r
  let head : BitString :=
    binaryPrefix (signedBinaryBit (X a 0))
      (stullPreviousBlockEnd s n)
  let endpoint : BitString := natBits (stullBlockStart s n)
  let output : BitString :=
    binaryPrefix (signedBinaryBit (X a 0)) (stullBlockStart s n)
  have hout : output ∈ F [spliced, head, endpoint] := by
    change output ∈ Part.some
      (stullFreshPrefixFamily [spliced, head, endpoint])
    apply Part.mem_some_iff.mpr
    dsimp only [output, spliced, head, endpoint]
    simpa [stullFreshPrefixFamily, natBits] using
      (stullFreshPrefixDecoder_eq hs hsone O X a n r hr).symm
  have hbound := hc [spliced, head, endpoint] output (by simp) hout
  dsimp only [output, spliced, head, endpoint] at hbound ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hbound
  omega

/-- In the second interval regime, the complexity of the current source
prefix is bounded by the observed spliced prefix, the preceding source
prefix, the literal overwritten source block, and both encoded endpoints,
up to one constant fixed before all indices. Stull, Lemma 19. -/
theorem stullAfterBlockPrefix_reconstructionComplexity
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (a : α) (n r : ℕ),
      stullBlockEnd s n ≤ r →
      r ≤ stullBlockStart s (n + 1) →
      oracleComplexity A
          (binaryPrefix (signedBinaryBit (X a 0)) r) ≤
        oracleComplexity A
            (binaryPrefix
              (stullSplicedBits O (stullBlockStart s)
                (stullBlockEnd s) X a) r) +
          oracleComplexity A
            (binaryPrefix (signedBinaryBit (X a 0))
              (stullPreviousBlockEnd s n)) +
          oracleComplexity A
            ((binaryPrefix (signedBinaryBit (X a 0))
              (stullBlockEnd s n)).drop (stullBlockStart s n)) +
          oracleComplexity A (natBits (stullBlockStart s n)) +
          oracleComplexity A (natBits (stullBlockEnd s n)) + c := by
  let F : List BitString →. BitString :=
    fun xs => Part.some (stullAfterBlockPrefixFamily xs)
  have hF : PartrecIn {charOracle A} F :=
    stullAfterBlockPrefixFamily_computable.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 5 F hF
  refine ⟨c, ?_⟩
  intro a n r hrleft hrright
  let spliced : BitString :=
    binaryPrefix
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r
  let head : BitString :=
    binaryPrefix (signedBinaryBit (X a 0))
      (stullPreviousBlockEnd s n)
  let block : BitString :=
    (binaryPrefix (signedBinaryBit (X a 0))
      (stullBlockEnd s n)).drop (stullBlockStart s n)
  let leftEndpoint : BitString := natBits (stullBlockStart s n)
  let rightEndpoint : BitString := natBits (stullBlockEnd s n)
  let output : BitString :=
    binaryPrefix (signedBinaryBit (X a 0)) r
  have hout :
      output ∈ F [spliced, head, block, leftEndpoint, rightEndpoint] := by
    change output ∈ Part.some
      (stullAfterBlockPrefixFamily
        [spliced, head, block, leftEndpoint, rightEndpoint])
    apply Part.mem_some_iff.mpr
    dsimp only [output, spliced, head, block, leftEndpoint, rightEndpoint]
    simpa [stullAfterBlockPrefixFamily, natBits] using
      (stullAfterBlockPrefixDecoder_eq
        hs hsone O X a n r hrleft hrright).symm
  have hbound := hc
    [spliced, head, block, leftEndpoint, rightEndpoint]
    output (by simp) hout
  dsimp only [output, spliced, head, block, leftEndpoint, rightEndpoint]
    at hbound ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hbound
  omega

end Kolmogorov.PointToSet
