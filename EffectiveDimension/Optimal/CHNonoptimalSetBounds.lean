/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetOptimality
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform advice and point-complexity bounds in Stull's construction

Literal source prefixes and encoded endpoints have one logarithmic
advice bound fixed before all block and precision parameters. Combining
these estimates with the three exact reconstruction regimes gives a
uniform lower bound at every scale between the preceding block endpoint
and the next block start. A computable copied source gives the matching
upper bound at the copied block endpoint.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 19 and 20.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

universe u

private theorem stullBoundsLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

private theorem stullBoundsLog_one_le
    (p r : ℕ) (hpr : p ≤ r) :
    Real.logb 2 ((p : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast (show p + 1 ≤ r + 2 by omega)

private theorem stullBoundsLog_two_le
    (p r : ℕ) (hpr : p ≤ r) :
    Real.logb 2 ((p : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast Nat.add_le_add_right hpr 2

private theorem stullBoundsBinaryPrefix_range_split
    (w : ℕ → Bool) (p r : ℕ) (hpr : p ≤ r) :
    binaryPrefix w r =
      binaryPrefix w p ++
        (List.range (r - p)).map (fun i => w (p + i)) := by
  unfold binaryPrefix
  calc
    (List.range r).map w =
        (List.range (p + (r - p))).map w := by
          rw [Nat.add_sub_of_le hpr]
    _ = (List.range p).map w ++
          (List.range (r - p)).map (fun i => w (p + i)) := by
          rw [List.range_add, List.map_append, List.map_map]
          rfl

private theorem stullBoundsBinaryPrefix_recover_tail
    (u v : ℕ → Bool) (p r : ℕ) (hpr : p ≤ r)
    (heq : ∀ k : ℕ, p ≤ k → k < r → u k = v k) :
    binaryPrefix u r =
      binaryPrefix u p ++ (binaryPrefix v r).drop p := by
  rw [stullBoundsBinaryPrefix_range_split u p r hpr,
    stullBoundsBinaryPrefix_range_split v p r hpr]
  rw [List.drop_left' (by simp only [binaryPrefix_length])]
  congr 1
  apply List.map_congr_left
  intro i hi
  apply heq (p + i)
  · omega
  · have hir : i < r - p := List.mem_range.mp hi
    omega

private theorem stullFreshGapPrefixDecoder_eq
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n r : ℕ)
    (hprev : stullPreviousBlockEnd s n ≤ r)
    (hstart : r ≤ stullBlockStart s n) :
    stullFreshPrefixDecoder
      ((binaryPrefix
          (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r,
        binaryPrefix (signedBinaryBit (X a 0))
          (stullPreviousBlockEnd s n)), r) =
      binaryPrefix (signedBinaryBit (X a 0)) r := by
  have hprefix :
      binaryPrefix (signedBinaryBit (X a 0)) r =
        binaryPrefix (signedBinaryBit (X a 0))
            (stullPreviousBlockEnd s n) ++
          (binaryPrefix
            (stullSplicedBits O (stullBlockStart s)
              (stullBlockEnd s) X a) r).drop
                (stullPreviousBlockEnd s n) := by
    apply stullBoundsBinaryPrefix_recover_tail
    · exact hprev
    · intro k hkprev hkr
      exact (stullSplicedBits_fresh_before_block
        hs hsone O X a n k hkprev (lt_of_lt_of_le hkr hstart)).symm
  have htake :
      (binaryPrefix
        (stullSplicedBits O (stullBlockStart s)
          (stullBlockEnd s) X a) r).take r =
      binaryPrefix
        (stullSplicedBits O (stullBlockStart s)
          (stullBlockEnd s) X a) r := by
    apply List.take_of_length_le
    rw [binaryPrefix_length]
  dsimp only [stullFreshPrefixDecoder]
  rw [htake, binaryPrefix_length]
  exact hprefix.symm

private theorem stullBoundsListGetD_computable (i : ℕ) :
    Computable (fun xs : List BitString => xs.getD i []) := by
  have h := (Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const i)
  exact h.to_comp

private def stullBoundsFreshPrefixFamily
    (xs : List BitString) : BitString :=
  stullFreshPrefixDecoder
    ((xs.getD 0 [], xs.getD 1 []), decodeBits (xs.getD 2 []))

private theorem stullBoundsFreshPrefixFamily_computable :
    Computable stullBoundsFreshPrefixFamily := by
  have hspliced := stullBoundsListGetD_computable 0
  have hhead := stullBoundsListGetD_computable 1
  have hscaleCode := stullBoundsListGetD_computable 2
  have hscale := decodeBits_computable.comp hscaleCode
  have hargs := (hspliced.pair hhead).pair hscale
  have h := stullFreshPrefixDecoder_computable.comp hargs
  exact h.of_eq fun _ => rfl

/-- Before a copying block, the source prefix at the current precision is
reconstructed from the spliced prefix, the source prefix ending at the
preceding block, and the encoded precision. The constant is fixed before
all source, block, and precision parameters. Stull, Lemma 19. -/
theorem stullFreshGapPrefix_reconstructionComplexity
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (a : α) (n r : ℕ),
      stullPreviousBlockEnd s n ≤ r →
      r ≤ stullBlockStart s n →
      oracleComplexity A
          (binaryPrefix (signedBinaryBit (X a 0)) r) ≤
        oracleComplexity A
            (binaryPrefix
              (stullSplicedBits O (stullBlockStart s)
                (stullBlockEnd s) X a) r) +
          oracleComplexity A
            (binaryPrefix (signedBinaryBit (X a 0))
              (stullPreviousBlockEnd s n)) +
          oracleComplexity A (natBits r) + c := by
  let F : List BitString →. BitString :=
    fun xs => Part.some (stullBoundsFreshPrefixFamily xs)
  have hF : PartrecIn {charOracle A} F :=
    stullBoundsFreshPrefixFamily_computable.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 3 F hF
  refine ⟨c, ?_⟩
  intro a n r hprev hstart
  let spliced : BitString :=
    binaryPrefix
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a) r
  let head : BitString :=
    binaryPrefix (signedBinaryBit (X a 0))
      (stullPreviousBlockEnd s n)
  let endpoint : BitString := natBits r
  let output : BitString := binaryPrefix (signedBinaryBit (X a 0)) r
  have hout : output ∈ F [spliced, head, endpoint] := by
    change output ∈ Part.some
      (stullBoundsFreshPrefixFamily [spliced, head, endpoint])
    apply Part.mem_some_iff.mpr
    dsimp only [output, spliced, head, endpoint]
    simpa [stullBoundsFreshPrefixFamily, natBits] using
      (stullFreshGapPrefixDecoder_eq
        hs hsone O X a n r hprev hstart).symm
  have hbound := hc [spliced, head, endpoint] output (by simp) hout
  dsimp only [output, spliced, head, endpoint] at hbound ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hbound
  omega

/-- A source prefix and one encoded endpoint have a uniform advice bound:
the linear term is only the literal prefix length and every remaining
term is logarithmic in the ambient precision. Stull, Lemma 19. -/
theorem stullFreshAdvice_complexity (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : ℕ → Bool) (p a r : ℕ), p ≤ r → a ≤ r →
        (oracleComplexity A (binaryPrefix w p) : ℝ) +
            (oracleComplexity A (natBits a) : ℝ) ≤
          (p : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cLiteral, hLiteral⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  let C : ℝ := 4 + |cLiteral| + |cNat|
  have hCfour : (4 : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cLiteral, abs_nonneg cNat]
  have hC : 0 ≤ C := by linarith only [hCfour]
  have hconst : cLiteral + cNat ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cLiteral, le_abs_self cNat]
  refine ⟨C, hC, ?_⟩
  intro w p a r hpr har
  have hp := hLiteral (binaryPrefix w p)
  rw [binaryPrefix_length] at hp
  have ha :
      (oracleComplexity A (natBits a) : ℝ) ≤
        2 * Real.logb 2 ((a : ℝ) + 1) + cNat := by
    simpa only [oracleNatComplexity] using hNat a
  have hlogP := stullBoundsLog_one_le p r hpr
  have hlogA := stullBoundsLog_one_le a r har
  have hscale := mul_le_mul_of_nonneg_right hCfour
    (stullBoundsLog_nonneg r)
  linarith only [hp, ha, hlogP, hlogA, hscale, hconst]

/-- The preceding source prefix, the overwritten source block, and both
encoded endpoints have a uniform advice bound. Its only linear terms are
the two literal lengths; all remaining terms are logarithmic in the
ambient precision. Stull, Lemma 19. -/
theorem stullAfterBlockAdvice_complexity (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : ℕ → Bool) (p a b r : ℕ),
        p ≤ r → a ≤ b → b ≤ r →
        (oracleComplexity A (binaryPrefix w p) : ℝ) +
            (oracleComplexity A
              ((binaryPrefix w b).drop a) : ℝ) +
            (oracleComplexity A (natBits a) : ℝ) +
            (oracleComplexity A (natBits b) : ℝ) ≤
          (p : ℝ) + ((b - a : ℕ) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cLiteral, hLiteral⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  let C : ℝ := 8 + 2 * |cLiteral| + 2 * |cNat|
  have hCeight : (8 : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cLiteral, abs_nonneg cNat]
  have hC : 0 ≤ C := by linarith only [hCeight]
  have hconst : 2 * cLiteral + 2 * cNat ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cLiteral, le_abs_self cNat]
  refine ⟨C, hC, ?_⟩
  intro w p a b r hpr hab hbr
  have hp := hLiteral (binaryPrefix w p)
  rw [binaryPrefix_length] at hp
  have hblock := hLiteral ((binaryPrefix w b).drop a)
  simp only [List.length_drop, binaryPrefix_length] at hblock
  have ha :
      (oracleComplexity A (natBits a) : ℝ) ≤
        2 * Real.logb 2 ((a : ℝ) + 1) + cNat := by
    simpa only [oracleNatComplexity] using hNat a
  have hb :
      (oracleComplexity A (natBits b) : ℝ) ≤
        2 * Real.logb 2 ((b : ℝ) + 1) + cNat := by
    simpa only [oracleNatComplexity] using hNat b
  have hlogP := stullBoundsLog_one_le p r hpr
  have hlogBlock := stullBoundsLog_one_le (b - a) r
    ((Nat.sub_le b a).trans hbr)
  have hlogA := stullBoundsLog_one_le a r (hab.trans hbr)
  have hlogB := stullBoundsLog_one_le b r hbr
  have hscale := mul_le_mul_of_nonneg_right hCeight
    (stullBoundsLog_nonneg r)
  linarith only [hp, hblock, ha, hb, hlogP, hlogBlock,
    hlogA, hlogB, hscale, hconst]

/-- For a canonical binary stream, binary-prefix complexity and
one-dimensional Euclidean precision complexity differ by one uniform
logarithmic term. Stull, Lemma 19, binary coding comparison. -/
theorem stullBinaryPrefix_precision_equiv (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → Bool),
      HasCanonicalBinaryExpansion w → ∀ r : ℕ, 1 ≤ r →
      |(oracleComplexity A (binaryPrefix w r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ)| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 1
  obtain ⟨cBits, hcBits, hBits⟩ := binaryReal_gridCode_equiv A
  let C : ℝ := cBits + 4 + |cGrid|
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hcoeff : cBits + 4 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cGrid]
  have hconst : cBits + cGrid ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cGrid]
  refine ⟨C, hC, ?_⟩
  intro w hw r hr
  have hg := hGrid (euclideanOne (binaryReal w)) r
  have hb := (hBits w hw r hr).2
  have hscale := mul_le_mul_of_nonneg_right hcoeff
    (stullBoundsLog_nonneg r)
  have hboth := abs_le.mp hb
  apply abs_le.mpr
  constructor <;>
    linarith only [hg.1, hg.2, hboth.1, hboth.2, hscale, hconst]

/-- Relative randomness gives a uniform lower precision bound throughout
all three portions of every schedule cycle: the fresh interval before a
block, the copied block, and the fresh interval after it. The same
constant precedes every block and precision. Stull, Lemma 19. -/
theorem stullSplicedPoint_precision_lower_bounds
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (A : Set ℕ) (a : α)
    (hRandom : IsRelativePrefixRandom A (X a))
    (hCanonical : HasCanonicalBinaryExpansion
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n r : ℕ, 1 ≤ r →
      (stullPreviousBlockEnd s n ≤ r →
        r ≤ stullBlockStart s n →
        (r : ℝ) - (stullPreviousBlockEnd s n : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne (binaryReal
              (stullSplicedBits O (stullBlockStart s)
                (stullBlockEnd s) X a))) (dyadicRadius r) : ℝ)) ∧
      (stullBlockStart s n ≤ r → r ≤ stullBlockEnd s n →
        (stullBlockStart s n : ℝ) -
            (stullPreviousBlockEnd s n : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne (binaryReal
              (stullSplicedBits O (stullBlockStart s)
                (stullBlockEnd s) X a))) (dyadicRadius r) : ℝ)) ∧
      (stullBlockEnd s n ≤ r →
        r ≤ stullBlockStart s (n + 1) →
        (r : ℝ) - ((stullBlockEnd s n -
              stullBlockStart s n : ℕ) : ℝ) -
            (stullPreviousBlockEnd s n : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne (binaryReal
              (stullSplicedBits O (stullBlockStart s)
                (stullBlockEnd s) X a))) (dyadicRadius r) : ℝ)) := by
  obtain ⟨cRandom, hcRandom, hRandomPrefix⟩ :=
    stullRelativeRandom_binaryPrefix_lower A (X a) hRandom
  obtain ⟨cGap, hGap⟩ :=
    stullFreshGapPrefix_reconstructionComplexity hs hsone O X A
  obtain ⟨cCopy, hCopy⟩ :=
    stullFreshPrefix_reconstructionComplexity hs hsone O X A
  obtain ⟨cAfter, hAfter⟩ :=
    stullAfterBlockPrefix_reconstructionComplexity hs hsone O X A
  obtain ⟨cFresh, hcFresh, hFreshAdvice⟩ :=
    stullFreshAdvice_complexity A
  obtain ⟨cBlock, hcBlock, hBlockAdvice⟩ :=
    stullAfterBlockAdvice_complexity A
  obtain ⟨cGrid, hcGrid, hGrid⟩ :=
    stullBinaryPrefix_precision_equiv A
  let C : ℝ := cRandom + cFresh + cBlock + cGrid +
    (cGap : ℝ) + (cCopy : ℝ) + (cAfter : ℝ) + 1
  have hgap : (0 : ℝ) ≤ (cGap : ℝ) := Nat.cast_nonneg cGap
  have hcopy : (0 : ℝ) ≤ (cCopy : ℝ) := Nat.cast_nonneg cCopy
  have hafter : (0 : ℝ) ≤ (cAfter : ℝ) := Nat.cast_nonneg cAfter
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hcRandom, hcFresh, hcBlock, hcGrid,
      hgap, hcopy, hafter]
  have hGapCoeff : cRandom + cFresh + cGrid ≤ C := by
    dsimp only [C]
    linarith only [hcBlock, hgap, hcopy, hafter]
  have hGapConst :
      cRandom + cFresh + cGrid + (cGap : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hcBlock, hcopy, hafter]
  have hCopyCoeff : cRandom + cFresh + cGrid ≤ C := hGapCoeff
  have hCopyConst :
      cRandom + cFresh + cGrid + (cCopy : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hcBlock, hgap, hafter]
  have hAfterCoeff : cRandom + cBlock + cGrid ≤ C := by
    dsimp only [C]
    linarith only [hcFresh, hgap, hcopy, hafter]
  have hAfterConst :
      cRandom + cBlock + cGrid + (cAfter : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hcFresh, hgap, hcopy]
  refine ⟨C, hC, ?_⟩
  intro n r hr
  let w := stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a
  have hGridBound := hGrid w hCanonical r hr
  have hGridUpper := (abs_le.mp hGridBound).2
  have hLog := stullBoundsLog_nonneg r
  constructor
  · intro hprev hstart
    have hRecNat := hGap a n r hprev hstart
    have hRec :
        (oracleComplexity A
          (binaryPrefix (signedBinaryBit (X a 0)) r) : ℝ) ≤
        (oracleComplexity A (binaryPrefix w r) : ℝ) +
          (oracleComplexity A
            (binaryPrefix (signedBinaryBit (X a 0))
              (stullPreviousBlockEnd s n)) : ℝ) +
          (oracleComplexity A (natBits r) : ℝ) + (cGap : ℝ) := by
      exact_mod_cast hRecNat
    have hAdvice := hFreshAdvice
      (signedBinaryBit (X a 0)) (stullPreviousBlockEnd s n) r r
      hprev le_rfl
    have hSource := hRandomPrefix r
    have hScale := mul_le_mul_of_nonneg_right hGapCoeff hLog
    dsimp only [w] at hGridUpper ⊢
    linarith only [hRec, hAdvice, hSource, hGridUpper,
      hScale, hGapConst]
  · constructor
    · intro hstart hend
      have hRecNat := hCopy a n r hstart
      have hRec :
          (oracleComplexity A
            (binaryPrefix (signedBinaryBit (X a 0))
              (stullBlockStart s n)) : ℝ) ≤
          (oracleComplexity A (binaryPrefix w r) : ℝ) +
            (oracleComplexity A
              (binaryPrefix (signedBinaryBit (X a 0))
                (stullPreviousBlockEnd s n)) : ℝ) +
            (oracleComplexity A
              (natBits (stullBlockStart s n)) : ℝ) +
            (cCopy : ℝ) := by
        exact_mod_cast hRecNat
      have hprevR :=
        (stullPreviousBlockEnd_le_start hs hsone n).trans hstart
      have hAdvice := hFreshAdvice
        (signedBinaryBit (X a 0))
        (stullPreviousBlockEnd s n) (stullBlockStart s n) r
        hprevR hstart
      have hSource := hRandomPrefix (stullBlockStart s n)
      have hSourceLog := stullBoundsLog_two_le
        (stullBlockStart s n) r hstart
      have hSourceScale :=
        mul_le_mul_of_nonneg_left hSourceLog hcRandom
      have hScale := mul_le_mul_of_nonneg_right hCopyCoeff hLog
      dsimp only [w] at hGridUpper ⊢
      linarith only [hRec, hAdvice, hSource, hSourceScale,
        hGridUpper, hScale, hCopyConst]
    · intro hend hnext
      have hRecNat := hAfter a n r hend hnext
      have hRec :
          (oracleComplexity A
            (binaryPrefix (signedBinaryBit (X a 0)) r) : ℝ) ≤
          (oracleComplexity A (binaryPrefix w r) : ℝ) +
            (oracleComplexity A
              (binaryPrefix (signedBinaryBit (X a 0))
                (stullPreviousBlockEnd s n)) : ℝ) +
            (oracleComplexity A
              ((binaryPrefix (signedBinaryBit (X a 0))
                (stullBlockEnd s n)).drop
                  (stullBlockStart s n)) : ℝ) +
            (oracleComplexity A
              (natBits (stullBlockStart s n)) : ℝ) +
            (oracleComplexity A
              (natBits (stullBlockEnd s n)) : ℝ) +
            (cAfter : ℝ) := by
        exact_mod_cast hRecNat
      have hstartEnd := stullBlockStart_le_end hs hsone n
      have hprevR := (stullPreviousBlockEnd_le_start hs hsone n).trans
        (hstartEnd.trans hend)
      have hAdvice := hBlockAdvice
        (signedBinaryBit (X a 0))
        (stullPreviousBlockEnd s n) (stullBlockStart s n)
        (stullBlockEnd s n) r hprevR hstartEnd hend
      have hSource := hRandomPrefix r
      have hScale := mul_le_mul_of_nonneg_right hAfterCoeff hLog
      dsimp only [w] at hGridUpper ⊢
      linarith only [hRec, hAdvice, hSource, hGridUpper,
        hScale, hAfterConst]

private def stullCopiedEndpointFamily
    (f : ℕ → BitString) (xs : List BitString) : BitString :=
  xs.getD 0 [] ++
    (f (decodeBits (xs.getD 2 []))).drop
      (decodeBits (xs.getD 1 []))

private theorem stullCopiedEndpointFamily_computableIn
    (A : Set ℕ) (f : ℕ → BitString)
    (hf : ComputableIn {charOracle A} f) :
    ComputableIn {charOracle A} (stullCopiedEndpointFamily f) := by
  have hhead := stullBoundsListGetD_computable 0
  have hleftCode := stullBoundsListGetD_computable 1
  have hrightCode := stullBoundsListGetD_computable 2
  have hleft := decodeBits_computable.comp hleftCode
  have hright := decodeBits_computable.comp hrightCode
  have hvalue := hf.comp hright.computableIn
  have hdrop : Computable
      (fun z : ℕ × BitString => z.2.drop z.1) := by
    have h := Primrec.list_drop.to_comp.comp
      (Computable.fst : Computable (@Prod.fst ℕ BitString))
      (Computable.snd : Computable (@Prod.snd ℕ BitString))
    exact h.of_eq fun _ => rfl
  have htail := hdrop.computableIn.comp
    (hleft.computableIn.pair hvalue)
  have happend : Computable
      (fun z : BitString × BitString => z.1 ++ z.2) := by
    have h := Primrec.list_append.to_comp.comp
      (Computable.fst : Computable (@Prod.fst BitString BitString))
      (Computable.snd : Computable (@Prod.snd BitString BitString))
    exact h.of_eq fun _ => rfl
  have h := happend.computableIn.comp
    (hhead.computableIn.pair htail)
  exact h.of_eq fun _ => rfl

private theorem stullCopiedEndpointFamily_eq
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (b : {b : α // O.r b a}) (n : ℕ)
    (hassign : stullPredecessorRepeat O a n = some b) :
    stullCopiedEndpointFamily
      (fun r => binaryPrefix (signedBinaryBit (X b.1 0)) r)
      [binaryPrefix
        (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
          (stullBlockStart s n),
        natBits (stullBlockStart s n), natBits (stullBlockEnd s n)] =
      binaryPrefix
        (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
        (stullBlockEnd s n) := by
  have hprefix := stullBoundsBinaryPrefix_recover_tail
    (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
    (signedBinaryBit (X b.1 0))
    (stullBlockStart s n) (stullBlockEnd s n)
    (stullBlockStart_le_end hs hsone n)
    (fun k hkleft hkright =>
      stullSplicedBits_schedule_copy
        hs hsone O X a b n k hassign ⟨hkleft, hkright⟩)
  simpa [stullCopiedEndpointFamily, natBits] using hprefix.symm

/-- If the candidate oracle computes the copied source prefixes, then at
every block assigned to that source the spliced point has precision
complexity at most the block start plus one uniform logarithmic term.
Stull, Lemmas 18 and 19, copied-block upper bound. -/
theorem stullSplicedPoint_copiedEndpoint_upper
    {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (A : Set ℕ) (a : α) (b : {b : α // O.r b a})
    (hCanonical : HasCanonicalBinaryExpansion
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a))
    (hsource : ComputableIn {charOracle A}
      (fun r => binaryPrefix (signedBinaryBit (X b.1 0)) r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      stullPredecessorRepeat O a n = some b →
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal
          (stullSplicedBits O (stullBlockStart s)
            (stullBlockEnd s) X a)))
        (dyadicRadius (stullBlockEnd s n)) : ℝ) ≤
        (stullBlockStart s n : ℝ) +
          C * Real.logb 2 ((stullBlockEnd s n : ℝ) + 2) + C := by
  let f : ℕ → BitString :=
    fun r => binaryPrefix (signedBinaryBit (X b.1 0)) r
  let F : List BitString →. BitString :=
    fun xs => Part.some (stullCopiedEndpointFamily f xs)
  have hf : ComputableIn {charOracle A} f := by
    simpa only [f] using hsource
  have hF : PartrecIn {charOracle A} F :=
    (stullCopiedEndpointFamily_computableIn A f hf).partrecIn
  obtain ⟨cCompose, hCompose⟩ :=
    oracle_tuple_bounds_composition A 3 F hF
  obtain ⟨cLiteral, hLiteral⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  obtain ⟨cGrid, hcGrid, hGrid⟩ :=
    stullBinaryPrefix_precision_equiv A
  let C : ℝ := 6 + |cLiteral| + 2 * |cNat| +
    (cCompose : ℝ) + cGrid
  have hComposeNonneg : (0 : ℝ) ≤ (cCompose : ℝ) :=
    Nat.cast_nonneg cCompose
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cLiteral, abs_nonneg cNat,
      hComposeNonneg, hcGrid]
  have hcoeff : 6 + cGrid ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cLiteral, abs_nonneg cNat,
      hComposeNonneg]
  have hconst :
      cLiteral + 2 * cNat + (cCompose : ℝ) + cGrid ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cLiteral, le_abs_self cNat]
  refine ⟨C, hC, ?_⟩
  intro n hassign
  let head : BitString :=
    binaryPrefix
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
      (stullBlockStart s n)
  let leftEndpoint : BitString := natBits (stullBlockStart s n)
  let rightEndpoint : BitString := natBits (stullBlockEnd s n)
  let output : BitString :=
    binaryPrefix
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
      (stullBlockEnd s n)
  have hout : output ∈ F [head, leftEndpoint, rightEndpoint] := by
    change output ∈ Part.some
      (stullCopiedEndpointFamily f [head, leftEndpoint, rightEndpoint])
    apply Part.mem_some_iff.mpr
    dsimp only [output, head, leftEndpoint, rightEndpoint, f]
    exact (stullCopiedEndpointFamily_eq
      hs hsone O X a b n hassign).symm
  have hboundNat := hCompose [head, leftEndpoint, rightEndpoint]
    output (by simp) hout
  have hbound :
      (oracleComplexity A output : ℝ) ≤
        (oracleComplexity A head : ℝ) +
          (oracleComplexity A leftEndpoint : ℝ) +
          (oracleComplexity A rightEndpoint : ℝ) +
          (cCompose : ℝ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] at hboundNat
    have hboundNat' : oracleComplexity A output ≤
        oracleComplexity A head + oracleComplexity A leftEndpoint +
          oracleComplexity A rightEndpoint + cCompose := by
      omega
    exact_mod_cast hboundNat'
  have hhead := hLiteral head
  dsimp only [head] at hhead
  rw [binaryPrefix_length] at hhead
  have hleft :
      (oracleComplexity A leftEndpoint : ℝ) ≤
        2 * Real.logb 2 ((stullBlockStart s n : ℝ) + 1) + cNat := by
    dsimp only [leftEndpoint]
    simpa only [oracleNatComplexity] using hNat (stullBlockStart s n)
  have hright :
      (oracleComplexity A rightEndpoint : ℝ) ≤
        2 * Real.logb 2 ((stullBlockEnd s n : ℝ) + 1) + cNat := by
    dsimp only [rightEndpoint]
    simpa only [oracleNatComplexity] using hNat (stullBlockEnd s n)
  have hstartEnd := stullBlockStart_le_end hs hsone n
  have hlogStart := stullBoundsLog_one_le
    (stullBlockStart s n) (stullBlockEnd s n) hstartEnd
  have hlogEnd := stullBoundsLog_one_le
    (stullBlockEnd s n) (stullBlockEnd s n) le_rfl
  have hprefix :
      (oracleComplexity A output : ℝ) ≤
        (stullBlockStart s n : ℝ) +
          6 * Real.logb 2 ((stullBlockEnd s n : ℝ) + 2) +
          cLiteral + 2 * cNat + (cCompose : ℝ) := by
    linarith only [hbound, hhead, hleft, hright,
      hlogStart, hlogEnd]
  have hendOne : 1 ≤ stullBlockEnd s n := by
    have hendTwo := stullBlockEnd_two_le hs hsone n
    omega
  have hgrid := hGrid
    (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a)
    hCanonical (stullBlockEnd s n) hendOne
  have hprecision := (abs_le.mp hgrid).1
  have hscale := mul_le_mul_of_nonneg_right hcoeff
    (stullBoundsLog_nonneg (stullBlockEnd s n))
  dsimp only [output] at hprefix hprecision ⊢
  linarith only [hprefix, hprecision, hscale, hconst]

end Kolmogorov.PointToSet
