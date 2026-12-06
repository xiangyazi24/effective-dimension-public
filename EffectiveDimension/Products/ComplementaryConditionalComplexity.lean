/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryStringChains
import EffectiveDimension.Products.ComplementaryCanonicality
import EffectiveDimension.Products.BlockSwap
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Products.InterleavedBinaryComplexity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional complexity estimates for the complementary point

The finite complementary construction preserves ordinary information
against the joined oracle. Each completed block, and the last partial
block, is charged once through the finite string chain rule. The
boundary and selector costs accumulate linearly in the stage index;
the geometric schedule turns the resulting stage-by-logarithm term
into a squared logarithm of the precision.

The word estimate is transferred to Euclidean precision complexity,
then to conditional precision complexity through the canonical point
oracle.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, Lemma 12 and Corollaries 13 and 14.

Strength relative to the printed statement: Lemma 12 is printed with error
`O(log r)`; the estimates here carry the weaker error `C (log₂ (r+2))² + C`.
The printed proof sums `O(j)` over `j` stages, obtaining `O(j²)`, and then
writes `O(log r)`; with `j = O(log r)` this step only gives `O((log r)²)`.
The printed `O(log r)` statement is neither proved nor refuted here. The
dimension statements that use Lemma 12 (Corollaries 13 and 14, Theorem 2)
need only an error that is sublinear in `r`, and are proved with the printed
conclusions.
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

private theorem complementaryBlockPrefix_oracle_preservation
    {n : ℕ} (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j t : ℕ),
      t ≤ complementaryBlockBitLength P j →
      (oraclePrefixComplexityNat (∅ : Set ℕ)
        ((complementaryStageBlock P j).take t)
        (complementaryStageWord P j) : ℝ) ≤
      (oraclePrefixComplexityNat (complementaryJoinedOracle P)
        ((complementaryStageBlock P j).take t)
        (complementaryStageWord P j) : ℝ) +
        C * complementaryConditionalLog (complementaryBlockBitLength P j) + C := by
  obtain ⟨Czero, hCzero, hZero⟩ := zeroWord_conditional_log
  obtain ⟨cLiteral, hLiteral⟩ :=
    oraclePrefixComplexityNat_le_length_add_log (∅ : Set ℕ)
  let D : ℝ := complementaryIncompressibilityConstant P
  let C : ℝ := Czero + D + 2 + |cLiteral|
  have hD : 0 ≤ D := complementaryIncompressibilityConstant_nonneg P
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hCzero, hD, abs_nonneg cLiteral]
  refine ⟨C, hC, ?_⟩
  intro j t ht
  rcases complementaryStageBlock_cases P j with hzero | hrandom
  · have hword :
        (complementaryStageBlock P j).take t = List.replicate t false := by
      rw [hzero.2]
      simp only [List.take_replicate, min_eq_left ht]
    rw [hword]
    have hZeroAt := hZero (complementaryStageWord P j) t
    have hLog := complementaryConditionalLog_mono ht
    have hJoined :
        0 ≤ (oraclePrefixComplexityNat (complementaryJoinedOracle P)
          (List.replicate t false) (complementaryStageWord P j) : ℝ) :=
      Nat.cast_nonneg _
    have hCoeff : Czero ≤ C := by
      dsimp only [C]
      linarith only [hD, abs_nonneg cLiteral]
    have hLogAt := mul_le_mul_of_nonneg_left hLog hCzero
    have hScaled := mul_le_mul_of_nonneg_right hCoeff
      (complementaryConditionalLog_nonneg (complementaryBlockBitLength P j))
    linarith only [hZeroAt, hLogAt, hJoined, hScaled, hCoeff]
  · have hPrefixLength :
        ((complementaryStageBlock P j).take t).length = t := by
      rw [List.length_take, hrandom.2.1, min_eq_left ht]
    have hLiteralAt := hLiteral
      ((complementaryStageBlock P j).take t) (complementaryStageWord P j)
    rw [hPrefixLength] at hLiteralAt
    have hLower := hrandom.2.2.2 t ht
    change (t : ℝ) -
        D * complementaryConditionalLog (complementaryBlockBitLength P j) - D ≤
      (oraclePrefixComplexityNat (complementaryJoinedOracle P)
        ((complementaryStageBlock P j).take t)
        (complementaryStageWord P j) : ℝ) at hLower
    have hLog :
        Real.logb 2 ((t : ℝ) + 1) ≤
          complementaryConditionalLog (complementaryBlockBitLength P j) := by
      unfold complementaryConditionalLog
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      exact_mod_cast
        (show t + 1 ≤ complementaryBlockBitLength P j + 2 by omega)
    have hCoeff : D + 2 ≤ C := by
      dsimp only [C]
      linarith only [hCzero, abs_nonneg cLiteral]
    have hConst : D + cLiteral ≤ C := by
      dsimp only [C]
      linarith only [hCzero, le_abs_self cLiteral]
    have hTwice := mul_le_mul_of_nonneg_left hLog (by norm_num : (0 : ℝ) ≤ 2)
    have hScaled := mul_le_mul_of_nonneg_right hCoeff
      (complementaryConditionalLog_nonneg (complementaryBlockBitLength P j))
    nlinarith only [hLiteralAt, hLower, hTwice, hScaled, hConst]
private theorem complementaryLengthLog_le_scaleLog (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s ell : ℕ), ell ≤ n * s →
      complementaryConditionalLog ell ≤
        complementaryConditionalLog s + C := by
  let C : ℝ := |Real.logb 2 ((n : ℝ) + 2)|
  have hC : 0 ≤ C := abs_nonneg _
  refine ⟨C, hC, ?_⟩
  intro s ell hell
  have hNat : ell + 2 ≤ (n + 2) * (s + 2) := by
    have h := hell
    nlinarith
  have hReal :
      (ell : ℝ) + 2 ≤ ((n : ℝ) + 2) * ((s : ℝ) + 2) := by
    exact_mod_cast hNat
  have hMono :
      complementaryConditionalLog ell ≤
        Real.logb 2 (((n : ℝ) + 2) * ((s : ℝ) + 2)) := by
    unfold complementaryConditionalLog
    exact Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hReal
  have hProduct :
      Real.logb 2 (((n : ℝ) + 2) * ((s : ℝ) + 2)) =
        Real.logb 2 ((n : ℝ) + 2) + complementaryConditionalLog s := by
    unfold complementaryConditionalLog
    rw [Real.logb_mul
      (by positivity : (n : ℝ) + 2 ≠ 0)
      (by positivity : (s : ℝ) + 2 ≠ 0)]
  rw [hProduct] at hMono
  dsimp only [C]
  linarith only [hMono, le_abs_self (Real.logb 2 ((n : ℝ) + 2))]
private theorem complementaryPrefixStep_oracle_preservation
    {n : ℕ} (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j t : ℕ),
      t ≤ complementaryBlockBitLength P j →
      (oracleComplexity (∅ : Set ℕ)
        (complementaryStageWord P j ++ (complementaryStageBlock P j).take t) : ℝ) +
        (oracleComplexity (complementaryJoinedOracle P)
          (complementaryStageWord P j) : ℝ) ≤
      (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P j) : ℝ) +
        (oracleComplexity (complementaryJoinedOracle P)
          (complementaryStageWord P j ++ (complementaryStageBlock P j).take t) : ℝ) +
        C * complementaryConditionalLog (complementaryStageScale P (j + 1)) + C := by
  obtain ⟨cUpper, hUpper⟩ :=
    oracleComplexity_concat_chain_upper (∅ : Set ℕ)
  obtain ⟨Clower, hClower, hLower⟩ :=
    oracleComplexity_concat_chain_lower (complementaryJoinedOracle P)
  obtain ⟨Cblock, hCblock, hBlock⟩ :=
    complementaryBlockPrefix_oracle_preservation P
  obtain ⟨Clength, hClength, hLength⟩ :=
    complementaryLengthLog_le_scaleLog n
  let C : ℝ := Cblock + Clower +
    (Cblock + Clower) * Clength + Cblock + Clower + |cUpper| + 1
  have hProduct : 0 ≤ (Cblock + Clower) * Clength :=
    mul_nonneg (add_nonneg hCblock hClower) hClength
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hCblock, hClower, hProduct, abs_nonneg cUpper]
  refine ⟨C, hC, ?_⟩
  intro j t ht
  have hUpperAt := hUpper (complementaryStageWord P j)
    ((complementaryStageBlock P j).take t)
  have hBlockAt := hBlock j t ht
  have hLowerAt := hLower (complementaryStageWord P j)
    ((complementaryStageBlock P j).take t)
  have hBlockBound :
      complementaryBlockBitLength P j ≤ n * complementaryStageScale P (j + 1) := by
    unfold complementaryBlockBitLength complementaryBlockGap
    exact Nat.mul_le_mul_left n (Nat.sub_le _ _)
  have hPrefixBound :
      (complementaryStageWord P j ++
        (complementaryStageBlock P j).take t).length ≤
          n * complementaryStageScale P (j + 1) := by
    rw [List.length_append, complementaryStageWord_length]
    have htake :
        ((complementaryStageBlock P j).take t).length ≤
          complementaryBlockBitLength P j := by
      rw [List.length_take, complementaryStageBlock_length]
      exact min_le_right _ _
    have hmono := complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ j)
    calc
      n * complementaryStageScale P j +
          ((complementaryStageBlock P j).take t).length ≤
        n * complementaryStageScale P j + complementaryBlockBitLength P j :=
          Nat.add_le_add_left htake _
      _ = n * (complementaryStageScale P j +
          (complementaryStageScale P (j + 1) - complementaryStageScale P j)) := by
        rw [complementaryBlockBitLength, complementaryBlockGap, Nat.mul_add]
      _ = n * complementaryStageScale P (j + 1) := by
        exact congrArg (fun q : ℕ => n * q) (Nat.add_sub_of_le hmono)
  have hLogBlock := hLength (complementaryStageScale P (j + 1))
    (complementaryBlockBitLength P j) hBlockBound
  have hLogPrefix := hLength (complementaryStageScale P (j + 1))
    (complementaryStageWord P j ++
      (complementaryStageBlock P j).take t).length hPrefixBound
  let L : ℝ := complementaryConditionalLog (complementaryStageScale P (j + 1))
  have hL : 0 ≤ L := complementaryConditionalLog_nonneg _
  have hLogBlockAt := mul_le_mul_of_nonneg_left hLogBlock hCblock
  have hLogPrefixAt := mul_le_mul_of_nonneg_left hLogPrefix hClower
  have hLogs :
      Cblock * complementaryConditionalLog (complementaryBlockBitLength P j) +
        Clower * complementaryConditionalLog
          (complementaryStageWord P j ++
            (complementaryStageBlock P j).take t).length ≤
      (Cblock + Clower) * L + (Cblock + Clower) * Clength := by
    dsimp only [L] at hLogBlockAt hLogPrefixAt ⊢
    nlinarith only [hLogBlockAt, hLogPrefixAt]
  have hCoeff : Cblock + Clower ≤ C := by
    dsimp only [C]
    linarith only [hCblock, hClower, hProduct, abs_nonneg cUpper]
  have hConst :
      (Cblock + Clower) * Clength + Cblock + Clower + cUpper ≤ C := by
    dsimp only [C]
    linarith only [hCblock, hClower, le_abs_self cUpper]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change _ ≤ _ + Clower * complementaryConditionalLog
    (complementaryStageWord P j ++
      (complementaryStageBlock P j).take t).length + Clower at hLowerAt
  have hAbsorb :
      Cblock * complementaryConditionalLog (complementaryBlockBitLength P j) +
        Clower * complementaryConditionalLog
          (complementaryStageWord P j ++
            (complementaryStageBlock P j).take t).length +
        Cblock + Clower + cUpper ≤ C * L + C := by
    linarith only [hLogs, hScaled, hConst]
  change _ ≤ _ + C * L + C
  linarith only [hUpperAt, hBlockAt, hLowerAt, hAbsorb]
private theorem complementaryStageWord_oracle_preservation
    {n : ℕ} (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P j) : ℝ) ≤
      (oracleComplexity (complementaryJoinedOracle P)
        (complementaryStageWord P j) : ℝ) +
        C * (j : ℝ) * complementaryConditionalLog (complementaryStageScale P j) +
        C * (j : ℝ) + C := by
  obtain ⟨Cstep, hCstep, hStep⟩ :=
    complementaryPrefixStep_oracle_preservation P
  obtain ⟨Czero, hCzero, hZero⟩ := zeroWord_conditional_log
  let Cbase : ℝ := Czero * complementaryConditionalLog n + Czero
  let C : ℝ := Cstep + Cbase + 1
  have hCbase : 0 ≤ Cbase := by
    dsimp only [Cbase]
    exact add_nonneg
      (mul_nonneg hCzero (complementaryConditionalLog_nonneg n)) hCzero
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hCstep, hCbase]
  refine ⟨C, hC, ?_⟩
  intro j
  induction j with
  | zero =>
      have hZeroAt := hZero [] n
      have hBase :
          (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P 0) : ℝ) ≤ Cbase := by
        simpa only [complementaryStageWord_zero, oracleComplexity, Cbase] using hZeroAt
      have hJoined :
          0 ≤ (oracleComplexity (complementaryJoinedOracle P)
            (complementaryStageWord P 0) : ℝ) := Nat.cast_nonneg _
      have hBaseLe : Cbase ≤ C := by
        dsimp only [C]
        linarith only [hCstep]
      have hTotal :
          (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P 0) : ℝ) ≤
          (oracleComplexity (complementaryJoinedOracle P)
            (complementaryStageWord P 0) : ℝ) + C := by
        linarith only [hBase, hJoined, hBaseLe]
      simpa only [Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero] using hTotal
  | succ j ih =>
      have hStepAt := hStep j (complementaryBlockBitLength P j) le_rfl
      have hTake :
          (complementaryStageBlock P j).take (complementaryBlockBitLength P j) =
            complementaryStageBlock P j := by
        rw [← complementaryStageBlock_length P j, List.take_length]
      rw [hTake, ← complementaryStageWord_succ] at hStepAt
      have hScale := complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ j)
      have hLog := complementaryConditionalLog_mono hScale
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hMul :
          C * (j : ℝ) * complementaryConditionalLog
              (complementaryStageScale P j) ≤
            C * (j : ℝ) * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) :=
        mul_le_mul_of_nonneg_left hLog (mul_nonneg hC hj)
      have hStepLe : Cstep ≤ C := by
        dsimp only [C]
        linarith only [hCbase]
      have hLnext := complementaryConditionalLog_nonneg
        (complementaryStageScale P (j + 1))
      have hStepScaled := mul_le_mul_of_nonneg_right hStepLe hLnext
      have hMain :
          (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P (j + 1)) : ℝ) ≤
          (oracleComplexity (complementaryJoinedOracle P)
            (complementaryStageWord P (j + 1)) : ℝ) +
            C * (j : ℝ) * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) +
            Cstep * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) +
            C * (j : ℝ) + C + Cstep := by
        have hStageCost :
            (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P j) : ℝ) ≤
              (oracleComplexity (complementaryJoinedOracle P)
                (complementaryStageWord P j) : ℝ) +
                C * (j : ℝ) * complementaryConditionalLog
                  (complementaryStageScale P (j + 1)) +
                C * (j : ℝ) + C := by
          calc
            (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P j) : ℝ) ≤
                (oracleComplexity (complementaryJoinedOracle P)
                  (complementaryStageWord P j) : ℝ) +
                  C * (j : ℝ) * complementaryConditionalLog
                    (complementaryStageScale P j) +
                  C * (j : ℝ) + C := ih
            _ ≤ (oracleComplexity (complementaryJoinedOracle P)
                  (complementaryStageWord P j) : ℝ) +
                  C * (j : ℝ) * complementaryConditionalLog
                    (complementaryStageScale P (j + 1)) +
                  C * (j : ℝ) + C := by
              linarith only [hMul]
        calc
          (oracleComplexity (∅ : Set ℕ)
              (complementaryStageWord P (j + 1)) : ℝ) ≤
              (oracleComplexity (∅ : Set ℕ)
                (complementaryStageWord P j) : ℝ) +
              (oracleComplexity (complementaryJoinedOracle P)
                (complementaryStageWord P (j + 1)) : ℝ) -
              (oracleComplexity (complementaryJoinedOracle P)
                (complementaryStageWord P j) : ℝ) +
              Cstep * complementaryConditionalLog
                (complementaryStageScale P (j + 1)) + Cstep := by
            linarith only [hStepAt]
          _ ≤ (oracleComplexity (complementaryJoinedOracle P)
                (complementaryStageWord P (j + 1)) : ℝ) +
              C * (j : ℝ) * complementaryConditionalLog
                (complementaryStageScale P (j + 1)) +
              Cstep * complementaryConditionalLog
                (complementaryStageScale P (j + 1)) +
              C * (j : ℝ) + C + Cstep := by
            linarith only [hStageCost]
      have hBudget :
          C * (j : ℝ) * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) +
            Cstep * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) +
            C * (j : ℝ) + C + Cstep ≤
          C * ((j : ℝ) + 1) * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) +
            C * ((j : ℝ) + 1) + C := by
        calc
          _ ≤ C * (j : ℝ) * complementaryConditionalLog
                (complementaryStageScale P (j + 1)) +
              C * complementaryConditionalLog
                (complementaryStageScale P (j + 1)) +
              C * (j : ℝ) + C + C := by
            linarith only [hStepScaled, hStepLe]
          _ = _ := by ring
      have hTotal :
          (oracleComplexity (∅ : Set ℕ) (complementaryStageWord P (j + 1)) : ℝ) ≤
          (oracleComplexity (complementaryJoinedOracle P)
            (complementaryStageWord P (j + 1)) : ℝ) +
            C * ((j : ℝ) + 1) * complementaryConditionalLog
              (complementaryStageScale P (j + 1)) +
            C * ((j : ℝ) + 1) + C := by
        linarith only [hMain, hBudget]
      simpa only [Nat.cast_succ] using hTotal
private theorem complementaryCoherentWords_interval
    {n : ℕ} (P : ComplementaryBlockParameters n)
    {j r : ℕ}
    (hleft : complementaryStageScale P j ≤ r)
    (hright : r < complementaryStageScale P (j + 1)) :
    (complementaryCoherentWords P).word r =
      complementaryStageWord P j ++
        (complementaryStageBlock P j).take
          (n * (r - complementaryStageScale P j)) := by
  have hprefix := (complementaryCoherentWords P).word_isPrefix
    (Nat.le_of_lt hright)
  have heq := List.prefix_iff_eq_take.mp hprefix
  rw [complementaryCoherentWords_stage,
    complementaryStageWord_succ,
    (complementaryCoherentWords P).word_length] at heq
  calc
    (complementaryCoherentWords P).word r =
        (complementaryStageWord P j ++
          complementaryStageBlock P j).take (n * r) := heq
    _ = (complementaryStageWord P j).take (n * r) ++
        (complementaryStageBlock P j).take
          (n * r - (complementaryStageWord P j).length) := by
      rw [List.take_append]
    _ = complementaryStageWord P j ++
        (complementaryStageBlock P j).take
          (n * r - (complementaryStageWord P j).length) := by
      rw [List.take_of_length_le]
      rw [complementaryStageWord_length]
      exact Nat.mul_le_mul_left n hleft
    _ = complementaryStageWord P j ++
        (complementaryStageBlock P j).take
          (n * (r - complementaryStageScale P j)) := by
      rw [complementaryStageWord_length, Nat.mul_sub_left_distrib]
private theorem complementaryNextScale_log_le_precision_log
    {n : ℕ} (P : ComplementaryBlockParameters n)
    {j r : ℕ} (hjr : complementaryStageScale P j ≤ r) :
    complementaryConditionalLog (complementaryStageScale P (j + 1)) ≤
      complementaryConditionalLog r + 1 := by
  have hupper :
      (complementaryStageScale P (j + 1) : ℝ) ≤
        (1 + P.ratio) * (r : ℝ) + (1 + P.ratio) :=
    complementaryScale_stage_upper P.ratio P.ratio_pos hjr
  have hreal :
      (complementaryStageScale P (j + 1) : ℝ) + 2 ≤
        2 * ((r : ℝ) + 2) := by
    have hratio := P.ratio_lt_one
    have hgap : 0 ≤ 1 - P.ratio := by linarith only [hratio]
    have hr : 0 ≤ (r : ℝ) + 1 := by positivity
    have hprod := mul_nonneg hgap hr
    nlinarith only [hupper, hprod]
  have hmono :
      complementaryConditionalLog (complementaryStageScale P (j + 1)) ≤
        Real.logb 2 (2 * ((r : ℝ) + 2)) := by
    unfold complementaryConditionalLog
    exact Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  have hproduct :
      Real.logb 2 (2 * ((r : ℝ) + 2)) =
        complementaryConditionalLog r + 1 := by
    unfold complementaryConditionalLog
    rw [Real.logb_mul
      (by norm_num : (2 : ℝ) ≠ 0)
      (by positivity : (r : ℝ) + 2 ≠ 0),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  rwa [hproduct] at hmono
/-- Every finite interleaved prefix of the complementary word retains
its ordinary information relative to the joined oracle, with one
uniform squared-logarithmic error. N. Lutz, Section 6, estimate (A)
at the finite-word level. -/
theorem complementaryWord_oraclePreservation {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ)
        ((complementaryCoherentWords P).word r) : ℝ) ≤
      (oracleComplexity (complementaryJoinedOracle P)
        ((complementaryCoherentWords P).word r) : ℝ) +
        C * complementaryConditionalLog r ^ 2 + C := by
  obtain ⟨Cstage, hCstage, hStage⟩ :=
    complementaryStageWord_oracle_preservation P
  obtain ⟨Cstep, hCstep, hStep⟩ :=
    complementaryPrefixStep_oracle_preservation P
  obtain ⟨Cdelta, hCdelta, hDelta⟩ :=
    complementaryScale_stage_log_bound P.ratio P.ratio_pos
  let C : ℝ := 3 * Cstage * Cdelta + Cstage + 3 * Cstep + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr
  obtain ⟨j, hj, hrnext⟩ :=
    complementaryScale_interval_cover_positive P.ratio P.ratio_pos r hr
  have hpart :
      n * (r - complementaryStageScale P j) ≤ complementaryBlockBitLength P j := by
    unfold complementaryBlockBitLength complementaryBlockGap
    exact Nat.mul_le_mul_left n
      (Nat.sub_le_sub_right (Nat.le_of_lt hrnext) _)
  have hStepAt := hStep j (n * (r - complementaryStageScale P j)) hpart
  have hword := complementaryCoherentWords_interval P hj hrnext
  rw [← hword] at hStepAt
  have hStageAt := hStage j
  have hBase :
      (oracleComplexity (∅ : Set ℕ)
        ((complementaryCoherentWords P).word r) : ℝ) ≤
      (oracleComplexity (complementaryJoinedOracle P)
        ((complementaryCoherentWords P).word r) : ℝ) +
        Cstage * (j : ℝ) * complementaryConditionalLog
          (complementaryStageScale P j) + Cstage * (j : ℝ) + Cstage +
        Cstep * complementaryConditionalLog
          (complementaryStageScale P (j + 1)) + Cstep := by
    linarith only [hStepAt, hStageAt]
  have hLogLeft := complementaryConditionalLog_mono hj
  have hLogNext := complementaryNextScale_log_le_precision_log P hj
  have hJ := hDelta j r hj
  have hJ' : (j : ℝ) ≤ Cdelta * complementaryConditionalLog r := by
    simpa only [complementaryConditionalLog] using hJ
  have hJLog :
      Cstage * (j : ℝ) * complementaryConditionalLog
          (complementaryStageScale P j) ≤
        Cstage * Cdelta * complementaryConditionalLog r ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_left hLogLeft (Nat.cast_nonneg j)
    have hsecond := mul_le_mul_of_nonneg_right hJ'
      (complementaryConditionalLog_nonneg r)
    have hscaled := mul_le_mul_of_nonneg_left (hfirst.trans hsecond) hCstage
    calc
      Cstage * (j : ℝ) *
          complementaryConditionalLog (complementaryStageScale P j) =
          Cstage * ((j : ℝ) *
            complementaryConditionalLog (complementaryStageScale P j)) := by ring
      _ ≤ Cstage * ((Cdelta * complementaryConditionalLog r) *
          complementaryConditionalLog r) := hscaled
      _ = Cstage * Cdelta * complementaryConditionalLog r ^ 2 := by ring
  have hJLinear :
      Cstage * (j : ℝ) ≤ Cstage * Cdelta * complementaryConditionalLog r := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hJ' hCstage
  have hStepLog :
      Cstep * complementaryConditionalLog (complementaryStageScale P (j + 1)) ≤
        Cstep * (complementaryConditionalLog r + 1) :=
    mul_le_mul_of_nonneg_left hLogNext hCstep
  have hLinear := complementaryConditionalLog_le_square_add_one r
  have hStageProduct : 0 ≤ Cstage * Cdelta := mul_nonneg hCstage hCdelta
  have hLinearStage := mul_le_mul_of_nonneg_left hLinear hStageProduct
  have hLinearStep := mul_le_mul_of_nonneg_left hLinear hCstep
  dsimp only [C]
  nlinarith only [hBase, hJLog, hJLinear, hStepLog, hLinearStage,
    hLinearStep, hCstage, hCstep, hCdelta, hStageProduct,
    sq_nonneg (complementaryConditionalLog r),
    mul_nonneg hStageProduct (sq_nonneg (complementaryConditionalLog r)),
    mul_nonneg hCstep (sq_nonneg (complementaryConditionalLog r))]
/-- The ordinary dyadic precision complexity of the complementary
point is bounded by its joined-oracle precision complexity with one
uniform squared-logarithmic error. N. Lutz, Section 6, estimate (A). -/
theorem complementaryPoint_empty_le_joinedPrecision {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P)
        (complementaryPoint P) (dyadicRadius r) : ℝ) +
        C * complementaryConditionalLog r ^ 2 + C := by
  obtain ⟨Cword, hCword, hWord⟩ := complementaryWord_oraclePreservation P
  obtain ⟨Cempty, hCempty, hEmpty⟩ :=
    coherentInterleavedWord_precisionComplexity_equiv n P.positive (∅ : Set ℕ)
  obtain ⟨Cjoined, hCjoined, hJoined⟩ :=
    coherentInterleavedWord_precisionComplexity_equiv
      n P.positive (complementaryJoinedOracle P)
  let C : ℝ := Cword + 2 * Cempty + 2 * Cjoined + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hcanonical := complementaryPoint_gridCanonical P
  have hEmptyAt := (hEmpty (complementaryCoherentWords P) hcanonical r).2
  have hJoinedAt := (hJoined (complementaryCoherentWords P) hcanonical r).1
  change
    (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
      (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity (∅ : Set ℕ)
        ((complementaryCoherentWords P).word r) : ℝ) +
        Cempty * complementaryConditionalLog r + Cempty at hEmptyAt
  change
    (oracleComplexity (complementaryJoinedOracle P)
      ((complementaryCoherentWords P).word r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P)
        (complementaryPoint P) (dyadicRadius r) : ℝ) +
        Cjoined * complementaryConditionalLog r + Cjoined at hJoinedAt
  have hWordAt := hWord r hr
  have hLinear := complementaryConditionalLog_le_square_add_one r
  have hSumNonneg : 0 ≤ Cempty + Cjoined := add_nonneg hCempty hCjoined
  have hLinearCost :
      Cempty * complementaryConditionalLog r +
          Cjoined * complementaryConditionalLog r ≤
        (Cempty + Cjoined) * complementaryConditionalLog r ^ 2 +
          Cempty + Cjoined := by
    calc
      _ = (Cempty + Cjoined) * complementaryConditionalLog r := by ring
      _ ≤ (Cempty + Cjoined) *
          (complementaryConditionalLog r ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hLinear hSumNonneg
      _ = _ := by ring
  have hRaw :
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P)
        (complementaryPoint P) (dyadicRadius r) : ℝ) +
        Cword * complementaryConditionalLog r ^ 2 +
        Cword +
        Cempty * complementaryConditionalLog r + Cempty +
        Cjoined * complementaryConditionalLog r + Cjoined := by
    calc
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
          (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
          (oracleComplexity (∅ : Set ℕ)
            ((complementaryCoherentWords P).word r) : ℝ) +
            Cempty * complementaryConditionalLog r + Cempty := hEmptyAt
      _ ≤ (oracleComplexity (complementaryJoinedOracle P)
            ((complementaryCoherentWords P).word r) : ℝ) +
            Cword * complementaryConditionalLog r ^ 2 + Cword +
            Cempty * complementaryConditionalLog r + Cempty := by
        linarith only [hWordAt]
      _ ≤ (precisionComplexityNat (euclideanPresentation n)
            (complementaryJoinedOracle P)
            (complementaryPoint P) (dyadicRadius r) : ℝ) +
            Cword * complementaryConditionalLog r ^ 2 + Cword +
            Cempty * complementaryConditionalLog r + Cempty +
            Cjoined * complementaryConditionalLog r + Cjoined := by
        linarith only [hJoinedAt]
  have hCombined :
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P)
        (complementaryPoint P) (dyadicRadius r) : ℝ) +
        (Cword + Cempty + Cjoined) * complementaryConditionalLog r ^ 2 +
        Cword + 2 * Cempty + 2 * Cjoined := by
    linarith only [hRaw, hLinearCost]
  have hCoeff : Cword + Cempty + Cjoined ≤ C := by
    dsimp only [C]
    linarith only [hCempty, hCjoined]
  have hConst : Cword + 2 * Cempty + 2 * Cjoined ≤ C := by
    dsimp only [C]
    linarith
  have hScaled := mul_le_mul_of_nonneg_right hCoeff
    (sq_nonneg (complementaryConditionalLog r))
  linarith only [hCombined, hScaled, hConst]
/-- The ordinary dyadic precision complexity of the complementary
point is bounded by its base-oracle conditional precision complexity
given the selected source point, with one uniform squared-logarithmic
error. N. Lutz, Section 6, estimate (B). -/
theorem complementaryPoint_empty_le_conditionalPrecision {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
        r r : ℝ) + C * complementaryConditionalLog r ^ 2 + C := by
  obtain ⟨Cpoint, hCpoint, hPoint⟩ :=
    complementaryPoint_empty_le_joinedPrecision P
  obtain ⟨Coracle, coracle, hCoracle, hcoracle, hOracle⟩ :=
    euclideanPointOracle_le_conditionalPrecision
      n n P.positive P.positive P.baseOracle (complementarySourcePoint P)
  let C : ℝ := Cpoint + 2 * Coracle + coracle + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hPointAt := hPoint r hr
  have hOracleAt :
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P) (complementaryPoint P)
        (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
        r r : ℝ) + Coracle * complementaryConditionalLog r + coracle := by
    simpa only [complementaryJoinedOracle, complementaryConditionalLog] using
      hOracle (complementaryPoint P) r r le_rfl
  have hLinear := complementaryConditionalLog_le_square_add_one r
  have hOracleCost :
      Coracle * complementaryConditionalLog r ≤
        Coracle * complementaryConditionalLog r ^ 2 + Coracle := by
    calc
      _ ≤ Coracle * (complementaryConditionalLog r ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hLinear hCoracle
      _ = _ := by ring
  have hRaw :
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
        r r : ℝ) +
        Cpoint * complementaryConditionalLog r ^ 2 + Cpoint +
        Coracle * complementaryConditionalLog r + coracle := by
    linarith only [hPointAt, hOracleAt]
  have hCombined :
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
        r r : ℝ) +
        (Cpoint + Coracle) * complementaryConditionalLog r ^ 2 +
        Cpoint + Coracle + coracle := by
    linarith only [hRaw, hOracleCost]
  have hCoeff : Cpoint + Coracle ≤ C := by
    dsimp only [C]
    linarith only [hCoracle, hcoracle]
  have hConst : Cpoint + Coracle + coracle ≤ C := by
    dsimp only [C]
    linarith only [hCoracle]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff
    (sq_nonneg (complementaryConditionalLog r))
  linarith only [hCombined, hScaled, hConst]


end

end Kolmogorov.PointToSet
