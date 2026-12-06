/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CapConsolidation
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Euclidean.PointChainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private theorem retention_nat_le_two_pow (s : ℕ) :
    s ≤ 2 ^ s := by
  induction s with
  | zero =>
      norm_num
  | succ s ih =>
      calc
        s + 1 ≤ 2 ^ s + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (s + 1) := by
          have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
          rw [pow_succ]
          omega

private theorem retention_logb_two_le_precision (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hpow : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast retention_nat_le_two_pow (r + 2)
  calc
    Real.logb 2 ((r : ℝ) + 2) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    _ = (r : ℝ) + 2 := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

private theorem retention_logb_two_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

private def retentionPairSwap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem retentionPairSwap_computable :
    Computable retentionPairSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

private theorem retentionPairSwap_pair (u v : BitString) :
    retentionPairSwap (pairCode u v) = pairCode v u := by
  simp [retentionPairSwap, decodeFirst_pairCode, decodeSecond_pairCode]

private theorem retention_string_symmetry (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (U V : BitString) (R : ℝ),
        (oraclePrefixComplexityNat A V U : ℝ) ≤ R →
        ((oracleComplexity A U : ℝ) -
            (oracleComplexity A V : ℝ) -
            2 * Real.logb 2 ((oracleComplexity A U : ℝ) + 1) - c ≤
          (oraclePrefixComplexityNat A U V : ℝ)) ∧
        ((oraclePrefixComplexityNat A U V : ℝ) ≤
          (oracleComplexity A U : ℝ) -
            (oracleComplexity A V : ℝ) + R +
            2 * Real.logb 2 ((oracleComplexity A V : ℝ) + 1) + c) := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_output_map_le A retentionPairSwap retentionPairSwap_computable
  let c : ℝ := 2 * |cChain| + (cSwap : ℝ)
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro U V R hRecover
  have hChainLowerUV := (hChain U V).2
  have hChainUpperUV := (hChain U V).1
  have hChainLowerVU := (hChain V U).2
  have hChainUpperVU := (hChain V U).1
  have hSwapUVNat :
      oracleComplexity A (pairCode U V) ≤
        oracleComplexity A (pairCode V U) + cSwap := by
    simpa only [oracleComplexity, retentionPairSwap_pair] using
      hSwap (pairCode V U) ([] : BitString)
  have hSwapVUNat :
      oracleComplexity A (pairCode V U) ≤
        oracleComplexity A (pairCode U V) + cSwap := by
    simpa only [oracleComplexity, retentionPairSwap_pair] using
      hSwap (pairCode U V) ([] : BitString)
  have hSwapUV :
      (oracleComplexity A (pairCode U V) : ℝ) ≤
        (oracleComplexity A (pairCode V U) : ℝ) + (cSwap : ℝ) := by
    exact_mod_cast hSwapUVNat
  have hSwapVU :
      (oracleComplexity A (pairCode V U) : ℝ) ≤
        (oracleComplexity A (pairCode U V) : ℝ) + (cSwap : ℝ) := by
    exact_mod_cast hSwapVUNat
  have hRecoverNonneg :
      0 ≤ (oraclePrefixComplexityNat A V U : ℝ) := by
    exact_mod_cast (Nat.zero_le (oraclePrefixComplexityNat A V U))
  have hLower :
      (oracleComplexity A U : ℝ) -
          (oracleComplexity A V : ℝ) -
          2 * Real.logb 2 ((oracleComplexity A U : ℝ) + 1) - c ≤
        (oraclePrefixComplexityNat A U V : ℝ) := by
    dsimp only [c]
    linarith only [hChainLowerUV, hSwapUV, hChainUpperVU,
      hRecoverNonneg, le_abs_self cChain]
  have hUpper :
      (oraclePrefixComplexityNat A U V : ℝ) ≤
        (oracleComplexity A U : ℝ) -
          (oracleComplexity A V : ℝ) + R +
          2 * Real.logb 2 ((oracleComplexity A V : ℝ) + 1) + c := by
    dsimp only [c]
    linarith only [hChainUpperUV, hSwapVU, hChainLowerVU,
      hRecover, le_abs_self cChain]
  exact ⟨hLower, hUpper⟩

private theorem retention_advice_grid_recoverable
    (n : ℕ) (hn : 0 < n) (B C0 : Set ℕ)
    (hBC : charOracle B ≤ᵀ charOracle C0)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        (oraclePrefixComplexityNat B
          (advisedCapAdvice n hn B z η r)
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) ≤
            R * Real.logb 2 ((r : ℝ) + 2) + R ∧
        (oraclePrefixComplexityNat C0
          (advisedCapAdvice n hn B z η r)
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) ≤
            R * Real.logb 2 ((r : ℝ) + 2) + R := by
  obtain ⟨cAdvice, hcAdvice, hAdvice⟩ :=
    advisedCapAdvice_recoverable_uniform n hn B z
  obtain ⟨cRefine, hRefine⟩ :=
    oracle_condition_advice_cost B
      (rationalConditionalRefinementCode n)
      (rationalConditionalRefinementCode_computable n)
      (refinementAdviceBound n)
  obtain ⟨cSim, hSim⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional B C0 hBC
  let R : ℝ := cAdvice + 4 + |cRefine| + (cSim : ℝ)
  have hSimNonneg : (0 : ℝ) ≤ (cSim : ℝ) := Nat.cast_nonneg cSim
  have hRefineNonneg : (0 : ℝ) ≤ |cRefine| := abs_nonneg _
  have hR : 0 ≤ R := by
    dsimp [R]
    linarith only [hcAdvice, hSimNonneg, hRefineNonneg]
  refine ⟨R, hR, ?_⟩
  intro η hη r
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n
    (realDyadicGrid z (r + dyadicGridShift n))
  let σ := advisedCapAdvice n hn B z η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := retention_logb_two_nonneg r
  obtain ⟨a, ha, hRefinement⟩ :=
    rationalConditionalRefinementCode_exists z r
  let i := decodeBits V
  have hi :
      dist ((euclideanPresentation n).ι i) z < dyadicRadius r := by
    simpa only [i, V, euclideanPresentation_rationalVectorCode_center] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball z r))
  have hCanonical :
      natBits (euclideanCanonicalIndex n i) = V := by
    dsimp only [i, V]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hFine :
      (oraclePrefixComplexityNat B σ V : ℝ) ≤
        cAdvice * L + cAdvice := by
    simpa only [σ, L, hCanonical] using hAdvice η hη r i hi
  have hRefineRaw := hRefine σ U r a ha
  rw [hRefinement] at hRefineRaw
  have hRefineCost :
      (oraclePrefixComplexityNat B σ U : ℝ) ≤
        (oraclePrefixComplexityNat B σ V : ℝ) +
          4 * L + cRefine := by
    simpa only [σ, U, V, L] using hRefineRaw
  have hRecoverB :
      (oraclePrefixComplexityNat B σ U : ℝ) ≤
        (cAdvice + 4) * L + cAdvice + |cRefine| := by
    linarith only [hRefineCost, hFine, le_abs_self cRefine]
  have hSimNat :
      oraclePrefixComplexityNat C0 σ U ≤
        oraclePrefixComplexityNat B σ U + cSim := hSim σ U
  have hSimReal :
      (oraclePrefixComplexityNat C0 σ U : ℝ) ≤
        (oraclePrefixComplexityNat B σ U : ℝ) + (cSim : ℝ) := by
    exact_mod_cast hSimNat
  have hRecoverC :
      (oraclePrefixComplexityNat C0 σ U : ℝ) ≤
        (cAdvice + 4) * L + cAdvice + |cRefine| + (cSim : ℝ) := by
    linarith only [hRecoverB, hSimReal]
  have hCoeff : cAdvice + 4 ≤ R := by
    dsimp [R]
    linarith only [hRefineNonneg, hSimNonneg]
  have hConstB : cAdvice + |cRefine| ≤ R := by
    dsimp [R]
    linarith only [hSimNonneg]
  have hConstC :
      cAdvice + |cRefine| + (cSim : ℝ) ≤ R := by
    dsimp [R]
    linarith only
  have hResultB :
      (oraclePrefixComplexityNat B σ U : ℝ) ≤ R * L + R := by
    calc
      (oraclePrefixComplexityNat B σ U : ℝ) ≤
          (cAdvice + 4) * L + cAdvice + |cRefine| := hRecoverB
      _ ≤ R * L + R := by
        have hProduct := mul_le_mul_of_nonneg_right hCoeff hL
        linarith only [hProduct, hConstB]
  have hResultC :
      (oraclePrefixComplexityNat C0 σ U : ℝ) ≤ R * L + R := by
    calc
      (oraclePrefixComplexityNat C0 σ U : ℝ) ≤
          (cAdvice + 4) * L + cAdvice + |cRefine| + (cSim : ℝ) :=
        hRecoverC
      _ ≤ R * L + R := by
        have hProduct := mul_le_mul_of_nonneg_right hCoeff hL
        linarith only [hProduct, hConstC]
  exact ⟨hResultB, hResultC⟩

private theorem retention_oracle_linear_bounds
    (n : ℕ) (hn : 0 < n) (A B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 ≤ R)
    (hRecover :
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        (oraclePrefixComplexityNat A
          (advisedCapAdvice n hn B z η r)
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) ≤
            R * Real.logb 2 ((r : ℝ) + 2) + R) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        (oracleComplexity A
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) + 1 ≤
            M * ((r : ℝ) + 2) ∧
        (oracleComplexity A
          (advisedCapAdvice n hn B z η r) : ℝ) + 1 ≤
            M * ((r : ℝ) + 2) := by
  obtain ⟨M₀, hM₀, hLinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A z
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cProj, hProj⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  let M : ℝ := M₀ + 2 * R + |cChain| + (cProj : ℝ) + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro η hη r
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let σ := advisedCapAdvice n hn B z η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hX : 1 ≤ (r : ℝ) + 2 := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hLle : L ≤ (r : ℝ) + 2 :=
    retention_logb_two_le_precision r
  have hU₀ :
      (oracleComplexity A U : ℝ) + 1 ≤ M₀ * ((r : ℝ) + 2) := by
    simpa only [U, oracleComplexity] using hLinear ([] : BitString) r
  have hM₀le : M₀ ≤ M := by
    have hProj0 : (0 : ℝ) ≤ (cProj : ℝ) := Nat.cast_nonneg cProj
    have hChain0 : (0 : ℝ) ≤ |cChain| := abs_nonneg _
    dsimp [M]
    linarith only [hR, hProj0, hChain0]
  have hU :
      (oracleComplexity A U : ℝ) + 1 ≤ M * ((r : ℝ) + 2) :=
    hU₀.trans
      (mul_le_mul_of_nonneg_right hM₀le (by positivity))
  have hRec := hRecover η hη r
  have hPair := (hChain U σ).1
  have hProjNat :
      oracleComplexity A σ ≤
        oracleComplexity A (pairCode U σ) + cProj := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hProj (pairCode U σ) ([] : BitString)
  have hProjReal :
      (oracleComplexity A σ : ℝ) ≤
        (oracleComplexity A (pairCode U σ) : ℝ) + (cProj : ℝ) := by
    exact_mod_cast hProjNat
  have hSigmaRaw :
      (oracleComplexity A σ : ℝ) + 1 ≤
        (oracleComplexity A U : ℝ) +
          R * L + R + cChain + (cProj : ℝ) + 1 := by
    linarith only [hPair, hProjReal, hRec]
  have hRlog :
      R * L ≤ R * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hLle hR
  have hRconst : R ≤ R * ((r : ℝ) + 2) := by
    have hprod := mul_nonneg hR (sub_nonneg.mpr hX)
    nlinarith
  have hOtherNonneg :
      0 ≤ |cChain| + (cProj : ℝ) + 1 := by
    positivity
  have hOther :
      |cChain| + (cProj : ℝ) + 1 ≤
        (|cChain| + (cProj : ℝ) + 1) * ((r : ℝ) + 2) := by
    have hprod := mul_nonneg hOtherNonneg (sub_nonneg.mpr hX)
    nlinarith
  have hFirst :
      R * L + R ≤ 2 * R * ((r : ℝ) + 2) := by
    calc
      R * L + R ≤
          R * ((r : ℝ) + 2) + R * ((r : ℝ) + 2) :=
        add_le_add hRlog hRconst
      _ = 2 * R * ((r : ℝ) + 2) := by ring
  have hTail :
      R * L + R + cChain + (cProj : ℝ) + 1 ≤
        (2 * R + |cChain| + (cProj : ℝ) + 1) *
          ((r : ℝ) + 2) := by
    linarith only [hFirst, hOther, le_abs_self cChain]
  have hUonly :
      (oracleComplexity A U : ℝ) ≤ M₀ * ((r : ℝ) + 2) := by
    linarith only [hU₀]
  have hSigma :
      (oracleComplexity A σ : ℝ) + 1 ≤ M * ((r : ℝ) + 2) := by
    calc
      (oracleComplexity A σ : ℝ) + 1 ≤
          (oracleComplexity A U : ℝ) +
            R * L + R + cChain + (cProj : ℝ) + 1 := hSigmaRaw
      _ ≤ M₀ * ((r : ℝ) + 2) +
            (2 * R + |cChain| + (cProj : ℝ) + 1) *
              ((r : ℝ) + 2) := by
        linarith only [hUonly, hTail]
      _ = M * ((r : ℝ) + 2) := by
        dsimp [M]
        ring
  exact ⟨hU, hSigma⟩

/-- A fixed finite advice condition preserves conditional precision
complexity when the oracle is strengthened, provided the unconditional
precision complexity is not substantially reduced.

The logarithmic loss is uniform in the precision, the advice parameter,
and the single-precision noninterference test. Its constants may depend on
the fixed oracles and the fixed point z, but are selected before η, ε,
and the precision. This is Lutz–Stull, Projection Theorems Using
Effective Dimension, expanded manuscript Lemma 3.5 (MFCS Lemma 11
and Theorem 12), in finite-advice form. No tail hypothesis is used. -/
theorem advisedCap_retention_at
    (n : ℕ) (hn : 0 < n)
    (B C0 : Set ℕ)
    (hBC : charOracle B ≤ᵀ charOracle C0)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η ε : ℝ), 0 ≤ η →
        ∀ r : ℕ,
          ((precisionComplexityNat (euclideanPresentation n) B z
              (dyadicRadius r) : ℝ) - ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation n) C0 z
              (dyadicRadius r) : ℝ)) →
            (advisedPrecisionComplexityNat n C0 z r
              (advisedCapAdvice n hn B z η r) : ℝ) ≥
            (advisedPrecisionComplexityNat n B z r
              (advisedCapAdvice n hn B z η r) : ℝ) -
              ε * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C := by
  obtain ⟨R, hR, hRecoverGrid⟩ :=
    retention_advice_grid_recoverable n hn B C0 hBC z
  have hRecoverB :
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        (oraclePrefixComplexityNat B
          (advisedCapAdvice n hn B z η r)
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) ≤
            R * Real.logb 2 ((r : ℝ) + 2) + R := by
    intro η hη r
    exact (hRecoverGrid η hη r).1
  have hRecoverC :
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        (oraclePrefixComplexityNat C0
          (advisedCapAdvice n hn B z η r)
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) ≤
            R * Real.logb 2 ((r : ℝ) + 2) + R := by
    intro η hη r
    exact (hRecoverGrid η hη r).2
  obtain ⟨M_B, hM_B, hLinearB⟩ :=
    retention_oracle_linear_bounds n hn B B z R hR hRecoverB
  obtain ⟨M_C, hM_C, hLinearC⟩ :=
    retention_oracle_linear_bounds n hn C0 B z R hR hRecoverC
  obtain ⟨cSymB, hcSymB, hSymB⟩ := retention_string_symmetry B
  obtain ⟨cSymC, hcSymC, hSymC⟩ := retention_string_symmetry C0
  obtain ⟨cSim, hSim⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional B C0 hBC
  obtain ⟨cGridB, hGridB⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn B
  obtain ⟨cGridC, hGridC⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn C0
  obtain ⟨cPointB, hPointB⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv B n
  obtain ⟨cPointC, hPointC⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv C0 n
  let C : ℝ :=
    (R + 12 + |cGridB| + |cGridC|) +
      (|cPointB| + |cPointC| + (cSim : ℝ) +
        2 * |Real.logb 2 M_C| + cSymC + R +
        2 * |Real.logb 2 M_B| + cSymB +
        |cGridB| + |cGridC|) + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCoeff :
      R + 12 + |cGridB| + |cGridC| ≤ C := by
    have hSim0 : (0 : ℝ) ≤ (cSim : ℝ) := Nat.cast_nonneg cSim
    have hRest0 : (0 : ℝ) ≤
        |cPointB| + |cPointC| + (cSim : ℝ) +
          2 * |Real.logb 2 M_C| + cSymC + R +
          2 * |Real.logb 2 M_B| + cSymB +
          |cGridB| + |cGridC| := by
      linarith only [hSim0, hcSymB, hcSymC, hR,
        abs_nonneg cPointB, abs_nonneg cPointC,
        abs_nonneg (Real.logb 2 M_C), abs_nonneg (Real.logb 2 M_B),
        abs_nonneg cGridB, abs_nonneg cGridC]
    dsimp [C]
    linarith only [hRest0]
  have hConst :
      |cPointB| + |cPointC| + (cSim : ℝ) +
        2 * |Real.logb 2 M_C| + cSymC + R +
        2 * |Real.logb 2 M_B| + cSymB +
        |cGridB| + |cGridC| ≤ C := by
    have hFirst0 : (0 : ℝ) ≤
        R + 12 + |cGridB| + |cGridC| := by
      linarith only [hR, abs_nonneg cGridB, abs_nonneg cGridC]
    dsimp [C]
    linarith only [hFirst0]
  refine ⟨C, hC, ?_⟩
  intro η ε hη r hNoninterferenceR
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let σ := advisedCapAdvice n hn B z η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := retention_logb_two_nonneg r
  have hRecover := hRecoverGrid η hη r
  have hLinearBr := hLinearB η hη r
  have hLinearCr := hLinearC η hη r
  have hLogUC :
      Real.logb 2 ((oracleComplexity C0 U : ℝ) + 1) ≤
        L + |Real.logb 2 M_C| := by
    have hKU :
        (oracleComplexity C0 U : ℝ) + 1 ≤
          M_C * ((r : ℝ) + 2) := by
      simpa only [U] using hLinearCr.1
    have hmono := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hKU
    rw [Real.logb_mul (ne_of_gt hM_C)
      (show (r : ℝ) + 2 ≠ 0 by positivity)] at hmono
    have hmonoL :
        Real.logb 2 ((oracleComplexity C0 U : ℝ) + 1) ≤
          Real.logb 2 M_C + L := by
      simpa only [L] using hmono
    linarith only [hmonoL, le_abs_self (Real.logb 2 M_C)]
  have hLogSigmaB :
      Real.logb 2 ((oracleComplexity B σ : ℝ) + 1) ≤
        L + |Real.logb 2 M_B| := by
    have hKσ :
        (oracleComplexity B σ : ℝ) + 1 ≤
          M_B * ((r : ℝ) + 2) := by
      simpa only [σ] using hLinearBr.2
    have hmono := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hKσ
    rw [Real.logb_mul (ne_of_gt hM_B)
      (show (r : ℝ) + 2 ≠ 0 by positivity)] at hmono
    have hmonoL :
        Real.logb 2 ((oracleComplexity B σ : ℝ) + 1) ≤
          Real.logb 2 M_B + L := by
      simpa only [L] using hmono
    linarith only [hmonoL, le_abs_self (Real.logb 2 M_B)]
  have hSymBResult := hSymB U σ (R * L + R) hRecover.1
  have hSymCResult := hSymC U σ (R * L + R) hRecover.2
  have hPointBUpper :
      (oracleComplexity B U : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B z
          (dyadicRadius r) : ℝ) + 4 * L + cPointB := by
    simpa only [U, L] using (hPointB z r).2
  have hPointCLower :
      (precisionComplexityNat (euclideanPresentation n) C0 z
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity C0 U : ℝ) + 4 * L + cPointC := by
    simpa only [U, L] using (hPointC z r).1
  have hGridDiff :
      (oracleComplexity B U : ℝ) - ε * (r : ℝ) -
          8 * L - |cPointB| - |cPointC| ≤
        (oracleComplexity C0 U : ℝ) := by
    linarith only [hNoninterferenceR, hPointBUpper, hPointCLower,
      le_abs_self cPointB, le_abs_self cPointC]
  have hSimSigmaNat :
      oracleComplexity C0 σ ≤ oracleComplexity B σ + cSim := by
    simpa only [oracleComplexity] using hSim σ ([] : BitString)
  have hSimSigma :
      (oracleComplexity C0 σ : ℝ) ≤
        (oracleComplexity B σ : ℝ) + (cSim : ℝ) := by
    exact_mod_cast hSimSigmaNat
  have hString :
      (oraclePrefixComplexityNat C0 U σ : ℝ) ≥
        (oraclePrefixComplexityNat B U σ : ℝ) -
          ε * (r : ℝ) - (R + 12) * L -
            (|cPointB| + |cPointC| + (cSim : ℝ) +
              2 * |Real.logb 2 M_C| + cSymC + R +
              2 * |Real.logb 2 M_B| + cSymB) := by
    linarith only [hSymCResult.1, hSymBResult.2, hGridDiff,
      hSimSigma, hLogUC, hLogSigmaB]
  have hGridBUpper :
      (advisedPrecisionComplexityNat n B z r σ : ℝ) ≤
        (oraclePrefixComplexityNat B U σ : ℝ) +
          cGridB * L + cGridB := by
    simpa only [σ, U, L] using (hGridB σ z r).1
  have hGridCLower :
      (oraclePrefixComplexityNat C0 U σ : ℝ) ≤
        (advisedPrecisionComplexityNat n C0 z r σ : ℝ) +
          cGridC * L + cGridC := by
    simpa only [σ, U, L] using (hGridC σ z r).2
  have hGridBSlack :
      cGridB * L + cGridB ≤ |cGridB| * L + |cGridB| :=
    add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self cGridB) hL)
      (le_abs_self cGridB)
  have hGridCSlack :
      cGridC * L + cGridC ≤ |cGridC| * L + |cGridC| :=
    add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self cGridC) hL)
      (le_abs_self cGridC)
  have hAdvisedRetention :
      (advisedPrecisionComplexityNat n C0 z r σ : ℝ) ≥
        (advisedPrecisionComplexityNat n B z r σ : ℝ) -
          ε * (r : ℝ) -
            (R + 12 + |cGridB| + |cGridC|) * L -
            (|cPointB| + |cPointC| + (cSim : ℝ) +
              2 * |Real.logb 2 M_C| + cSymC + R +
              2 * |Real.logb 2 M_B| + cSymB +
              |cGridB| + |cGridC|) := by
    linarith only [hString, hGridBUpper, hGridCLower,
      hGridBSlack, hGridCSlack]
  have hError :
      (R + 12 + |cGridB| + |cGridC|) * L +
        (|cPointB| + |cPointC| + (cSim : ℝ) +
          2 * |Real.logb 2 M_C| + cSymC + R +
          2 * |Real.logb 2 M_B| + cSymB +
          |cGridB| + |cGridC|) ≤ C * L + C :=
    add_le_add
      (mul_le_mul_of_nonneg_right hCoeff hL) hConst
  have hRetained :
      (advisedPrecisionComplexityNat n C0 z r σ : ℝ) ≥
        (advisedPrecisionComplexityNat n B z r σ : ℝ) -
          ε * (r : ℝ) - C * L - C := by
    linarith only [hAdvisedRetention, hError]
  simpa only [σ, L] using hRetained

/-- Tail noninterference yields cap retention at every precision on that tail.
Lutz–Stull, Projection Theorems Using Effective Dimension, expanded Lemma 3.5
(MFCS Theorem 12). This is the eventual form used by existing consumers. -/
theorem advisedCap_retention
    (n : ℕ) (hn : 0 < n)
    (B C0 : Set ℕ)
    (hBC : charOracle B ≤ᵀ charOracle C0)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η ε : ℝ), 0 ≤ η →
        ∀ r₀ : ℕ,
          (∀ r : ℕ, r₀ ≤ r →
            (precisionComplexityNat (euclideanPresentation n) B z
              (dyadicRadius r) : ℝ) - ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation n) C0 z
              (dyadicRadius r) : ℝ)) →
          ∀ r : ℕ, r₀ ≤ r →
            (advisedPrecisionComplexityNat n C0 z r
              (advisedCapAdvice n hn B z η r) : ℝ) ≥
            (advisedPrecisionComplexityNat n B z r
              (advisedCapAdvice n hn B z η r) : ℝ) -
              ε * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C := by
  obtain ⟨C, hC, hAt⟩ := advisedCap_retention_at n hn B C0 hBC z
  exact ⟨C, hC, fun η ε hη r₀ hNoninterference r hr₀ =>
    hAt η ε hη r (hNoninterference r hr₀)⟩

end Kolmogorov.PointToSet
