/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionInformation
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stull, pinned distance sets, Lemma 4

D. M. Stull, *Pinned distance sets using effective dimension*
(arXiv:2207.12501v2), Lemma 4: if `K^x_r(z) ≥ K_r(z) - O(log r)` then for
all `s ≤ r`

* (i) `K^x_s(z) ≥ K_s(z) - O(log r)`;
* (ii) `K_{s,r}(x | z) ≥ K_s(x) - O(log r)`.

The point `x ∈ ℝ^m` and the point `z ∈ ℝ^n` have arbitrary dimensions.
The base complexity is unrelativized (oracle `∅`) and `K^x` is relative to
`pointOracle x`.

The proof generalizes the planar symmetry argument of
`conditionalPrecisionComplexityNat_pointOracle_symmetry` to `Fin m` and
`Fin n`, and combines the two halves of the self two-scale chain rule
with oracle monotonicity of conditional precision complexity.

References: Stull (2022), Lemmas 3 and 4; Lutz–Lutz (2018), Theorem 3;
Lutz–Stull (2020), Lemma 2.6(ii).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem stullLemma4Log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem stullLemma4Log_one_le (r : ℕ) :
    1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
  norm_num

private theorem stullLemma4Log_mono (u r : ℕ) (hur : u ≤ r) :
    Real.logb 2 ((u : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hle : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hur
  linarith only [hle]

private theorem stullLemma4Log_succ (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem stullLemma4_emptyCharOracle_turingReducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
    funext k
    simp [charOracle]
  rw [h]
  exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn

/-! ## Mixed-precision symmetry with the point oracle in general dimensions -/

/-- General-dimension version of
`conditionalPrecisionComplexityNat_mixed_grid_lower`: at output precision
`u ≤ r` and condition precision `r`, the conditional complexity of the two
grid codes is bounded by the conditional precision complexity plus a
logarithmic term. Lutz–Lutz (2018), Theorem 3. -/
theorem conditionalPrecisionComplexityNat_mixed_grid_lower_general
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (B : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n))
        (u r : ℕ), u ≤ r →
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode m (realDyadicGrid e u))
          (rationalEuclideanVectorCode n (realDyadicGrid z r)) : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨a, ha⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv m n hm hn B
  obtain ⟨b, hb⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      m n hm hn B
  have hPairComputable :
      Computable (fun w : BitString => pairCode w ([] : BitString)) := by
    have hid : Computable (fun w : BitString => w) := Computable.id
    have hempty :
        Computable (fun _ : BitString => ([] : BitString)) :=
      Computable.const []
    have h := pairCode_computable.comp (hid.pair hempty)
    exact h
  obtain ⟨d, hd⟩ :=
    oracle_condition_map_le B
      (fun w : BitString => pairCode w ([] : BitString))
      hPairComputable
  let D : ℝ := |a| + (b : ℝ) + (d : ℝ) + 1
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith only [abs_nonneg a, hb0, hd0]
  refine ⟨D, hD, ?_⟩
  intro e z u r hur
  let U : BitString :=
    rationalEuclideanVectorCode m (realDyadicGrid e u)
  let V : BitString :=
    rationalEuclideanVectorCode n (realDyadicGrid z r)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := stullLemma4Log_nonneg r
  have hGrid :
      (oraclePrefixComplexityNat B U
        (pairCode V ([] : BitString)) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn B e z u r [] : ℝ) + a * L + a := by
    simpa only [U, V, L, Nat.max_eq_right hur] using
      (ha ([] : BitString) e z u r).2
  have hAdvised :
      (advisedConditionalPrecisionComplexityNat
          m n hm hn B e z u r [] : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
          (b : ℝ) := by
    exact_mod_cast hb ([] : BitString) e z u r
  have hPair :
      (oraclePrefixComplexityNat B U V : ℝ) ≤
        (oraclePrefixComplexityNat B U
          (pairCode V ([] : BitString)) : ℝ) + (d : ℝ) := by
    exact_mod_cast hd U V
  have hCoefficient : a ≤ D := by
    dsimp [D]
    linarith only [le_abs_self a, hb0, hd0]
  have hConstant : a + (b : ℝ) + (d : ℝ) ≤ D := by
    dsimp [D]
    linarith only [le_abs_self a]
  have hError :
      a * L + (a + (b : ℝ) + (d : ℝ)) ≤ D * L + D :=
    add_le_add (mul_le_mul_of_nonneg_right hCoefficient hL) hConstant
  change
    (oraclePrefixComplexityNat B U V : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
        D * L + D
  linarith only [hGrid, hAdvised, hPair, hError]

private theorem stullLemma4_oracleComplexity_le_conditional_oracle
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ d : ℝ, ∀ U V : BitString,
      (oracleComplexity C V : ℝ) ≤
        (oraclePrefixComplexityNat B V U : ℝ) +
          (oracleComplexity C U : ℝ) + d := by
  obtain ⟨cSim, hSim⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional B C hBC
  obtain ⟨cProj, hProj⟩ :=
    oracle_output_map_le C decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative C
  refine ⟨(cSim : ℝ) + (cProj : ℝ) + cChain, ?_⟩
  intro U V
  have hProjNat :
      oracleComplexity C V ≤
        oracleComplexity C (pairCode U V) + cProj := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hProj (pairCode U V) []
  have hProjReal :
      (oracleComplexity C V : ℝ) ≤
        (oracleComplexity C (pairCode U V) : ℝ) + (cProj : ℝ) := by
    exact_mod_cast hProjNat
  have hSimReal :
      (oraclePrefixComplexityNat C V U : ℝ) ≤
        (oraclePrefixComplexityNat B V U : ℝ) + (cSim : ℝ) := by
    exact_mod_cast hSim V U
  have hChainReal := (hChain U V).1
  linarith only [hProjReal, hSimReal, hChainReal]

/-- An oracle that computes the exact point `e ∈ ℝ^m` describes the
grid code of `e` at precision `u` in `O(log u)` bits.
General-dimension version of the planar helper in
`DirectionInformation`. -/
private theorem stullLemma4_pointGrid_complexity_pointOracle
    {m : ℕ} (C : Set ℕ) (e : EuclideanSpace ℝ (Fin m))
    (hPoint : charOracle (pointOracle e) ≤ᵀ charOracle C) :
    ∃ d : ℝ, ∀ u : ℕ,
      (oracleComplexity C
        (rationalEuclideanVectorCode m (realDyadicGrid e u)) : ℝ) ≤
          6 * Real.logb 2 ((u : ℝ) + 2) + d := by
  obtain ⟨cIndex, hIndex⟩ :=
    euclideanPointIndex_complexity_log e
  obtain ⟨cMono, hMono⟩ :=
    oracle_monotonicity (pointOracle e) C hPoint
  obtain ⟨cCanon, hCanon⟩ :=
    oracle_euclideanCanonicalIndex_cost C m
  obtain ⟨cNear, hNear⟩ :=
    oracle_advice_cost C
      (rationalConditionalNearbyCode m)
      (rationalConditionalNearbyCode_computable m)
      (nearbyAdviceBound m)
  refine ⟨cIndex + (cMono : ℝ) + (cCanon : ℝ) + cNear, ?_⟩
  intro u
  let j : ℕ := euclideanPointIndex e u
  let p : Fin m → ℚ :=
    (@Encodable.decode (Fin m → ℚ)
      (@Primcodable.toEncodable _ _) j).getD 0
  have hp : rationalEuclideanPoint p ∈
      Metric.ball e (dyadicRadius u) := by
    apply Metric.mem_ball.mpr
    simpa only [j, p, euclideanPresentation_center_rationalVector] using
      (euclideanPointIndex_spec e u)
  obtain ⟨a, ha, hNearbyCode⟩ :=
    rationalConditionalNearbyCode_exists e p u hp
  have hNearby := hNear (rationalEuclideanVectorCode m p) u a ha
  rw [hNearbyCode] at hNearby
  have hCode :
      rationalEuclideanVectorCode m p =
        natBits (euclideanCanonicalIndex m j) := rfl
  have hCanonical :
      (oracleComplexity C (rationalEuclideanVectorCode m p) : ℝ) ≤
        (oracleNatComplexity C j : ℝ) + (cCanon : ℝ) := by
    rw [hCode]
    exact_mod_cast hCanon j
  have hOracle :
      (oracleNatComplexity C j : ℝ) ≤
        (oracleNatComplexity (pointOracle e) j : ℝ) +
          (cMono : ℝ) := by
    exact_mod_cast hMono (natBits j)
  have hIndexCost :
      (oracleNatComplexity (pointOracle e) j : ℝ) ≤
        2 * Real.logb 2 ((u : ℝ) + 1) + cIndex := hIndex u
  have hLog := stullLemma4Log_succ u
  change
    (oracleComplexity C
      (rationalEuclideanVectorCode m (realDyadicGrid e u)) : ℝ) ≤
      6 * Real.logb 2 ((u : ℝ) + 2) +
        (cIndex + (cMono : ℝ) + (cCanon : ℝ) + cNear)
  linarith only [hNearby, hCanonical, hOracle, hIndexCost, hLog]

private def stullLemma4PairSwap (w : BitString) : BitString :=
  pairCode (decodeSecond w) (decodeFirst w)

private theorem stullLemma4PairSwap_computable :
    Computable stullLemma4PairSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

private theorem stullLemma4PairSwap_pair (U V : BitString) :
    stullLemma4PairSwap (pairCode U V) = pairCode V U := by
  simp [stullLemma4PairSwap, decodeFirst_pairCode, decodeSecond_pairCode]

private theorem stullLemma4_string_symmetry_with_oracle
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ d : ℝ, ∀ U V : BitString,
      (oracleComplexity B U : ℝ) +
          (oracleComplexity C V : ℝ) ≤
        (oracleComplexity B V : ℝ) +
          (oraclePrefixComplexityNat B U V : ℝ) +
          (oracleComplexity C U : ℝ) +
          2 * Real.logb 2 ((oracleComplexity B U : ℝ) + 1) + d := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative B
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_output_map_le B stullLemma4PairSwap
      stullLemma4PairSwap_computable
  obtain ⟨cTransfer, hTransfer⟩ :=
    stullLemma4_oracleComplexity_le_conditional_oracle B C hBC
  refine ⟨2 * cChain + (cSwap : ℝ) + cTransfer, ?_⟩
  intro U V
  have hSwapNat :
      oracleComplexity B (pairCode U V) ≤
        oracleComplexity B (pairCode V U) + cSwap := by
    simpa only [oracleComplexity, stullLemma4PairSwap_pair] using
      hSwap (pairCode V U) []
  have hSwapReal :
      (oracleComplexity B (pairCode U V) : ℝ) ≤
        (oracleComplexity B (pairCode V U) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapNat
  have hChainLower := (hChain U V).2
  have hChainUpper := (hChain V U).1
  have hOracle := hTransfer U V
  linarith only [hSwapReal, hChainLower, hChainUpper, hOracle]

/-- Relativized mixed-precision symmetry of information with the point
oracle, in general positive dimensions (Stull, Lemma 3; Lutz–Lutz 2018,
Theorem 3). If `C` computes `B` and the exact point oracle of
`e ∈ ℝ^m`, then for `z ∈ ℝ^n` and `u ≤ r`,
`K^B_u(e) + K^C_r(z) ≤ K^B_r(z) + K^B_{u,r}(e | z) + D log(r+2) + D`.
This is `conditionalPrecisionComplexityNat_pointOracle_symmetry` with
`Fin 2` replaced by `Fin m` and `Fin n`. -/
theorem conditionalPrecisionComplexityNat_pointOracle_symmetry_general
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (B C : Set ℕ)
    (hBC : charOracle B ≤ᵀ charOracle C)
    (e : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n))
    (hPoint : charOracle (pointOracle e) ≤ᵀ charOracle C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (u r : ℕ), u ≤ r →
        (precisionComplexityNat (euclideanPresentation m) B e
          (dyadicRadius u) : ℝ) +
          (precisionComplexityNat (euclideanPresentation n) C z
            (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B z
          (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨cBm, hGridBm⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv B m
  obtain ⟨cBn, hGridBn⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv B n
  obtain ⟨cC, hGridC⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv C n
  obtain ⟨cMixed, hMixedNonneg, hMixed⟩ :=
    conditionalPrecisionComplexityNat_mixed_grid_lower_general m n hm hn B
  obtain ⟨cPoint, hPointGrid⟩ :=
    stullLemma4_pointGrid_complexity_pointOracle C e hPoint
  obtain ⟨cString, hString⟩ :=
    stullLemma4_string_symmetry_with_oracle B C hBC
  obtain ⟨M, hM, hLinear⟩ :=
    advisedGridCode_complexity_linear_at_point m hm B e
  let D : ℝ :=
    25 + |cBm| + |cBn| + |cC| + cMixed + |cPoint| + |cString| +
      |2 * Real.logb 2 M|
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith only [hMixedNonneg, abs_nonneg cBm, abs_nonneg cBn,
      abs_nonneg cC, abs_nonneg cPoint, abs_nonneg cString,
      abs_nonneg (2 * Real.logb 2 M)]
  refine ⟨D, hD, ?_⟩
  intro u r hur
  let U : BitString :=
    rationalEuclideanVectorCode m (realDyadicGrid e u)
  let V : BitString :=
    rationalEuclideanVectorCode n (realDyadicGrid z r)
  let Lu : ℝ := Real.logb 2 ((u : ℝ) + 2)
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hLog : Lu ≤ Lr := stullLemma4Log_mono u r hur
  have hLr : 0 ≤ Lr := stullLemma4Log_nonneg r
  have hTwelve : 12 * Lu ≤ 12 * Lr := by
    linarith only [hLog]
  have hBaseOutput :
      (precisionComplexityNat (euclideanPresentation m) B e
        (dyadicRadius u) : ℝ) ≤
        (oracleComplexity B U : ℝ) + 4 * Lu + cBm := by
    simpa only [U, Lu] using (hGridBm e u).1
  have hOracleCondition :
      (precisionComplexityNat (euclideanPresentation n) C z
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity C V : ℝ) + 4 * Lr + cC := by
    simpa only [V, Lr] using (hGridC z r).1
  have hBaseCondition :
      (oracleComplexity B V : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B z
          (dyadicRadius r) : ℝ) + 4 * Lr + cBn := by
    simpa only [V, Lr] using (hGridBn z r).2
  have hMixedCode :
      (oraclePrefixComplexityNat B U V : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
          cMixed * Lr + cMixed := by
    simpa only [U, V, Lr] using hMixed e z u r hur
  have hOracleOutput :
      (oracleComplexity C U : ℝ) ≤ 6 * Lu + cPoint := by
    simpa only [U, Lu] using hPointGrid u
  have hStringBound := hString U V
  have hLinearCode :
      (oracleComplexity B U : ℝ) + 1 ≤
        M * ((u : ℝ) + 2) := by
    simpa only [U, oracleComplexity] using
      (hLinear ([] : BitString) u)
  have hChainLog :
      2 * Real.logb 2 ((oracleComplexity B U : ℝ) + 1) ≤
        2 * Lu + 2 * Real.logb 2 M := by
    simpa only [U, Lu] using
      (oracle_coarseGrid_complexity_log_of_linear_bound
        B m M hM e u (by simpa only [U] using hLinearCode))
  have hCombined :
      (precisionComplexityNat (euclideanPresentation m) B e
        (dyadicRadius u) : ℝ) +
        (precisionComplexityNat (euclideanPresentation n) C z
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B z
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
        (20 + cMixed) * Lr +
        (cBm + cBn + cC + cMixed + cPoint + cString +
          2 * Real.logb 2 M) := by
    linarith only [hBaseOutput, hOracleCondition, hBaseCondition,
      hMixedCode, hOracleOutput, hStringBound, hChainLog, hTwelve]
  have hCoefficient : 20 + cMixed ≤ D := by
    dsimp [D]
    linarith only [abs_nonneg cBm, abs_nonneg cBn, abs_nonneg cC,
      abs_nonneg cPoint, abs_nonneg cString,
      abs_nonneg (2 * Real.logb 2 M)]
  have hConstant :
      cBm + cBn + cC + cMixed + cPoint + cString +
        2 * Real.logb 2 M ≤ D := by
    dsimp [D]
    linarith only [le_abs_self cBm, le_abs_self cBn, le_abs_self cC,
      le_abs_self cPoint, le_abs_self cString,
      le_abs_self (2 * Real.logb 2 M)]
  have hError :
      (20 + cMixed) * Lr +
        (cBm + cBn + cC + cMixed + cPoint + cString +
          2 * Real.logb 2 M) ≤ D * Lr + D :=
    add_le_add (mul_le_mul_of_nonneg_right hCoefficient hLr)
      hConstant
  change
    (precisionComplexityNat (euclideanPresentation m) B e
      (dyadicRadius u) : ℝ) +
      (precisionComplexityNat (euclideanPresentation n) C z
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) B z
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat m n hm hn B e z u r : ℝ) +
      D * Lr + D
  linarith only [hCombined, hError]

/-! ## Lower half of the self two-scale chain rule, plain quantities -/

/-- Lower self-information inequality (Lutz–Stull 2020, Lemma 2.6(ii);
Stull, Lemma 3(ii)) for plain precision complexity in dimension `n ≥ 1`:
`K^A_s(z) + K^A_{r,s}(z | z) ≤ K^A_r(z) + C log(r+2) + C` for `s ≤ r`.
Obtained from the advised version with empty advice. -/
theorem precisionComplexity_coarse_add_selfConditional_le
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r s : ℕ), s ≤ r →
        (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius s) : ℝ) +
          (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A n
  obtain ⟨cAdvice, hAdvice⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cCondition, hCondition⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv n n hn hn A
  obtain ⟨cSymmetry, hSymmetry⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity n hn A z
  obtain ⟨cTwoScale, hTwoScale⟩ :=
    conditionalPrecisionComplexityNat_gridCode_twoScales n hn A
  have hPairComputable :
      Computable (fun w : BitString => pairCode w ([] : BitString)) := by
    have hId : Computable (fun w : BitString => w) := Computable.id
    have h := pairCode_computable.comp
      (hId.pair (Computable.const ([] : BitString)))
    exact h.of_eq (fun _ => rfl)
  obtain ⟨cConditionMap, hConditionMap⟩ :=
    oracle_condition_map_le A
      (fun w : BitString => pairCode w ([] : BitString))
      hPairComputable
  have hConditionMapNonneg : (0 : ℝ) ≤ (cConditionMap : ℝ) :=
    Nat.cast_nonneg _
  let C : ℝ :=
    24 + 2 * |cGrid| + 3 * |cAdvice| +
      |cCondition| + |cSymmetry| + |cTwoScale| +
      (cConditionMap : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b a hab
  let Ga := rationalEuclideanVectorCode n (realDyadicGrid z a)
  let Gb := rationalEuclideanVectorCode n (realDyadicGrid z b)
  let La := Real.logb 2 ((a : ℝ) + 2)
  let Lb := Real.logb 2 ((b : ℝ) + 2)
  have hLa : 0 ≤ La := stullLemma4Log_nonneg a
  have hLb : 0 ≤ Lb := stullLemma4Log_nonneg b
  have hLab : La ≤ Lb := stullLemma4Log_mono a b hab
  have hCoarse :
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius a) : ℝ) ≤
        (oracleComplexity A Ga : ℝ) + 4 * La + cGrid := by
    simpa only [Ga, La] using (hGrid z a).1
  have hCoarseAdvice :
      (oracleComplexity A Ga : ℝ) ≤
        (advisedPrecisionComplexityNat n A z a ([] : BitString) : ℝ) +
          cAdvice * La + cAdvice := by
    simpa only [Ga, La, oracleComplexity] using
      (hAdvice ([] : BitString) z a).2
  have hFineAdvice :
      (advisedPrecisionComplexityNat n A z b ([] : BitString) : ℝ) ≤
        (oracleComplexity A Gb : ℝ) + cAdvice * Lb + cAdvice := by
    simpa only [Gb, Lb, oracleComplexity] using
      (hAdvice ([] : BitString) z b).1
  have hFine :
      (oracleComplexity A Gb : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius b) : ℝ) + 4 * Lb + cGrid := by
    simpa only [Gb, Lb] using (hGrid z b).2
  have hOrdinaryCondition :
      (conditionalPrecisionComplexityNat n n hn hn A z z b a : ℝ) ≤
        (oraclePrefixComplexityNat A Gb Ga : ℝ) + 8 * Lb + cTwoScale := by
    simpa only [Ga, Gb, Lb] using (hTwoScale z b a hab).1
  have hPairCondition :
      (oraclePrefixComplexityNat A Gb Ga : ℝ) ≤
        (oraclePrefixComplexityNat A Gb
          (pairCode Ga ([] : BitString)) : ℝ) +
          (cConditionMap : ℝ) := by
    exact_mod_cast hConditionMap Gb Ga
  have hAdvisedCondition :
      (oraclePrefixComplexityNat A Gb
        (pairCode Ga ([] : BitString)) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          n n hn hn A z z b a ([] : BitString) : ℝ) +
          cCondition * Lb + cCondition := by
    simpa only [Ga, Gb, Lb, max_eq_left hab] using
      (hCondition ([] : BitString) z z b a).2
  have hTwoScaleSymmetry :
      (advisedPrecisionComplexityNat n A z a ([] : BitString) : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          n n hn hn A z z b a ([] : BitString) : ℝ) ≤
        (advisedPrecisionComplexityNat n A z b ([] : BitString) : ℝ) +
          cSymmetry * Lb + cSymmetry := by
    simpa only [Lb] using hSymmetry ([] : BitString) b a hab
  have hAdviceA : cAdvice * La ≤ |cAdvice| * Lb :=
    (mul_le_mul_of_nonneg_right (le_abs_self cAdvice) hLa).trans
      (mul_le_mul_of_nonneg_left hLab (abs_nonneg cAdvice))
  have hAdviceB : cAdvice * Lb ≤ |cAdvice| * Lb :=
    mul_le_mul_of_nonneg_right (le_abs_self cAdvice) hLb
  have hConditionB : cCondition * Lb ≤ |cCondition| * Lb :=
    mul_le_mul_of_nonneg_right (le_abs_self cCondition) hLb
  have hSymmetryB : cSymmetry * Lb ≤ |cSymmetry| * Lb :=
    mul_le_mul_of_nonneg_right (le_abs_self cSymmetry) hLb
  have hRaw :
      (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius a) : ℝ) +
        (conditionalPrecisionComplexityNat n n hn hn A z z b a : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius b) : ℝ) +
          (16 + 2 * |cAdvice| + |cCondition| + |cSymmetry|) * Lb +
          (2 * cGrid + 2 * cAdvice + cCondition + cSymmetry +
            cTwoScale + (cConditionMap : ℝ)) := by
    linarith only [hCoarse, hCoarseAdvice, hFineAdvice,
      hFine, hOrdinaryCondition, hPairCondition,
      hAdvisedCondition, hTwoScaleSymmetry, hLab,
      hAdviceA, hAdviceB, hConditionB, hSymmetryB]
  have hCoefficient :
      16 + 2 * |cAdvice| + |cCondition| + |cSymmetry| ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cGrid, abs_nonneg cAdvice,
      abs_nonneg cTwoScale, hConditionMapNonneg]
  have hConstant :
      2 * cGrid + 2 * cAdvice + cCondition + cSymmetry +
        cTwoScale + (cConditionMap : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cGrid, le_abs_self cAdvice,
      abs_nonneg cAdvice, le_abs_self cCondition,
      le_abs_self cSymmetry, le_abs_self cTwoScale]
  have hError :
      (16 + 2 * |cAdvice| + |cCondition| + |cSymmetry|) * Lb +
        (2 * cGrid + 2 * cAdvice + cCondition + cSymmetry +
          cTwoScale + (cConditionMap : ℝ)) ≤ C * Lb + C :=
    add_le_add (mul_le_mul_of_nonneg_right hCoefficient hLb) hConstant
  change _ ≤ _ + C * Lb + C
  linarith only [hRaw, hError]

/-! ## Stull, Lemma 4 -/

/-- In dimension zero the precision complexity of the unique point is
bounded uniformly in the precision. -/
private theorem stullLemma4_precisionComplexity_dim_zero_le (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z : EuclideanSpace ℝ (Fin 0)) (s : ℕ),
      precisionComplexityNat (euclideanPresentation 0) A z
        (dyadicRadius s) ≤ c := by
  refine ⟨oracleNatComplexity A (euclideanCanonicalIndex 0 0), ?_⟩
  intro z s
  apply euclideanPrecisionComplexity_le_canonical A 0 z s 0
  have hEq : (euclideanPresentation 0).ι 0 = z := Subsingleton.elim _ _
  rw [hEq, dist_self]
  exact dyadicRadius_pos s

/-- **Stull, Lemma 4(i)**, in all dimensions `m, n` (including the
degenerate cases `m = 0` and `n = 0`). If
`K^x_r(z) ≥ K_r(z) - a log(r+2)`, then for every `s ≤ r`,
`K^x_s(z) ≥ K_s(z) - b log(r+2)`, where `b` depends only on
`m, n, x, z, a`. -/
theorem stull_pinned_lemma4_i
    (m n : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ a : ℝ, ∃ b : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
          (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
          (dyadicRadius r) : ℝ) - a * Real.logb 2 ((r : ℝ) + 2) →
      ∀ s ≤ r,
        (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
            (dyadicRadius s) : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) := by
  intro a
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    obtain ⟨c, hc⟩ := stullLemma4_precisionComplexity_dim_zero_le
      (∅ : Set ℕ)
    refine ⟨(c : ℝ), ?_⟩
    intro r _ s _
    have hL : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := stullLemma4Log_one_le r
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hbound :
        (precisionComplexityNat (euclideanPresentation 0) (∅ : Set ℕ) z
          (dyadicRadius s) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast hc z s
    have hscaled : (c : ℝ) ≤ (c : ℝ) * Real.logb 2 ((r : ℝ) + 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hc0
    have hnonneg :
        (0 : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 0) (pointOracle x) z
            (dyadicRadius s) : ℝ) := Nat.cast_nonneg _
    linarith only [hbound, hscaled, hnonneg]
  · let X : Set ℕ := pointOracle x
    obtain ⟨c₁, hc₁⟩ := precisionComplexity_le_coarse_add_conditional n hn X
    obtain ⟨c₃, hc₃⟩ := conditionalPrecisionComplexityNat_mono_oracle
      (∅ : Set ℕ) X (stullLemma4_emptyCharOracle_turingReducible X)
    obtain ⟨c₂, hc₂0, hc₂⟩ :=
      precisionComplexity_coarse_add_selfConditional_le n hn (∅ : Set ℕ) z
    refine ⟨|a| + 2 * c₂ + |c₁| + (c₃ : ℝ), ?_⟩
    intro r hHyp s hsr
    let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
    have hL : 1 ≤ L := stullLemma4Log_one_le r
    have hUpper := hc₁ z r s
    have hMono :
        (conditionalPrecisionComplexityNat n n hn hn X z z r s : ℝ) ≤
          (conditionalPrecisionComplexityNat n n hn hn (∅ : Set ℕ)
            z z r s : ℝ) + (c₃ : ℝ) := by
      exact_mod_cast hc₃ n n hn hn r s z z
    have hLower := hc₂ r s hsr
    have hA : a * L ≤ |a| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith only [hL])
    have hC₁ : c₁ ≤ |c₁| * L := by
      have h := mul_le_mul_of_nonneg_left hL (abs_nonneg c₁)
      rw [mul_one] at h
      linarith only [h, le_abs_self c₁]
    have hC₃ : (c₃ : ℝ) ≤ (c₃ : ℝ) * L := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg c₃)
    have hC₂ : c₂ ≤ c₂ * L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hc₂0
    change _ ≥ _ - (|a| + 2 * c₂ + |c₁| + (c₃ : ℝ)) * L
    change _ ≥ _ - a * L at hHyp
    change _ ≤ _ + c₂ * L + c₂ at hLower
    nlinarith only [hHyp, hUpper, hMono, hLower, hA, hC₁, hC₃, hC₂]

/-- **Stull, Lemma 4(ii)**, in positive dimensions `m, n` (the
conditional precision complexity is defined there). If
`K^x_r(z) ≥ K_r(z) - a log(r+2)`, then for every `s ≤ r`,
`K_{s,r}(x | z) ≥ K_s(x) - b log(r+2)`, where `b` depends only on
`m, n, x, z, a`. -/
theorem stull_pinned_lemma4_ii
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ a : ℝ, ∃ b : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
          (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
          (dyadicRadius r) : ℝ) - a * Real.logb 2 ((r : ℝ) + 2) →
      ∀ s ≤ r,
        (conditionalPrecisionComplexityNat m n hm hn (∅ : Set ℕ) x z s r : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation m) (∅ : Set ℕ) x
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) := by
  intro a
  obtain ⟨D, hD, hSym⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_symmetry_general
      m n hm hn (∅ : Set ℕ) (pointOracle x)
      (stullLemma4_emptyCharOracle_turingReducible (pointOracle x))
      x z (TuringReducible.refl _)
  refine ⟨|a| + 2 * D, ?_⟩
  intro r hHyp s hsr
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 1 ≤ L := stullLemma4Log_one_le r
  have hS := hSym s r hsr
  have hA : a * L ≤ |a| * L :=
    mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith only [hL])
  have hDL : D ≤ D * L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hD
  change _ ≥ _ - (|a| + 2 * D) * L
  change _ ≥ _ - a * L at hHyp
  change _ ≤ _ + D * L + D at hS
  nlinarith only [hHyp, hS, hA, hDL]

/-- **Stull, Lemma 4** (both parts, positive dimensions). For fixed
`x ∈ ℝ^m` and `z ∈ ℝ^n` and every hypothesis constant `a` there is a
constant `b` such that whenever `K^x_r(z) ≥ K_r(z) - a log(r+2)`, for all
`s ≤ r`:
(i) `K^x_s(z) ≥ K_s(z) - b log(r+2)`, and
(ii) `K_{s,r}(x | z) ≥ K_s(x) - b log(r+2)`. -/
theorem stull_pinned_lemma4
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ a : ℝ, ∃ b : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
          (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
          (dyadicRadius r) : ℝ) - a * Real.logb 2 ((r : ℝ) + 2) →
      ∀ s ≤ r,
        (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
            (dyadicRadius s) : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) ∧
        (conditionalPrecisionComplexityNat m n hm hn (∅ : Set ℕ) x z s r : ℝ) ≥
          (precisionComplexityNat (euclideanPresentation m) (∅ : Set ℕ) x
            (dyadicRadius s) : ℝ) - b * Real.logb 2 ((r : ℝ) + 2) := by
  intro a
  obtain ⟨b₁, hb₁⟩ := stull_pinned_lemma4_i m n x z a
  obtain ⟨b₂, hb₂⟩ := stull_pinned_lemma4_ii m n hm hn x z a
  refine ⟨max b₁ b₂, ?_⟩
  intro r hHyp s hsr
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := stullLemma4Log_nonneg r
  have h₁ := hb₁ r hHyp s hsr
  have h₂ := hb₂ r hHyp s hsr
  have hm₁ : b₁ * Real.logb 2 ((r : ℝ) + 2) ≤
      max b₁ b₂ * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_max_left b₁ b₂) hL
  have hm₂ : b₂ * Real.logb 2 ((r : ℝ) + 2) ≤
      max b₁ b₂ * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_max_right b₁ b₂) hL
  exact ⟨by linarith only [h₁, hm₁], by linarith only [h₂, hm₂]⟩

end Kolmogorov.PointToSet
