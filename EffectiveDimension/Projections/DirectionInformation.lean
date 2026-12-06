/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CapConsolidation
import EffectiveDimension.Projections.ConditionalOracleSimulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional information in planar projection directions

For the fixed base oracle, mixed-precision information about the
direction is controlled by the complexity of the direction and by
noninterference with the point oracle. A finite cap condition preserves
the resulting information with a logarithmic loss.

The point oracle is used only in the noninterference hypothesis and
in the relativized symmetry argument. The cap advice is always a
condition and is never inserted into a decoding program.

References: Lutz–Stull (2018), Lemma 5(ii) and Theorem 12;
Lutz–Lutz (2018), Theorem 3; Lutz–Stull (2020), Lemma 3.3
and Observation 3.4.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem directionLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem directionLog_mono (u r : ℕ) (hur : u ≤ r) :
    Real.logb 2 ((u : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hle : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hur
  linarith only [hle]

private theorem directionLog_succ (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- At unequal output and condition precisions, the conditional
complexity of the two rational grid codes is bounded by the
maximum-over-conditions conditional precision complexity plus a
logarithmic term. The coefficient is chosen after the fixed oracle
but before the two points and both precisions.
Lutz–Lutz (2018), Theorem 3, mixed-precision grid comparison. -/
theorem conditionalPrecisionComplexityNat_mixed_grid_lower
    (B : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e z : EuclideanSpace ℝ (Fin 2)) (u r : ℕ), u ≤ r →
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid e u))
          (rationalEuclideanVectorCode 2 (realDyadicGrid z r)) : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨a, ha⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) B
  obtain ⟨b, hb⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) B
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
  have hD : 0 ≤ D := by
    dsimp [D]
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith only [abs_nonneg a, hb0, hd0]
  refine ⟨D, hD, ?_⟩
  intro e z u r hur
  let U : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid e u)
  let V : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid z r)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := directionLog_nonneg r
  have hGrid :
      (oraclePrefixComplexityNat B U
        (pairCode V ([] : BitString)) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r [] : ℝ) +
          a * L + a := by
    simpa only [U, V, L, Nat.max_eq_right hur] using
      (ha ([] : BitString) e z u r).2
  have hAdvised :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B e z u r [] : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) +
          (b : ℝ) := by
    exact_mod_cast hb ([] : BitString) e z u r
  have hPair :
      (oraclePrefixComplexityNat B U V : ℝ) ≤
        (oraclePrefixComplexityNat B U
          (pairCode V ([] : BitString)) : ℝ) + (d : ℝ) := by
    exact_mod_cast hd U V
  have hCoefficient : a ≤ D := by
    dsimp [D]
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith only [le_abs_self a, hb0, hd0]
  have hConstant : a + (b : ℝ) + (d : ℝ) ≤ D := by
    dsimp [D]
    linarith only [le_abs_self a]
  have hError :
      a * L + (a + (b : ℝ) + (d : ℝ)) ≤
        D * L + D :=
    add_le_add (mul_le_mul_of_nonneg_right hCoefficient hL)
      hConstant
  change
    (oraclePrefixComplexityNat B U V : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B e z u r : ℝ) +
        D * L + D
  linarith only [hGrid, hAdvised, hPair, hError]

private theorem oracleComplexity_le_conditional_oracle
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

private theorem directionGrid_complexity_pointOracle
    (C : Set ℕ) (e : EuclideanSpace ℝ (Fin 2))
    (hPoint : charOracle (pointOracle e) ≤ᵀ charOracle C) :
    ∃ d : ℝ, ∀ u : ℕ,
      (oracleComplexity C
        (rationalEuclideanVectorCode 2 (realDyadicGrid e u)) : ℝ) ≤
          6 * Real.logb 2 ((u : ℝ) + 2) + d := by
  obtain ⟨cIndex, hIndex⟩ :=
    euclideanPointIndex_complexity_log e
  obtain ⟨cMono, hMono⟩ :=
    oracle_monotonicity (pointOracle e) C hPoint
  obtain ⟨cCanon, hCanon⟩ :=
    oracle_euclideanCanonicalIndex_cost C 2
  obtain ⟨cNear, hNear⟩ :=
    oracle_advice_cost C
      (rationalConditionalNearbyCode 2)
      (rationalConditionalNearbyCode_computable 2)
      (nearbyAdviceBound 2)
  refine ⟨cIndex + (cMono : ℝ) + (cCanon : ℝ) + cNear, ?_⟩
  intro u
  let j : ℕ := euclideanPointIndex e u
  let p : Fin 2 → ℚ :=
    (@Encodable.decode (Fin 2 → ℚ)
      (@Primcodable.toEncodable _ _) j).getD 0
  have hp : rationalEuclideanPoint p ∈
      Metric.ball e (dyadicRadius u) := by
    apply Metric.mem_ball.mpr
    simpa only [j, p, euclideanPresentation_center_rationalVector] using
      (euclideanPointIndex_spec e u)
  obtain ⟨a, ha, hNearbyCode⟩ :=
    rationalConditionalNearbyCode_exists e p u hp
  have hNearby := hNear (rationalEuclideanVectorCode 2 p) u a ha
  rw [hNearbyCode] at hNearby
  have hCode :
      rationalEuclideanVectorCode 2 p =
        natBits (euclideanCanonicalIndex 2 j) := rfl
  have hCanonical :
      (oracleComplexity C (rationalEuclideanVectorCode 2 p) : ℝ) ≤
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
  have hLog := directionLog_succ u
  change
    (oracleComplexity C
      (rationalEuclideanVectorCode 2 (realDyadicGrid e u)) : ℝ) ≤
      6 * Real.logb 2 ((u : ℝ) + 2) +
        (cIndex + (cMono : ℝ) + (cCanon : ℝ) + cNear)
  linarith only [hNearby, hCanonical, hOracle, hIndexCost, hLog]

private def directionPairSwap (w : BitString) : BitString :=
  pairCode (decodeSecond w) (decodeFirst w)

private theorem directionPairSwap_computable :
    Computable directionPairSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

private theorem directionPairSwap_pair (U V : BitString) :
    directionPairSwap (pairCode U V) = pairCode V U := by
  simp [directionPairSwap, decodeFirst_pairCode, decodeSecond_pairCode]

private theorem oracle_string_symmetry_with_oracle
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
    oracle_output_map_le B directionPairSwap directionPairSwap_computable
  obtain ⟨cTransfer, hTransfer⟩ :=
    oracleComplexity_le_conditional_oracle B C hBC
  refine ⟨2 * cChain + (cSwap : ℝ) + cTransfer, ?_⟩
  intro U V
  have hSwapNat :
      oracleComplexity B (pairCode U V) ≤
        oracleComplexity B (pairCode V U) + cSwap := by
    simpa only [oracleComplexity, directionPairSwap_pair] using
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

/-- Relativized finite-precision symmetry of information for a
point and a direction at distinct precisions. If C computes B
and the exact point oracle of e, the B-complexity of e at u plus
the C-complexity of z at r is at most the B-complexity of z at r
plus the mixed B-conditional complexity of e given z and a uniform
logarithmic error. The constant is chosen before u and r.
Lutz–Stull (2018), Lemma 5(ii); Lutz–Lutz (2018), Theorem 3. -/
theorem conditionalPrecisionComplexityNat_pointOracle_symmetry
    (B C : Set ℕ)
    (hBC : charOracle B ≤ᵀ charOracle C)
    (e z : EuclideanSpace ℝ (Fin 2))
    (hPoint : charOracle (pointOracle e) ≤ᵀ charOracle C) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (u r : ℕ), u ≤ r →
        (precisionComplexityNat (euclideanPresentation 2) B e
          (dyadicRadius u) : ℝ) +
          (precisionComplexityNat (euclideanPresentation 2) C z
            (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B z
          (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) B e z u r : ℝ) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨cB, hGridB⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv B 2
  obtain ⟨cC, hGridC⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv C 2
  obtain ⟨cMixed, hMixedNonneg, hMixed⟩ :=
    conditionalPrecisionComplexityNat_mixed_grid_lower B
  obtain ⟨cPoint, hPointGrid⟩ :=
    directionGrid_complexity_pointOracle C e hPoint
  obtain ⟨cString, hString⟩ :=
    oracle_string_symmetry_with_oracle B C hBC
  obtain ⟨M, hM, hLinear⟩ :=
    advisedGridCode_complexity_linear_at_point
      2 (by decide) B e
  let D : ℝ :=
    25 + 2 * |cB| + |cC| + cMixed + |cPoint| + |cString| +
      |2 * Real.logb 2 M|
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith only [hMixedNonneg, abs_nonneg cB, abs_nonneg cC,
      abs_nonneg cPoint, abs_nonneg cString,
      abs_nonneg (2 * Real.logb 2 M)]
  refine ⟨D, hD, ?_⟩
  intro u r hur
  let U : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid e u)
  let V : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid z r)
  let Lu : ℝ := Real.logb 2 ((u : ℝ) + 2)
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hLog : Lu ≤ Lr := directionLog_mono u r hur
  have hLr : 0 ≤ Lr := directionLog_nonneg r
  have hTwelve : 12 * Lu ≤ 12 * Lr := by
    linarith only [hLog]
  have hBaseOutput :
      (precisionComplexityNat (euclideanPresentation 2) B e
        (dyadicRadius u) : ℝ) ≤
        (oracleComplexity B U : ℝ) + 4 * Lu + cB := by
    simpa only [U, Lu] using (hGridB e u).1
  have hOracleCondition :
      (precisionComplexityNat (euclideanPresentation 2) C z
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity C V : ℝ) + 4 * Lr + cC := by
    simpa only [V, Lr] using (hGridC z r).1
  have hBaseCondition :
      (oracleComplexity B V : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B z
          (dyadicRadius r) : ℝ) + 4 * Lr + cB := by
    simpa only [V, Lr] using (hGridB z r).2
  have hMixedCode :
      (oraclePrefixComplexityNat B U V : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) +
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
        B 2 M hM e u (by simpa only [U] using hLinearCode))
  have hCombined :
      (precisionComplexityNat (euclideanPresentation 2) B e
        (dyadicRadius u) : ℝ) +
        (precisionComplexityNat (euclideanPresentation 2) C z
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B z
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) +
        (20 + cMixed) * Lr +
        (2 * cB + cC + cMixed + cPoint + cString +
          2 * Real.logb 2 M) := by
    linarith only [hBaseOutput, hOracleCondition, hBaseCondition,
      hMixedCode, hOracleOutput, hStringBound, hChainLog, hTwelve]
  have hCoefficient : 20 + cMixed ≤ D := by
    dsimp [D]
    linarith only [abs_nonneg cB, abs_nonneg cC,
      abs_nonneg cPoint, abs_nonneg cString,
      abs_nonneg (2 * Real.logb 2 M)]
  have hConstant :
      2 * cB + cC + cMixed + cPoint + cString +
        2 * Real.logb 2 M ≤ D := by
    dsimp [D]
    linarith only [le_abs_self cB, le_abs_self cC,
      le_abs_self cPoint, le_abs_self cString,
      le_abs_self (2 * Real.logb 2 M)]
  have hError :
      (20 + cMixed) * Lr +
        (2 * cB + cC + cMixed + cPoint + cString +
          2 * Real.logb 2 M) ≤ D * Lr + D :=
    add_le_add (mul_le_mul_of_nonneg_right hCoefficient hLr)
      hConstant
  change
    (precisionComplexityNat (euclideanPresentation 2) B e
      (dyadicRadius u) : ℝ) +
      (precisionComplexityNat (euclideanPresentation 2) C z
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B z
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B e z u r : ℝ) +
      D * Lr + D
  linarith only [hCombined, hError]

/-- Under logarithmic near-randomness of the direction relative to B
at every precision and noninterference of B joined with A and the
exact direction oracle at each precision r, the mixed-precision
conditional information in the direction has the lower bound
u - epsilon*r - O(log(r+2)). The coefficient is fixed after B, A,
the two points, and the near-randomness coefficient, before u and r.
Lutz–Stull (2018), Theorem 12 and Lemma 5(ii). -/
theorem planar_direction_information
    (B A : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin 2))
    (ε C_rnd : ℝ)
    (hRandom :
      ∀ u : ℕ,
        (u : ℝ) - C_rnd * Real.logb 2 ((u : ℝ) + 2) - C_rnd ≤
          (precisionComplexityNat (euclideanPresentation 2) B e
            (dyadicRadius u) : ℝ))
    (hNoninterference :
      ∀ r : ℕ,
        (precisionComplexityNat (euclideanPresentation 2) B z
          (dyadicRadius r) : ℝ) - ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin (oracleJoin B A) (pointOracle e)) z
          (dyadicRadius r) : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (r u : ℕ), u ≤ r →
        (u : ℝ) - ε * (r : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) := by
  let C : Set ℕ := oracleJoin (oracleJoin B A) (pointOracle e)
  have hBC : charOracle B ≤ᵀ charOracle C :=
    (oracle_joins B A).trans
      (oracle_joins (oracleJoin B A) (pointOracle e))
  have hPoint : charOracle (pointOracle e) ≤ᵀ charOracle C :=
    oracle_joins_right (oracleJoin B A) (pointOracle e)
  obtain ⟨Cs, hCs, hSymmetry⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_symmetry
      B C hBC e z hPoint
  let D : ℝ := Cs + |C_rnd|
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith only [hCs, abs_nonneg C_rnd]
  refine ⟨D, hD, ?_⟩
  intro r u hur
  let Lu : ℝ := Real.logb 2 ((u : ℝ) + 2)
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hLu : 0 ≤ Lu := directionLog_nonneg u
  have hLuLr : Lu ≤ Lr := directionLog_mono u r hur
  have hFirst :
      C_rnd * Lu ≤ |C_rnd| * Lu :=
    mul_le_mul_of_nonneg_right (le_abs_self C_rnd) hLu
  have hSecond :
      |C_rnd| * Lu ≤ |C_rnd| * Lr :=
    mul_le_mul_of_nonneg_left hLuLr (abs_nonneg C_rnd)
  have hThird : C_rnd ≤ |C_rnd| := le_abs_self C_rnd
  have hRandomCost :
      (u : ℝ) - C_rnd * Lu - C_rnd ≤
        (precisionComplexityNat (euclideanPresentation 2) B e
          (dyadicRadius u) : ℝ) := by
    simpa only [Lu] using hRandom u
  have hInterference :
      (precisionComplexityNat (euclideanPresentation 2) B z
        (dyadicRadius r) : ℝ) - ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) C z
          (dyadicRadius r) : ℝ) := by
    simpa only [C] using hNoninterference r
  have hSym :
      (precisionComplexityNat (euclideanPresentation 2) B e
        (dyadicRadius u) : ℝ) +
        (precisionComplexityNat (euclideanPresentation 2) C z
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B z
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) +
          Cs * Lr + Cs := by
    simpa only [Lr] using hSymmetry u r hur
  change
    (u : ℝ) - ε * (r : ℝ) -
      (Cs + |C_rnd|) * Lr - (Cs + |C_rnd|) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B e z u r : ℝ)
  calc
    (u : ℝ) - ε * (r : ℝ) -
        (Cs + |C_rnd|) * Lr - (Cs + |C_rnd|) =
      ((u : ℝ) - ε * (r : ℝ) - Cs * Lr - Cs) -
        (|C_rnd| * Lr + |C_rnd|) := by ring
    _ ≤ (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B e z u r : ℝ) := by
      linarith only [hRandomCost, hInterference, hSym,
        hFirst, hSecond, hThird]

/-- A mixed-precision lower bound on direction information without
finite advice survives the cap condition at the same condition
precision. The cap is treated exclusively as a condition string.
Lutz–Stull (2020), Lemma 3.3 and Observation 3.4. -/
theorem planar_cap_preserves_direction_information
    (B : Set ℕ)
    (z e : EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η →
        ENNReal.ofReal η <
          (staticPointDimensions (euclideanPresentation 2) B z).1 →
        ∀ (D : ℝ) (R : ℕ),
          (∀ (r : ℕ), R ≤ r →
            ∀ (k : ℕ), k ≤ r →
              (((r - k : ℕ) : ℝ) - ε * (r : ℝ) -
                  D * Real.logb 2 ((r : ℝ) + 2) - D) ≤
                (conditionalPrecisionComplexityNat
                  2 2 (by decide) (by decide)
                  B e z (r - k) r : ℝ)) →
          ∀ (r : ℕ), R ≤ r →
            ∀ (k : ℕ), k ≤ r →
              (((r - k : ℕ) : ℝ) - ε * (r : ℝ) -
                  (D + C) * Real.logb 2 ((r : ℝ) + 2) -
                  (D + C)) ≤
                (advisedConditionalPrecisionComplexityNat
                  2 2 (by decide) (by decide)
                  B e z (r - k) r
                  (advisedCapAdvice 2 (by decide) B z η r) : ℝ) := by
  obtain ⟨C, hC, hJoint⟩ :=
    advisedCapAdvice_joint_bounds
      2 2 (by decide) (by decide) B z
  refine ⟨C, hC, ?_⟩
  intro η hη hηdim D R hRaw r hr k hk
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let X : ℝ := (((r - k : ℕ) : ℝ) - ε * (r : ℝ))
  let P : ℝ :=
    (conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) B e z (r - k) r : ℝ)
  let Q : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      2 2 (by decide) (by decide)
      B e z (r - k) r
      (advisedCapAdvice 2 (by decide) B z η r) : ℝ)
  have hLower : X - D * L - D ≤ P := by
    simpa only [X, L, P] using hRaw r hr k hk
  have hPreserve : P ≤ Q + C * L + C := by
    simpa only [P, Q, L] using
      (hJoint η hη hηdim r).2.2.2.2 e (r - k)
  change X - (D + C) * L - (D + C) ≤ Q
  calc
    X - (D + C) * L - (D + C) =
        (X - D * L - D) - (C * L + C) := by ring
    _ ≤ P - (C * L + C) := by
      linarith only [hLower]
    _ ≤ Q := by
      linarith only [hPreserve]

/-- Under logarithmic near-randomness and precision-wise
noninterference, the finite cap condition preserves the planar
direction lower bound u - epsilon*r - O(log(r+2)). Its coefficient
depends on the fixed oracle and points, not on η, r, u or the
cap condition itself.
Lutz–Stull (2018), Theorem 12 and Lemma 5(ii);
Lutz–Stull (2020), Lemma 3.3 and Observation 3.4. -/
theorem planar_cap_direction_information
    (B A : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin 2))
    (ε C_rnd : ℝ)
    (hRandom :
      ∀ u : ℕ,
        (u : ℝ) - C_rnd * Real.logb 2 ((u : ℝ) + 2) - C_rnd ≤
          (precisionComplexityNat (euclideanPresentation 2) B e
            (dyadicRadius u) : ℝ))
    (hNoninterference :
      ∀ r : ℕ,
        (precisionComplexityNat (euclideanPresentation 2) B z
          (dyadicRadius r) : ℝ) - ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin (oracleJoin B A) (pointOracle e)) z
          (dyadicRadius r) : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (η : ℝ), 0 ≤ η →
        ENNReal.ofReal η <
          (staticPointDimensions (euclideanPresentation 2) B z).1 →
        ∀ (r u : ℕ), u ≤ r →
          (u : ℝ) - ε * (r : ℝ) -
            D * Real.logb 2 ((r : ℝ) + 2) - D ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) B e z u r
            (advisedCapAdvice 2 (by decide) B z η r) : ℝ) := by
  obtain ⟨Cr, hCr, hRaw⟩ :=
    planar_direction_information B A e z ε C_rnd
      hRandom hNoninterference
  obtain ⟨Cc, hCc, hJoint⟩ :=
    advisedCapAdvice_joint_bounds
      2 2 (by decide) (by decide) B z
  refine ⟨Cr + Cc, by linarith only [hCr, hCc], ?_⟩
  intro η hη hηdim r u hur
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let P : ℝ :=
    (conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) B e z u r : ℝ)
  let Q : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) B e z u r
      (advisedCapAdvice 2 (by decide) B z η r) : ℝ)
  have hLower :
      (u : ℝ) - ε * (r : ℝ) - Cr * L - Cr ≤ P := by
    simpa only [P, L] using hRaw r u hur
  have hPreserve : P ≤ Q + Cc * L + Cc := by
    simpa only [P, Q, L] using
      (hJoint η hη hηdim r).2.2.2.2 e u
  change
    (u : ℝ) - ε * (r : ℝ) - (Cr + Cc) * L - (Cr + Cc) ≤ Q
  calc
    (u : ℝ) - ε * (r : ℝ) - (Cr + Cc) * L - (Cr + Cc) =
        ((u : ℝ) - ε * (r : ℝ) - Cr * L - Cr) -
          (Cc * L + Cc) := by ring
    _ ≤ Q := by
      linarith only [hLower, hPreserve]

end Kolmogorov.PointToSet
