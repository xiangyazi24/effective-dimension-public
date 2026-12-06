/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap
import EffectiveDimension.Line.CoarseRefinement

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

/-- The complexity K^A_u(x) of the real number x at precision u (radius
2^(-u)), relative to the oracle A, as a real number. -/
def pinned28ScalarK (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 1)) (u : ℕ) : ℝ :=
  precisionComplexityNat (euclideanPresentation 1) A x (dyadicRadius u)

/-- Nonnegativity of the binary precision logarithm.
Lutz–Lutz (2018), Theorem 3. -/
private theorem stullPrecisionLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- Monotonicity of the binary precision logarithm.
Lutz–Lutz (2018), Theorem 3. -/
private theorem stullPrecisionLog_mono
    (a b : ℕ) (hab : a ≤ b) :
    Real.logb 2 ((a : ℝ) + 2) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have habReal : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith only [habReal]

/-- A signed logarithmic error at a smaller precision is controlled
by its absolute coefficient at the larger precision.
Lutz–Stull (2020), Lemma 2.6. -/
private theorem stullPrecisionLog_abs
    (c : ℝ) (a b : ℕ) (hab : a ≤ b) :
    c * Real.logb 2 ((a : ℝ) + 2) + c ≤
      |c| * Real.logb 2 ((b : ℝ) + 2) + |c| := by
  have ha := stullPrecisionLog_nonneg a
  have habLog := stullPrecisionLog_mono a b hab
  calc
    c * Real.logb 2 ((a : ℝ) + 2) + c ≤
        |c| * Real.logb 2 ((a : ℝ) + 2) + |c| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self c) ha)
        (le_abs_self c)
    _ ≤ |c| * Real.logb 2 ((b : ℝ) + 2) + |c| :=
      add_le_add
        (mul_le_mul_of_nonneg_left habLog (abs_nonneg c))
        le_rfl

/-- The two-scale planar self-information is at most the increment
of ordinary precision complexity plus a uniform logarithmic error.
The constant is chosen before both endpoints and is independent of
direction, partition, and interval color.
Lutz–Stull (2020), Lemma 2.6(ii); Stull, Theorem 13 (3.1). -/
theorem pinned28ScalarSelfInformation_le
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b : ℕ), a ≤ b →
        (conditionalPrecisionComplexityNat
          1 1 (by decide) (by decide) A x x b a : ℝ) ≤
          pinned28ScalarK A x b -
            pinned28ScalarK A x a +
            C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 1
  obtain ⟨cAdvice, hAdvice⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 1 (by decide) A
  obtain ⟨cCondition, hCondition⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      1 1 (by decide) (by decide) A
  obtain ⟨cSymmetry, hSymmetry⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity
      1 (by decide) A x
  obtain ⟨cTwoScale, hTwoScale⟩ :=
    conditionalPrecisionComplexityNat_gridCode_twoScales
      1 (by decide) A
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
  let C : ℝ :=
    24 + 2 * |cGrid| + 2 * |cAdvice| +
      |cCondition| + |cSymmetry| + |cTwoScale| +
      (cConditionMap : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b hab
  let Ga := rationalEuclideanVectorCode 1 (realDyadicGrid x a)
  let Gb := rationalEuclideanVectorCode 1 (realDyadicGrid x b)
  let La := Real.logb 2 ((a : ℝ) + 2)
  let Lb := Real.logb 2 ((b : ℝ) + 2)
  have hCoarse :
      (precisionComplexityNat (euclideanPresentation 1) A x
        (dyadicRadius a) : ℝ) ≤
        (oracleComplexity A Ga : ℝ) + 4 * La + cGrid := by
    simpa only [Ga, La] using (hGrid x a).1
  have hCoarseAdvice :
      (oracleComplexity A Ga : ℝ) ≤
        (advisedPrecisionComplexityNat 1 A x a
          ([] : BitString) : ℝ) +
          cAdvice * La + cAdvice := by
    simpa only [Ga, La, oracleComplexity] using
      (hAdvice ([] : BitString) x a).2
  have hFineAdvice :
      (advisedPrecisionComplexityNat 1 A x b
        ([] : BitString) : ℝ) ≤
        (oracleComplexity A Gb : ℝ) +
          cAdvice * Lb + cAdvice := by
    simpa only [Gb, Lb, oracleComplexity] using
      (hAdvice ([] : BitString) x b).1
  have hFine :
      (oracleComplexity A Gb : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A x
          (dyadicRadius b) : ℝ) + 4 * Lb + cGrid := by
    simpa only [Gb, Lb] using (hGrid x b).2
  have hOrdinaryCondition :
      (conditionalPrecisionComplexityNat
        1 1 (by decide) (by decide) A x x b a : ℝ) ≤
        (oraclePrefixComplexityNat A Gb Ga : ℝ) +
          8 * Lb + cTwoScale := by
    simpa only [Ga, Gb, Lb] using
      (hTwoScale x b a hab).1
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
          1 1 (by decide) (by decide)
          A x x b a ([] : BitString) : ℝ) +
          cCondition * Lb + cCondition := by
    simpa only [Ga, Gb, Lb, max_eq_left hab] using
      (hCondition ([] : BitString) x x b a).2
  have hTwoScaleSymmetry :
      (advisedPrecisionComplexityNat 1 A x a
        ([] : BitString) : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          1 1 (by decide) (by decide)
          A x x b a ([] : BitString) : ℝ) ≤
        (advisedPrecisionComplexityNat 1 A x b
          ([] : BitString) : ℝ) +
          cSymmetry * Lb + cSymmetry := by
    simpa only [Lb] using
      hSymmetry ([] : BitString) b a hab
  have hLogCoarse : 4 * La ≤ 4 * Lb :=
    mul_le_mul_of_nonneg_left
      (stullPrecisionLog_mono a b hab) (by norm_num)
  have hLogAdvice :
      cAdvice * La + cAdvice ≤
        |cAdvice| * Lb + |cAdvice| := by
    simpa only [La, Lb] using
      stullPrecisionLog_abs cAdvice a b hab
  have hRaw :
      pinned28ScalarK A x a +
        (conditionalPrecisionComplexityNat
          1 1 (by decide) (by decide) A x x b a : ℝ) ≤
        pinned28ScalarK A x b +
          (16 + |cAdvice| + cAdvice +
            cCondition + cSymmetry) * Lb +
          (2 * cGrid + |cAdvice| + cAdvice +
            cCondition + cSymmetry + cTwoScale +
            (cConditionMap : ℝ)) := by
    dsimp only [pinned28ScalarK]
    linarith only [hCoarse, hCoarseAdvice, hFineAdvice,
      hFine, hOrdinaryCondition, hPairCondition,
      hAdvisedCondition, hTwoScaleSymmetry,
      hLogCoarse, hLogAdvice]
  have hConditionMapNonneg :
      (0 : ℝ) ≤ (cConditionMap : ℝ) :=
    Nat.cast_nonneg _
  have hCoefficient :
      16 + |cAdvice| + cAdvice +
        cCondition + cSymmetry ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cAdvice, le_abs_self cCondition,
      le_abs_self cSymmetry, abs_nonneg cGrid,
      abs_nonneg cTwoScale, hConditionMapNonneg]
  have hConstant :
      2 * cGrid + |cAdvice| + cAdvice +
        cCondition + cSymmetry + cTwoScale +
        (cConditionMap : ℝ) ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cGrid, le_abs_self cAdvice,
      le_abs_self cCondition, le_abs_self cSymmetry,
      le_abs_self cTwoScale]
  have hLogCoefficient :
      (16 + |cAdvice| + cAdvice +
        cCondition + cSymmetry) * Lb ≤ C * Lb :=
    mul_le_mul_of_nonneg_right hCoefficient
      (stullPrecisionLog_nonneg b)
  have hClosing :
      (conditionalPrecisionComplexityNat
        1 1 (by decide) (by decide) A x x b a : ℝ) ≤
        pinned28ScalarK A x b -
          pinned28ScalarK A x a +
          C * Lb + C := by
    linarith only [hRaw, hLogCoefficient, hConstant]
  exact hClosing


end

end Kolmogorov.PointToSet
