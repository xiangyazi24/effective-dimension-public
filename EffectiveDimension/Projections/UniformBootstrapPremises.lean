/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformBootstrapTransfer
import EffectiveDimension.Line.CoarseRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform planar precision growth and two-scale self-information

The profile-growth and self-information estimates below use the same
oracle throughout. Their constants precede all precision endpoints and
all precision partitions. The conditional summation estimate retains
the local-row premise of Stull, Lemma 17.

References: Lutz–Lutz (2018), Theorem 3; Lutz–Stull (2020),
Lemmas 2.6 and 3.1; Stull, Theorem 13, equations (3.1)–(3.3).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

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

/-- Planar coarse-to-fine precision growth, with one oracle-dependent
constant fixed before both precisions. Lutz–Stull (2020),
Lemma 3.1; Lutz–Lutz (2018), Theorem 3. -/
theorem stullPrecisionGrowth_le
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b : ℕ), a ≤ b →
        pinnedDistancePrecisionProfile A x b -
          pinnedDistancePrecisionProfile A x a ≤
          2 * ((b : ℝ) - (a : ℝ)) +
            C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cAdvice, hAdvice⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cRefine, hRefine⟩ :=
    advisedPrecisionComplexityNat_le_coarse_rationalCode
      2 (by decide) A (Real.sqrt 2)
  let C : ℝ := 16 + 2 * |cGrid| + |cAdvice| + |cRefine|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b hab
  let Ga := rationalEuclideanVectorCode 2 (realDyadicGrid x a)
  let Gb := rationalEuclideanVectorCode 2 (realDyadicGrid x b)
  let La := Real.logb 2 ((a : ℝ) + 2)
  let Lb := Real.logb 2 ((b : ℝ) + 2)
  have hFine :
      (precisionComplexityNat (euclideanPresentation 2) A x
        (dyadicRadius b) : ℝ) ≤
        (oracleComplexity A Gb : ℝ) + 4 * Lb + cGrid := by
    simpa only [Gb, Lb] using (hGrid x b).1
  have hCoarse :
      (oracleComplexity A Ga : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius a) : ℝ) + 4 * La + cGrid := by
    simpa only [Ga, La] using (hGrid x a).2
  have hFineAdvice :
      (oracleComplexity A Gb : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A x b
          ([] : BitString) : ℝ) +
          cAdvice * Lb + cAdvice := by
    simpa only [Gb, Lb, oracleComplexity] using
      (hAdvice ([] : BitString) x b).2
  have hRefinement :
      (advisedPrecisionComplexityNat 2 A x b
        ([] : BitString) : ℝ) ≤
        (oracleComplexity A Ga : ℝ) +
          2 * ((b : ℝ) - (a : ℝ)) +
          cRefine * Lb + cRefine := by
    simpa only [Ga, Lb, oracleComplexity, Nat.cast_ofNat] using
      (hRefine ([] : BitString) x (realDyadicGrid x a) b a
        hab (realDyadicGrid_dist_le x a))
  have hLogCoarse : 4 * La ≤ 4 * Lb :=
    mul_le_mul_of_nonneg_left
      (stullPrecisionLog_mono a b hab) (by norm_num)
  have hRaw :
      pinnedDistancePrecisionProfile A x b -
        pinnedDistancePrecisionProfile A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) +
          (8 + cAdvice + cRefine) * Lb +
          (2 * cGrid + cAdvice + cRefine) := by
    dsimp only [pinnedDistancePrecisionProfile]
    linarith only [hFine, hCoarse, hFineAdvice,
      hRefinement, hLogCoarse]
  have hCoefficient : 8 + cAdvice + cRefine ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cAdvice, le_abs_self cRefine,
      abs_nonneg cGrid]
  have hConstant :
      2 * cGrid + cAdvice + cRefine ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cGrid, le_abs_self cAdvice,
      le_abs_self cRefine]
  have hLogCoefficient :
      (8 + cAdvice + cRefine) * Lb ≤ C * Lb :=
    mul_le_mul_of_nonneg_right hCoefficient
      (stullPrecisionLog_nonneg b)
  have hClosing :
      pinnedDistancePrecisionProfile A x b -
        pinnedDistancePrecisionProfile A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) + C * Lb + C := by
    linarith only [hRaw, hLogCoefficient, hConstant]
  exact hClosing

/-- The two-scale planar self-information is at most the increment
of ordinary precision complexity plus a uniform logarithmic error.
The constant is chosen before both endpoints and is independent of
direction, partition, and interval color.
Lutz–Stull (2020), Lemma 2.6(ii); Stull, Theorem 13 (3.1). -/
private theorem stullPrecisionSelfInformation_le
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b : ℕ), a ≤ b →
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A x x b a : ℝ) ≤
          pinnedDistancePrecisionProfile A x b -
            pinnedDistancePrecisionProfile A x a +
            C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cAdvice, hAdvice⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cCondition, hCondition⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) A
  obtain ⟨cSymmetry, hSymmetry⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity
      2 (by decide) A x
  obtain ⟨cTwoScale, hTwoScale⟩ :=
    conditionalPrecisionComplexityNat_gridCode_twoScales
      2 (by decide) A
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
  let Ga := rationalEuclideanVectorCode 2 (realDyadicGrid x a)
  let Gb := rationalEuclideanVectorCode 2 (realDyadicGrid x b)
  let La := Real.logb 2 ((a : ℝ) + 2)
  let Lb := Real.logb 2 ((b : ℝ) + 2)
  have hCoarse :
      (precisionComplexityNat (euclideanPresentation 2) A x
        (dyadicRadius a) : ℝ) ≤
        (oracleComplexity A Ga : ℝ) + 4 * La + cGrid := by
    simpa only [Ga, La] using (hGrid x a).1
  have hCoarseAdvice :
      (oracleComplexity A Ga : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A x a
          ([] : BitString) : ℝ) +
          cAdvice * La + cAdvice := by
    simpa only [Ga, La, oracleComplexity] using
      (hAdvice ([] : BitString) x a).2
  have hFineAdvice :
      (advisedPrecisionComplexityNat 2 A x b
        ([] : BitString) : ℝ) ≤
        (oracleComplexity A Gb : ℝ) +
          cAdvice * Lb + cAdvice := by
    simpa only [Gb, Lb, oracleComplexity] using
      (hAdvice ([] : BitString) x b).1
  have hFine :
      (oracleComplexity A Gb : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) + 4 * Lb + cGrid := by
    simpa only [Gb, Lb] using (hGrid x b).2
  have hOrdinaryCondition :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x x b a : ℝ) ≤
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
          2 2 (by decide) (by decide)
          A x x b a ([] : BitString) : ℝ) +
          cCondition * Lb + cCondition := by
    simpa only [Ga, Gb, Lb, max_eq_left hab] using
      (hCondition ([] : BitString) x x b a).2
  have hTwoScaleSymmetry :
      (advisedPrecisionComplexityNat 2 A x a
        ([] : BitString) : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide)
          A x x b a ([] : BitString) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A x b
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
      pinnedDistancePrecisionProfile A x a +
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A x x b a : ℝ) ≤
        pinnedDistancePrecisionProfile A x b +
          (16 + |cAdvice| + cAdvice +
            cCondition + cSymmetry) * Lb +
          (2 * cGrid + |cAdvice| + cAdvice +
            cCondition + cSymmetry + cTwoScale +
            (cConditionMap : ℝ)) := by
    dsimp only [pinnedDistancePrecisionProfile]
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
        2 2 (by decide) (by decide) A x x b a : ℝ) ≤
        pinnedDistancePrecisionProfile A x b -
          pinnedDistancePrecisionProfile A x a +
          C * Lb + C := by
    linarith only [hRaw, hLogCoefficient, hConstant]
  exact hClosing

/-- The planar growth row holds with a single constant preceding
every precision, partition, color assignment and interval index.
The coefficient two is the ambient planar dimension.
Stull, Theorem 13, equation (3.2); Lutz–Stull (2020), Lemma 3.1. -/
theorem stullBootstrap_growth
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r t M : ℕ) (P : StullPrecisionPartition r t M)
        (colors : ℕ → StullBootstrapColor) (i : ℕ),
        i < P.pieces →
        (P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).increment i ≤
          2 * (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).length i +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨C, hC, hGrowth⟩ := stullPrecisionGrowth_le A x
  refine ⟨C, hC, ?_⟩
  intro r t M P colors i hi
  let a := P.endpoint i
  let b := P.endpoint (i + 1)
  have hab : a ≤ b := Nat.le_of_lt (P.strict i hi)
  have hbr : b ≤ r := P.upper (i + 1) (by omega)
  have hLocal := hGrowth a b hab
  have hLog :
      C * Real.logb 2 ((b : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left
      (stullPrecisionLog_mono b r hbr) hC
  have hBound :
      pinnedDistancePrecisionProfile A x b -
        pinnedDistancePrecisionProfile A x a ≤
          2 * ((b : ℝ) - (a : ℝ)) +
            (C * Real.logb 2 ((r : ℝ) + 2) + C) := by
    linarith only [hLocal, hLog]
  change
    stullPrecisionAffineProfile A x (b : ℝ) -
      stullPrecisionAffineProfile A x (a : ℝ) ≤
      2 * ((b : ℝ) - (a : ℝ)) +
        (C * Real.logb 2 ((r : ℝ) + 2) + C)
  simpa only [stullPrecisionAffineProfile_nat] using hBound

/-- The yellow-only self-information row holds with one logarithmic
constant preceding all precisions, partitions, and color assignments;
the teal and green costs vanish without a further hypothesis.
Stull, Theorem 13, equation (3.1); Lutz–Stull (2020),
Lemma 2.6(ii). -/
theorem stullBootstrap_self
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r t M : ℕ) (P : StullPrecisionPartition r t M)
        (colors : ℕ → StullBootstrapColor) (i : ℕ),
        i < P.pieces →
        stullProjectionBadContribution A x P
          (stullPrecisionBadTag colors) i ≤
          (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).badContribution i +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨C, hC, hSelf⟩ :=
    stullPrecisionSelfInformation_le A x
  refine ⟨C, hC, ?_⟩
  intro r t M P colors i hi
  let a := P.endpoint i
  let b := P.endpoint (i + 1)
  have hab : a ≤ b := Nat.le_of_lt (P.strict i hi)
  have hbr : b ≤ r := P.upper (i + 1) (by omega)
  have hLocal := hSelf a b hab
  have hLog :
      C * Real.logb 2 ((b : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left
      (stullPrecisionLog_mono b r hbr) hC
  have hBound :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x x b a : ℝ) ≤
        pinnedDistancePrecisionProfile A x b -
          pinnedDistancePrecisionProfile A x a +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) := by
    linarith only [hLocal, hLog]
  change
    (if stullPrecisionBadTag colors i then
       (conditionalPrecisionComplexityNat
         2 2 (by decide) (by decide) A x x b a : ℝ) -
         ((b : ℝ) - (a : ℝ))
     else 0) ≤
    (if colors i = .yellow then
       (stullPrecisionAffineProfile A x (b : ℝ) -
         stullPrecisionAffineProfile A x (a : ℝ)) -
         ((b : ℝ) - (a : ℝ))
     else 0) +
      (C * Real.logb 2 ((r : ℝ) + 2) + C)
  by_cases hc : colors i = .yellow
  · have hDifference :
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A x x b a : ℝ) -
            ((b : ℝ) - (a : ℝ)) ≤
          (pinnedDistancePrecisionProfile A x b -
            pinnedDistancePrecisionProfile A x a) -
            ((b : ℝ) - (a : ℝ)) +
            (C * Real.logb 2 ((r : ℝ) + 2) + C) := by
      linarith only [hBound]
    simpa [stullPrecisionBadTag, hc,
      stullPrecisionAffineProfile_nat] using hDifference
  · have hErrorNonneg :
        0 ≤ C * Real.logb 2 ((r : ℝ) + 2) + C :=
      add_nonneg
        (mul_nonneg hC (stullPrecisionLog_nonneg r)) hC
    simpa [stullPrecisionBadTag, hc] using hErrorNonneg

end

end Kolmogorov.PointToSet
