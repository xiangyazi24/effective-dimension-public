/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Line.AdvisedChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite conditional information for Stull's Lemma 31

The conditional chain inequality uses max-over-condition-centres and
min-over-output-centres complexity. Signed dyadic-grid descriptions
allow the conditional prefix string chain rule to be applied without
interchanging these extrema.

For the projection condition comparison, a general finite-choice
condition-grid coding theorem isolates the required rational
reconstruction of the rotated projection from the radial data.

References: Lutz–Lutz (2018), Theorem 3 and Appendix A;
Lutz–Stull (2020), Lemma 2.6; Stull (2022), Lemma 31.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- A finite family of computable condition-grid transformations
transfers finite conditional precision information, with one constant
selected before the points and the precision. The transformation
chosen may depend on the precision and on the two fixed points, but
the family itself is fixed in advance. Lutz–Lutz (2018),
Theorem 3 and Appendix A, conditional rational coding. -/
theorem conditionalPrecisionComplexityNat_le_of_conditionGrid
    (A : Set ℕ) (m n d : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, Computable (f a)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin m))
        (y : EuclideanSpace ℝ (Fin n))
        (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
        (∃ a : ι,
          f a (rationalEuclideanVectorCode n (realDyadicGrid y r), r) =
            rationalEuclideanVectorCode d (realDyadicGrid z r)) →
        (conditionalPrecisionComplexityNat
          m n hm hn A u y r r : ℝ) ≤
        (conditionalPrecisionComplexityNat
          m d hm hd A u z r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cLeft, hLeft⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv
      m n hm hn A
  obtain ⟨cRight, hRight⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv
      m d hm hd A
  obtain ⟨cMap, hMap⟩ :=
    oracle_condition_precision_finite_cost A f hf
  let C : ℝ := 20 + |cLeft| + |cRight| + |cMap|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro u y z r hGrid
  obtain ⟨a, ha⟩ := hGrid
  let U := rationalEuclideanVectorCode m (realDyadicGrid u r)
  let Y := rationalEuclideanVectorCode n (realDyadicGrid y r)
  let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hLower :
      (conditionalPrecisionComplexityNat
        m n hm hn A u y r r : ℝ) ≤
          (oraclePrefixComplexityNat A U Y : ℝ) +
            8 * L + cLeft := by
    simpa only [U, Y, L] using (hLeft u y r).1
  have hUpper :
      (oraclePrefixComplexityNat A U Z : ℝ) ≤
        (conditionalPrecisionComplexityNat
          m d hm hd A u z r r : ℝ) +
          8 * L + cRight := by
    simpa only [U, Z, L] using (hRight u z r).2
  have hMapAt :
      (oraclePrefixComplexityNat A U Y : ℝ) ≤
        (oraclePrefixComplexityNat A U Z : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + cMap := by
    have h := hMap a U Y r
    have hEq : f a (Y, r) = Z := by
      simpa only [Y, Z] using ha
    rw [hEq] at h
    exact h
  have hLog :
      Real.logb 2 ((r : ℝ) + 1) ≤ L := by
    dsimp [L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCoefficient : (18 : ℝ) ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg cLeft, abs_nonneg cRight,
      abs_nonneg cMap]
  have hConstant : cLeft + cRight + cMap ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cLeft, le_abs_self cRight,
      le_abs_self cMap]
  have hScale :=
    mul_le_mul_of_nonneg_right hCoefficient hL
  change
    (conditionalPrecisionComplexityNat
      m n hm hn A u y r r : ℝ) ≤
    (conditionalPrecisionComplexityNat
      m d hm hd A u z r r : ℝ) + C * L + C
  linarith only [hLower, hUpper, hMapAt, hLog,
    hScale, hConstant]

/-- A finite rational reconstruction of the projection condition
from the radial condition is sufficient for the projection-condition
inequality in Stull (2022), Lemma 31. The condition-grid reconstruction
must be valid for every precision with a fixed finite family;
its correctness is a separate quantitative geometric statement. -/
theorem pinnedLemma31_projectionConditionMap_of_conditionGrid
    (A : Set ℕ) (x y : PlanePoint)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, Computable (f a))
    (hGrid :
      ∀ r : ℕ, ∃ a : ι,
        f a
          (rationalEuclideanVectorCode 4
            (realDyadicGrid
              (euclideanAppend y (pinnedRadialDirection x y)) r), r) =
          rationalEuclideanVectorCode 3
            (realDyadicGrid
              (euclideanAppend
                (euclideanOne
                  (projectionScalar
                    (planarRotation (pinnedRadialDirection x y)) x))
                (planarRotation (pinnedRadialDirection x y))) r)) :
    PinnedLemma31ProjectionConditionMap A x y := by
  intro _hProjection
  obtain ⟨C, hC, hCoding⟩ :=
    conditionalPrecisionComplexityNat_le_of_conditionGrid
      A 2 4 3 (by decide) (by decide) (by decide) f hf
  refine ⟨C, hC, ?_⟩
  intro r
  exact hCoding x
    (euclideanAppend y (pinnedRadialDirection x y))
    (euclideanAppend
      (euclideanOne
        (projectionScalar
          (planarRotation (pinnedRadialDirection x y)) x))
      (planarRotation (pinnedRadialDirection x y)))
    r (hGrid r)

/-- The finite conditional chain inequality for the radial direction,
with the same maximum-over-condition and minimum-over-output conventions
on all three terms. Its logarithmic coefficient is selected before
the precision. This is the three-variable finite chain step of
Stull (2022), Lemma 31; the coding argument is the conditional
prefix chain rule of Lutz–Stull (2020), Lemma 2.6. -/
theorem pinnedLemma31_finiteConditionalChain
    (A : Set ℕ) (x y : PlanePoint) :
    PinnedLemma31FiniteConditionalChain A x y := by
  unfold PinnedLemma31FiniteConditionalChain
  let e : PlanePoint := pinnedRadialDirection x y
  obtain ⟨cPair, hPair⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv
      2 2 (by decide) (by decide) A
  obtain ⟨cFour, hFour⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv
      2 4 (by decide) (by decide) A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cProj, hProj⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cJoin, hJoin⟩ :=
    oracle_condition_map_le A
      (rationalEuclideanJoinCode 2 2)
      (rationalEuclideanJoinCode_computable 2 2)
  let C : ℝ :=
    25 + 2 * |cPair| + |cFour| + |cChain| +
      (cProj : ℝ) + (cJoin : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x r)
  let Y := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  let E := rationalEuclideanVectorCode 2 (realDyadicGrid e r)
  let T :=
    rationalEuclideanVectorCode 4
      (realDyadicGrid (euclideanAppend y e) r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hJoint : rationalEuclideanJoinCode 2 2 (pairCode Y E) = T := by
    dsimp only [Y, E, T]
    rw [realDyadicGrid_append]
    exact rationalEuclideanJoinCode_pair 2 2
      (realDyadicGrid y r) (realDyadicGrid e r)
  have hProjectNat :
      oraclePrefixComplexityNat A X Y ≤
        oraclePrefixComplexityNat A (pairCode E X) Y + cProj := by
    simpa only [decodeSecond_pairCode] using
      hProj (pairCode E X) Y
  have hProject :
      (oraclePrefixComplexityNat A X Y : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode E X) Y : ℝ) +
          (cProj : ℝ) := by
    exact_mod_cast hProjectNat
  have hConditionNat :
      oraclePrefixComplexityNat A X (pairCode Y E) ≤
        oraclePrefixComplexityNat A X T + cJoin := by
    have h := hJoin X (pairCode Y E)
    rw [hJoint] at h
    exact h
  have hCondition :
      (oraclePrefixComplexityNat A X (pairCode Y E) : ℝ) ≤
        (oraclePrefixComplexityNat A X T : ℝ) +
          (cJoin : ℝ) := by
    exact_mod_cast hConditionNat
  have hString := (hChain Y E X).1
  have hPrefix :
      (oraclePrefixComplexityNat A X Y : ℝ) ≤
        (oraclePrefixComplexityNat A E Y : ℝ) +
        (oraclePrefixComplexityNat A X T : ℝ) +
          cChain + (cProj : ℝ) + (cJoin : ℝ) := by
    linarith only [hProject, hCondition, hString]
  have hXY :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y r r : ℝ) ≤
        (oraclePrefixComplexityNat A X Y : ℝ) +
          8 * L + cPair := by
    simpa only [X, Y, L] using (hPair x y r).1
  have hEY :
      (oraclePrefixComplexityNat A E Y : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A e y r r : ℝ) +
          8 * L + cPair := by
    simpa only [E, Y, L] using (hPair e y r).2
  have hXT :
      (oraclePrefixComplexityNat A X T : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 4 (by decide) (by decide) A x
          (euclideanAppend y e) r r : ℝ) +
          8 * L + cFour := by
    simpa only [X, T, L] using
      (hFour x (euclideanAppend y e) r).2
  have hRaw :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y r r : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A e y r r : ℝ) +
      (conditionalPrecisionComplexityNat
        2 4 (by decide) (by decide) A x
        (euclideanAppend y e) r r : ℝ) +
      24 * L +
      (2 * cPair + cFour + cChain +
        (cProj : ℝ) + (cJoin : ℝ)) := by
    linarith only [hPrefix, hXY, hEY, hXT]
  have hCoefficient : (24 : ℝ) ≤ C := by
    dsimp [C]
    have hp : (0 : ℝ) ≤ (cProj : ℝ) := Nat.cast_nonneg _
    have hj : (0 : ℝ) ≤ (cJoin : ℝ) := Nat.cast_nonneg _
    linarith only [hp, hj, abs_nonneg cPair,
      abs_nonneg cFour, abs_nonneg cChain]
  have hConstant :
      2 * cPair + cFour + cChain +
        (cProj : ℝ) + (cJoin : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cPair,
      le_abs_self cFour, le_abs_self cChain]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoefficient hL
  have hResult :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y r r : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A e y r r : ℝ) +
      (conditionalPrecisionComplexityNat
        2 4 (by decide) (by decide) A x
          (euclideanAppend y e) r r : ℝ) +
        C * L + C := by
    linarith only [hRaw, hScaled, hConstant]
  simpa only [e, L] using hResult

end Kolmogorov.PointToSet
