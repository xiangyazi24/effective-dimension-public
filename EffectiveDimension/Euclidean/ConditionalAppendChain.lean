/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Line.AdvisedChain

/-!
# A three-point conditional chain at one precision

For points x, w, y of arbitrary positive dimensions,
K_{r,r}(x | y) ≤ K_{r,r}(w | y) + K_{r,r}(x | (w, y)) + O(log r), with the constant
chosen before the points and the precision. This is the finite-precision form of the
conditional chain rule of Lutz–Stull (2020), Lemma 2.6, used for projections in
Stull (2022), Lemma 31, and Fiedler–Stull (2024), §3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- The code map sending the pair of codes (Y, W) to the code of the concatenated
vector (W, Y). -/
noncomputable def rationalEuclideanSwapJoinCode (k n : ℕ) (s : BitString) : BitString :=
  rationalEuclideanJoinCode k n (pairCode (decodeSecond s) (decodeFirst s))

theorem rationalEuclideanSwapJoinCode_computable (k n : ℕ) :
    Computable (rationalEuclideanSwapJoinCode k n) := by
  unfold rationalEuclideanSwapJoinCode
  exact (rationalEuclideanJoinCode_computable k n).comp
    (Computable₂.comp (pairCode_computable : Computable₂ pairCode)
      decodeSecond_computable decodeFirst_computable)

/-- Three-point conditional chain rule at one precision. -/
theorem conditionalPrecisionComplexityNat_append_chain
    (A : Set ℕ) (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
        (w : EuclideanSpace ℝ (Fin k)) (r : ℕ),
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
          (conditionalPrecisionComplexityNat k n hk hn A w y r r : ℝ) +
          (conditionalPrecisionComplexityNat m (k + n) hm (by omega) A x
            (euclideanAppend w y) r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cXY, hXYe⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv m n hm hn A
  obtain ⟨cWY, hWYe⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv k n hk hn A
  obtain ⟨cXT, hXTe⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv m (k + n) hm (by omega) A
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cProj, hProj⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cJoin, hJoin⟩ :=
    oracle_condition_map_le A (rationalEuclideanSwapJoinCode k n)
      (rationalEuclideanSwapJoinCode_computable k n)
  let C : ℝ := 25 + |cXY| + |cWY| + |cXT| + |cChain| + (cProj : ℝ) + (cJoin : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x y w r
  let X := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let Y := rationalEuclideanVectorCode n (realDyadicGrid y r)
  let W := rationalEuclideanVectorCode k (realDyadicGrid w r)
  let T := rationalEuclideanVectorCode (k + n) (realDyadicGrid (euclideanAppend w y) r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hJoint : rationalEuclideanSwapJoinCode k n (pairCode Y W) = T := by
    dsimp only [Y, W, T, rationalEuclideanSwapJoinCode]
    rw [decodeFirst_pairCode, decodeSecond_pairCode, realDyadicGrid_append]
    exact rationalEuclideanJoinCode_pair k n (realDyadicGrid w r) (realDyadicGrid y r)
  have hProject : (oraclePrefixComplexityNat A X Y : ℝ) ≤
      (oraclePrefixComplexityNat A (pairCode W X) Y : ℝ) + (cProj : ℝ) := by
    have h := hProj (pairCode W X) Y
    rw [decodeSecond_pairCode] at h
    exact_mod_cast h
  have hCondition : (oraclePrefixComplexityNat A X (pairCode Y W) : ℝ) ≤
      (oraclePrefixComplexityNat A X T : ℝ) + (cJoin : ℝ) := by
    have h := hJoin X (pairCode Y W)
    rw [hJoint] at h
    exact_mod_cast h
  have hString := (hChain Y W X).1
  have hXY := (hXYe x y r).1
  have hWY := (hWYe w y r).2
  have hXT := (hXTe x (euclideanAppend w y) r).2
  have hCoefficient : (24 : ℝ) ≤ C := by
    dsimp [C]
    linarith only [Nat.cast_nonneg (α := ℝ) cProj, Nat.cast_nonneg (α := ℝ) cJoin,
      abs_nonneg cXY, abs_nonneg cWY, abs_nonneg cXT, abs_nonneg cChain]
  have hConstant : cXY + cWY + cXT + cChain + (cProj : ℝ) + (cJoin : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cXY, le_abs_self cWY, le_abs_self cXT, le_abs_self cChain]
  have hScaled := mul_le_mul_of_nonneg_right hCoefficient hL
  dsimp only [L] at *
  linarith only [hProject, hCondition, hString, hXY, hWY, hXT, hScaled, hConstant]

end Kolmogorov.PointToSet
