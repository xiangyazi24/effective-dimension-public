/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTheorem

/-! # Marginal retention from joint retention

A conditional-complexity comparison used for Stull, arXiv:2101.11152v2,
Lemma 21.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A Turing extension simulates conditional prefix computations uniformly
in both the finite condition and the output. -/
theorem oraclePrefixComplexityNat_le_of_turingReducible
    (A C : Set ℕ) (hAC : charOracle A ≤ᵀ charOracle C) :
    ∃ c : ℕ, ∀ u v, oraclePrefixComplexityNat C u v ≤
      oraclePrefixComplexityNat A u v + c := by
  have hA := exists_optimalOraclePrefix_spec A
  have hC := exists_optimalOraclePrefix_spec C
  have hsim : IsDecompressorIn (charOracle C) (optimalOraclePrefix A) := by
    unfold IsDecompressorIn
    refine RecursiveIn.subst hA.1 ?_
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst g
    exact hAC
  obtain ⟨c,hc⟩ := hC.2.2 (optimalOraclePrefix A) hsim hA.2.1
  refine ⟨c, fun u v ↦ ?_⟩
  have h := hc u v
  change oraclePrefixComplexity C u v ≤ oraclePrefixComplexity A u v + (c : ℕ∞) at h
  rw [← oraclePrefixComplexity_coe C, ← oraclePrefixComplexity_coe A, ← ENat.natCast_add] at h
  exact ENat.natCast_le_natCast.mp h

/-- Strengthening the oracle cannot increase finite-precision conditional
complexity beyond an overhead logarithmic in the precision. -/
theorem conditionalPrecisionComplexityNat_le_of_turingReducible
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A C : Set ℕ) (hAC : charOracle A ≤ᵀ charOracle C) :
    ∃ D : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn C x y r r : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          16 * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨a,ha⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv m n hm hn A
  obtain ⟨c,hc⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv m n hm hn C
  obtain ⟨d,hd⟩ := oraclePrefixComplexityNat_le_of_turingReducible A C hAC
  refine ⟨a+c+d, fun x y r ↦ ?_⟩
  let u := rationalEuclideanVectorCode m (realDyadicGrid x r)
  let v := rationalEuclideanVectorCode n (realDyadicGrid y r)
  have hmono : (oraclePrefixComplexityNat C u v : ℝ) ≤
      (oraclePrefixComplexityNat A u v : ℝ) + d := by exact_mod_cast hd u v
  have ha' := (ha x y r).2
  have hc' := (hc x y r).1
  change (oraclePrefixComplexityNat A u v : ℝ) ≤ _ at ha'
  change _ ≤ (oraclePrefixComplexityNat C u v : ℝ) + 8 * Real.logb 2 ((r : ℝ) + 2) + c at hc'
  linarith only [ha', hc', hmono]

/-- Under a Turing extension, the loss of information in the second
coordinate is at most the loss for the pair plus logarithmic overhead.
A linear grid-description bound for the fixed conditional point suffices;
the first coordinate is unrestricted. -/
theorem precisionLoss_second_le_joint
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A C : Set ℕ) (hAC : charOracle A ≤ᵀ charOracle C)
    (y : EuclideanSpace ℝ (Fin n)) (M : ℝ) (hM : 0 < M)
    (hlinear : ∀ r : ℕ,
      (oracleComplexity A (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) + 1 ≤
        M * ((r : ℝ) + 2)) :
    ∃ D : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation n) C y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m+n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) -
      (precisionComplexityNat (euclideanPresentation (m+n)) C
        (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        50 * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨a,ha⟩ := euclideanPointChain_with_conditionCode m n hm hn A
  obtain ⟨c,hc⟩ := euclideanPointChain_with_conditionCode m n hm hn C
  obtain ⟨d,hd⟩ := conditionalPrecisionComplexityNat_le_of_turingReducible m n hm hn A C hAC
  refine ⟨a+c+d+2*Real.logb 2 M, fun x r ↦ ?_⟩
  have ha' := (ha x y r).2
  have hc' := (hc x y r).1
  have hlog := oracle_coarseGrid_complexity_log_of_linear_bound A n M hM y r (hlinear r)
  linarith only [ha', hc', hd x y r, hlog]

end Kolmogorov.PointToSet
