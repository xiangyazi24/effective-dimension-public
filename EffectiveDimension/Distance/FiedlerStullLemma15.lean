/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma15Ordinary
import EffectiveDimension.Euclidean.ConditionPrecision
import EffectiveDimension.Products.ConditionalPrecisionDiagonal
import EffectiveDimension.Line.PrecisionSymmetry

namespace Kolmogorov.PointToSet

noncomputable section

/-- Fixed-oracle, fixed-pin, fixed-error all-scale form of Fiedler–Stull,
arXiv:2309.11701v1, Lemma 15. The logarithmic coefficient may depend on
`A`, `x` and `ε`; it is uniform over `y`, `η`, `r` and `t`.
The bounded scales are controlled by diagonal conditional complexity
and the cost of increasing the condition precision. The printed form
with an absolute logarithmic coefficient is not established. -/
theorem fs2309_lemma15 (A : Set ℕ) (x : PlanePoint)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (y : PlanePoint) (η : ℚ) (r t : ℕ),
        0 < η → t < r →
        (precisionComplexityNat (euclideanPresentation 2) ∅ y
          (dyadicRadius r) : ℝ) ≤ ((η : ℝ)+(ε : ℝ)/2)*r →
        (∀ w : PlanePoint, w ≠ y → dist w y < dyadicRadius t →
          dist x w = dist x y → dyadicRadius r ≤ dist w y →
          (η : ℝ)*r + min ((ε : ℝ)*r)
            ((r : ℝ) + Real.logb 2 (dist w y) - (ε : ℝ)*r) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ w
            (dyadicRadius r) : ℝ)) →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y)) y r t : ℝ) +
        3*(ε : ℝ)*r + (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          C * Real.logb 2 ((r : ℝ)+2) + C := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨C₀, hC₀, hEventual⟩ := fs2309_lemma15_ordinary_eventual A x
  obtain ⟨N, hN⟩ := hEventual ε hε
  obtain ⟨b, hb⟩ := conditionalPrecisionComplexityNat_diagonal_bounded 2 (by decide) B
  obtain ⟨c, hc⟩ :=
    conditionalPrecisionNat_condition_increment 2 2 (by decide) (by decide) B
  let M : ℝ := (b : ℝ) + 2 * (N : ℝ) + 2 * Real.logb 2 (1 + (N : ℝ)) +
    (oracleNatComplexity B (Nat.pair 0 N) : ℝ) + c
  let C : ℝ := C₀ + max M 0
  have hC : 0 ≤ C := add_nonneg hC₀ (le_max_right _ _)
  have hC₀C : C₀ ≤ C := le_add_of_nonneg_right (le_max_right M 0)
  have hMC : M ≤ C :=
    (le_max_left M 0).trans (le_add_of_nonneg_left hC₀)
  refine ⟨C, hC, ?_⟩
  intro y η r t hη ht hSeed hCompetitors
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  by_cases hr : N ≤ r
  · have hBig := hN y η r t hη hr ht hSeed hCompetitors
    have hMul := mul_le_mul_of_nonneg_right hC₀C hlog
    linarith only [hBig, hMul, hC₀C]
  · have hrN : r ≤ N := by omega
    have hOutput := conditionalPrecisionComplexityNat_output_monotone
      2 (by decide) B y r N t hrN
    have hCondition := conditionalPrecisionComplexityNat_condition_antitone
      2 (by decide) B y N 0 t (Nat.zero_le t)
    have hSmall :
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y r t : ℝ) ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y N 0 : ℝ) := by
      exact_mod_cast hOutput.trans hCondition
    have hInc := (hc y y N 0 N).2
    simp only [zero_add, Nat.cast_ofNat] at hInc
    have hDiag :
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y N N : ℝ) ≤
          (b : ℝ) := by exact_mod_cast hb y N
    have hBound :
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y r t : ℝ) ≤ M := by
      dsimp only [M]
      linarith only [hSmall, hInc, hDiag]
    change (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y r t : ℝ) ≤ _
    have hScalar : 0 ≤ (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        B (euclideanOne (dist x y)) y r t : ℝ) := Nat.cast_nonneg _
    have hεR : 0 ≤ (ε : ℝ) := by exact_mod_cast hε.le
    have hLoss : 0 ≤ 3 * (ε : ℝ) * (r : ℝ) := by positivity
    have hParam : 0 ≤ (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) := Nat.cast_nonneg _
    have hMul := mul_nonneg hC hlog
    linarith only [hBound, hMC, hScalar, hLoss, hParam, hMul]

end

end Kolmogorov.PointToSet

