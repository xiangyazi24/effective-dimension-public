/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedMeasureGridOracle
import EffectiveDimension.Projections.EuclideanMeasureGridWeights

/-! Logarithmic precision retention against arbitrary auxiliary oracles. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set
open scoped ENNReal Computability

/-- Transfer weighted dyadic cell retention to open-ball precision
complexity for any pair of oracles. -/
theorem measure_precisionRetention_ae_of_gridWeights {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A J : Set ℕ) (pad tail : ℕ → ℕ)
    (hdom : ∀ r w, μ {y : EuclideanSpace ℝ (Fin n) |
      rationalEuclideanVectorCode n (realDyadicGrid y r) = w} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤)
    (hlog : ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ,
      (pad r : ℝ) + (tail r : ℝ) ≤ c * Real.logb 2 ((r : ℝ) + 2) + c) :
    ∀ᵐ y ∂μ, ∃ c : ℝ, 0 ≤ c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) J y (dyadicRadius r) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  let code (r : ℕ) (y : EuclideanSpace ℝ (Fin n)) :=
    rationalEuclideanVectorCode n (realDyadicGrid y r)
  obtain ⟨cp, hcp, hp⟩ := hlog
  obtain ⟨cA, hA⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A n
  obtain ⟨cJ, hJ⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J n
  filter_upwards [pinnedMeasureDeficit_ae μ A J code pad tail hdom htail] with y hy
  obtain ⟨R, hR⟩ := hy
  refine ⟨8 + cp + |cA| + |cJ|, by positivity, R, ?_⟩
  intro r hr
  have h₁ := (hA y r).1
  have h₂ := (hJ y r).2
  have h₃ : (oracleComplexity A (code r y) : ℝ) ≤
      (oracleComplexity J (code r y) : ℝ) + ((pad r : ℝ) + (tail r : ℝ)) := by
    exact_mod_cast hR r hr
  change (oracleComplexity A (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ)
    ≤ (oracleComplexity J (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) +
      ((pad r : ℝ) + (tail r : ℝ)) at h₃
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change (precisionComplexityNat (euclideanPresentation n) A y (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation n) J y (dyadicRadius r) : ℝ) +
    (8 + cp + |cA| + |cJ|) * Real.logb 2 ((r : ℝ) + 2) + (8 + cp + |cA| + |cJ|)
  nlinarith only [h₁,h₂,h₃,hp r,hL,le_abs_self cA,le_abs_self cJ,
    mul_nonneg (abs_nonneg cA) hL, mul_nonneg (abs_nonneg cJ) hL]

/-- One extension of the base oracle preserves precision information
up to logarithmic loss almost everywhere for each given auxiliary oracle.
The conull set may depend on that auxiliary oracle. -/
theorem probabilityMeasure_precisionRetention (μ : Measure PlanePoint)
    (hμ : μ univ ≤ 1) (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, ∃ c : ℝ, 0 ≤ c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) (oracleJoin B J)
            y (dyadicRadius r) : ℝ) + c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨B,hAB,b,hdom⟩ := pinnedMeasureGridWeights μ hμ A
  refine ⟨B,hAB,fun J => measure_precisionRetention_ae_of_gridWeights μ B (oracleJoin B J)
    (fun r => pinnedMeasureScale r + b) pinnedMeasureScale hdom pinnedMeasureScale_mass ?_⟩
  refine ⟨4+b,by positivity,fun r => ?_⟩
  push_cast
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [pinnedMeasureScale_log r, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL]

/-- One extension of the base oracle preserves precision information
up to logarithmic loss almost everywhere for each given auxiliary oracle.
The conull set may depend on that auxiliary oracle. -/
theorem euclideanProbabilityMeasure_precisionRetention (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : μ univ ≤ 1) (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, ∃ c : ℝ, 0 ≤ c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (precisionComplexityNat (euclideanPresentation n) B y (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n) (oracleJoin B J)
            y (dyadicRadius r) : ℝ) + c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨B,hAB,b,hdom⟩ := euclideanMeasureGridWeights n μ hμ A
  refine ⟨B,hAB,fun J => measure_precisionRetention_ae_of_gridWeights μ B (oracleJoin B J)
    (fun r => pinnedMeasureScale r + b) pinnedMeasureScale hdom pinnedMeasureScale_mass ?_⟩
  refine ⟨4+b,by positivity,fun r => ?_⟩
  push_cast
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [pinnedMeasureScale_log r, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL]

end Kolmogorov.PointToSet
