/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set
open scoped ENNReal

/-- The Kraft sum over actual output strings, not just ideal indices. -/
theorem pinnedWordKraft (A : Set ℕ) :
    (∑' w : BitString, (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity A w) ≤ 1 := by
  have hweight (w : BitString) :
      (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity A w =
        complexityWeight (KP (optimalOraclePrefix A) w []) := by
    rw [← complexityWeight_coe]
    congr 1
    exact oraclePrefixComplexity_coe A w []
  simp_rw [hweight]
  exact (ENNReal.tsum_le_tsum fun w ↦
    complexityWeight_KP_le_aprioriMeasure (optimalOraclePrefix A) w []).trans
    (tsum_aprioriMeasure_le_one _ [] (exists_optimalOraclePrefix_spec A).2.1)

/-- In a countable string partition with measure majorized by its base-oracle
complexity weight up to the given padding, an extra oracle cannot save
more than that padding plus any summable dyadic safety margin, eventually
at almost every point. No measurability of the individual good sets is
needed for the outer-measure Borel–Cantelli estimate. -/
theorem pinnedMeasureDeficit_ae {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (A J : Set ℕ) (code : ℕ → Y → BitString)
    (pad tail : ℕ → ℕ)
    (hdom : ∀ r w, μ {y | code r y = w} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤) :
    ∀ᵐ y ∂μ, ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      oracleComplexity A (code r y) ≤ oracleComplexity J (code r y) + (pad r + tail r) := by
  let bad : ℕ → Set Y := fun r => {y |
    oracleComplexity J (code r y) + (pad r + tail r) < oracleComplexity A (code r y)}
  have mass (r : ℕ) : μ (bad r) ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r := by
    let cells : BitString → Set Y := fun w =>
      if oracleComplexity J w + (pad r + tail r) < oracleComplexity A w then
        {y | code r y = w} else ∅
    have hcover : bad r ⊆ ⋃ w, cells w := by
      intro y hy
      refine mem_iUnion.mpr ⟨code r y, ?_⟩
      simpa [cells, bad, Set.mem_ofPred_eq] using hy
    have hp (w : BitString) : μ (cells w) ≤
        (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w := by
      by_cases hc : oracleComplexity J w + (pad r + tail r) < oracleComplexity A w
      · rw [show cells w = {y | code r y = w} by simp [cells,hc], ← pow_add]
        refine (hdom r w).trans (pow_le_pow_of_le_one (by positivity)
          (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) ?_)
        omega
      · simp [cells, hc]
    calc
      μ (bad r) ≤ μ (⋃ w, cells w) := measure_mono hcover
      _ ≤ ∑' w, μ (cells w) := measure_iUnion_le _
      _ ≤ ∑' w : BitString,
          (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w :=
        ENNReal.tsum_le_tsum hp
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r := by
        rw [ENNReal.tsum_mul_left]
        simpa only [mul_one] using
          mul_le_mul_right (pinnedWordKraft J) ((2 : ℝ≥0∞)⁻¹ ^ tail r)
  have hfin := ae_finite_setOfPred_mem (μ := μ) (s := bad)
    ((lt_of_le_of_lt (ENNReal.tsum_le_tsum mass) htail).ne)
  filter_upwards [hfin] with y hy
  obtain ⟨R, hR⟩ := hy.bddAbove
  refine ⟨R+1, fun r hr => le_of_not_gt ?_⟩
  intro hf
  have hk : r ≤ R := hR (show r ∈ {i | y ∈ bad i} from hf)
  omega

/-- Native grid-to-radius comparison transports the weighted-atom deficit
estimate to Stull's C4, with exactly the prescribed pin-joined oracle. -/
theorem pinnedConditionC4_ae_of_gridWeights (μ : Measure PlanePoint)
    (A : Set ℕ) (x : PlanePoint) (pad tail : ℕ → ℕ)
    (hdom : ∀ r w, μ {y : PlanePoint |
      rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤)
    (hlog : ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ,
      (pad r : ℝ) + (tail r : ℝ) ≤ c * Real.logb 2 ((r : ℝ) + 2) + c) :
    ∀ᵐ y ∂μ, PinnedConditionC4 A x y := by
  let J := oracleJoin A (pointOracle x)
  let code (r : ℕ) (y : PlanePoint) :=
    rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  obtain ⟨cp, hcp, hp⟩ := hlog
  obtain ⟨cA, hA⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cJ, hJ⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J 2
  filter_upwards [pinnedMeasureDeficit_ae μ A J code pad tail hdom htail] with y hy
  obtain ⟨R, hR⟩ := hy
  refine ⟨8 + cp + |cA| + |cJ|, by positivity, R, ?_⟩
  intro r hr
  have h₁ := (hA y r).1
  have h₂ := (hJ y r).2
  have h₃ : (oracleComplexity A (code r y) : ℝ) ≤
      (oracleComplexity J (code r y) : ℝ) + ((pad r : ℝ) + (tail r : ℝ)) := by
    exact_mod_cast hR r hr
  change (oracleComplexity A (rationalEuclideanVectorCode 2 (realDyadicGrid y r)) : ℝ)
    ≤ (oracleComplexity J (rationalEuclideanVectorCode 2 (realDyadicGrid y r)) : ℝ) +
      ((pad r : ℝ) + (tail r : ℝ)) at h₃
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) : ℝ) +
    (8 + cp + |cA| + |cJ|) * Real.logb 2 ((r : ℝ) + 2) + (8 + cp + |cA| + |cJ|)
  nlinarith only [h₁,h₂,h₃,hp r,hL,le_abs_self cA,le_abs_self cJ,
    mul_nonneg (abs_nonneg cA) hL, mul_nonneg (abs_nonneg cJ) hL]

end Kolmogorov.PointToSet
