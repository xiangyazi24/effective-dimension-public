/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedMeasureGridOracle
import EffectiveDimension.Distance.PinnedGeometry
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import KolmogorovMathlib.Oracle.Joins
import EffectiveDimension.Projections.OptimalHausdorffClosure

/-!
# Measure retention for every extra oracle, and radial Hausdorff oracles

Two oracle facts used in the proof of Csörnyei–Stull,
*Improved bounds for radial projections in the plane*, §4.

* Computable-measure noninterference, (9): after one enlargement of the base
  oracle `A` to an oracle `B` in which the measure is computable, **every**
  further oracle `J` saves at most `O(log r)` bits on the precision-`r`
  complexity of `μ`-almost every point. The oracle `J` is arbitrary; it is
  fixed before the almost-everywhere quantifier.
* For a fixed pin `x` and target set `Y`, some oracle `H` makes the effective
  dimension of every radial direction `π_x y` at most `dim_H R_x(Y)`, and so
  does every oracle computing `H`. This is the Hausdorff point-to-set
  principle; it replaces the prescribed-oracle equality (8) in the final step
  of the proof, because only the lower bound for `dim_H R_x(Y)` is used.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal Computability

/-- The precision-`r` retention of `y` relative to the base oracle `A`
against the extra oracle `J`: eventually `K^A_r(y) ≤ K^J_r(y) + O(log r)`.
Csörnyei–Stull, (9). -/
def OracleRetention (A J : Set ℕ) (y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) A y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) J y
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C

/-- Grid weights majorized by base-oracle complexity weights give retention
against an arbitrary extra oracle at almost every point.
Csörnyei–Stull, (9). -/
theorem oracleRetention_ae_of_gridWeights (μ : Measure PlanePoint)
    (A J : Set ℕ) (pad tail : ℕ → ℕ)
    (hdom : ∀ r w, μ {y : PlanePoint |
      rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤)
    (hlog : ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ,
      (pad r : ℝ) + (tail r : ℝ) ≤ c * Real.logb 2 ((r : ℝ) + 2) + c) :
    ∀ᵐ y ∂μ, OracleRetention A J y := by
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
  nlinarith only [h₁, h₂, h₃, hp r, hL, le_abs_self cA, le_abs_self cJ,
    mul_nonneg (abs_nonneg cA) hL, mul_nonneg (abs_nonneg cJ) hL]

/-- **Computable-measure noninterference.** For a subprobability measure and
a base oracle `A`, one oracle `B` computing `A` has the following property:
for every oracle `J`, almost every point `y` satisfies
`K^B_r(y) ≤ K^J_r(y) + O(log r)` eventually. Csörnyei–Stull, (9). -/
theorem probabilityMeasureRetention_allOracles (μ : Measure PlanePoint)
    (hμ : μ univ ≤ 1) (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, OracleRetention B J y := by
  obtain ⟨B, hAB, b, hdom⟩ := pinnedMeasureGridWeights μ hμ A
  refine ⟨B, hAB, fun J => oracleRetention_ae_of_gridWeights μ B J
    (fun r => pinnedMeasureScale r + b) pinnedMeasureScale hdom
    pinnedMeasureScale_mass ?_⟩
  refine ⟨4 + b, by positivity, fun r => ?_⟩
  push_cast
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [pinnedMeasureScale_log r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL]

/-- Retention is inherited by any base oracle below the original one up to
Turing reduction on the extra side: if `J ≤ᵀ J'`, retention against `J'`
gives retention against `J`. Csörnyei–Stull, (9). -/
theorem OracleRetention.mono_right {A J J' : Set ℕ} {y : PlanePoint}
    (hJ : charOracle J ≤ᵀ charOracle J')
    (h : OracleRetention A J' y) : OracleRetention A J y := by
  obtain ⟨c, hc⟩ := hausdorffRet_precision_bound (euclideanPresentation 2) hJ
  obtain ⟨C, hC, R, hR⟩ := h
  refine ⟨C + c, by positivity, R, fun r hr => ?_⟩
  have hle := hc y (dyadicRadius r) (by unfold dyadicRadius; positivity)
  have hle' : (precisionComplexityNat (euclideanPresentation 2) J' y
      (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) : ℝ) +
        c := by exact_mod_cast hle
  have hL : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith only [hR r hr, hle', hL, hc0]

/-- **Radial Hausdorff oracle.** For a pin `x` and a target set `Y` there is
an oracle `H` such that every oracle `J` computing `H` gives every radial
direction `π_x y`, `y ∈ Y \ {x}`, effective dimension at most
`dim_H R_x(Y)`. Hausdorff point-to-set principle; this is the inequality of
Csörnyei–Stull, (8), used in the final step on p. 13. -/
theorem exists_radialHausdorffOracle (x : PlanePoint) (Y : Set PlanePoint) :
    ∃ H : Set ℕ, ∀ J : Set ℕ, charOracle H ≤ᵀ charOracle J →
      ∀ y ∈ Y, y ≠ x →
        (staticPointDimensions (euclideanPresentation 2) J
          (pinnedRadialDirection x y)).1 ≤
        dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  obtain ⟨H, hH⟩ := hausdorffAchievingOracle (euclideanPresentation 2)
    (pinnedRadialDirection x '' (Y \ {x}))
  refine ⟨H, fun J hJ y hy hyx => ?_⟩
  have hs := hausdorffAchievingOracle_stable (euclideanPresentation 2)
    (pinnedRadialDirection x '' (Y \ {x})) H J hH hJ
  exact (le_iSup₂_of_le (pinnedRadialDirection x y)
    ⟨y, ⟨hy, hyx⟩, rfl⟩ le_rfl).trans hs

end Kolmogorov.PointToSet
