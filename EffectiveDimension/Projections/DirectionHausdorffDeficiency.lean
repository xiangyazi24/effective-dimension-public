/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionIndependence
import EffectiveDimension.Projections.SphereGridCoding
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hausdorff-almost-everywhere bounded precision deficiency

Lutz--Stull, Projection Theorems Using Effective Dimension,
Theorem 4.4, second inequality.

At an integer Hausdorff exponent d, every oracle has an all-scale
lower complexity bound outside a Hausdorff-null set. The cover uses
one ball per ideal index, with the least scale at which its Kraft
weight pays for the desired deficiency. This avoids summing the
same short description over arbitrarily many precisions.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

private theorem directionDeficiencyScale_exists
    (d : ℕ) (hd : 0 < d) (j k : ℕ) :
    ∃ r : ℕ, j ≤ r ∧ k + j ≤ d * r := by
  refine ⟨k + j, by omega, ?_⟩
  have hm := Nat.mul_le_mul_right (k + j) (show 1 ≤ d by omega)
  simpa only [one_mul] using hm

private noncomputable def directionDeficiencyScale
    (d : ℕ) (hd : 0 < d) (j k : ℕ) : ℕ :=
  Nat.find (directionDeficiencyScale_exists d hd j k)

private theorem directionDeficiencyScale_spec
    (d : ℕ) (hd : 0 < d) (j k : ℕ) :
    j ≤ directionDeficiencyScale d hd j k ∧
      k + j ≤ d * directionDeficiencyScale d hd j k :=
  Nat.find_spec (directionDeficiencyScale_exists d hd j k)

private theorem directionDeficiencyScale_le
    (d : ℕ) (hd : 0 < d) (j k r : ℕ)
    (hj : j ≤ r) (hk : k + j ≤ d * r) :
    directionDeficiencyScale d hd j k ≤ r :=
  Nat.find_le (show j ≤ r ∧ k + j ≤ d * r from ⟨hj, hk⟩)

private theorem directionBall_ediam_le {X : Type*} [MetricSpace X]
    (x : X) (ρ : ℝ) :
    Metric.ediam (Metric.ball x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine Metric.ediam_le_of_forall_dist_le fun y hy z hz => ?_
  rw [Metric.mem_ball] at hy hz
  have ht := dist_triangle y x z
  rw [dist_comm x z] at ht
  linarith only [hy, hz, ht]

private theorem directionDyadicRadius_ofReal (r : ℕ) :
    ENNReal.ofReal (dyadicRadius r) = (2 : ℝ≥0∞)⁻¹ ^ r := by
  rw [dyadicRadius, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private theorem directionDyadicBall_cost {X : Type*} [MetricSpace X]
    (x : X) (d r : ℕ) :
    (Metric.ediam (Metric.ball x (dyadicRadius r))) ^ (d : ℝ) ≤
      (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ (d * r) := by
  calc
    _ ≤ (ENNReal.ofReal (2 * dyadicRadius r)) ^ (d : ℝ) :=
      ENNReal.rpow_le_rpow (directionBall_ediam_le x _) (Nat.cast_nonneg d)
    _ = _ := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat, directionDyadicRadius_ofReal, mul_pow,
        ← pow_mul, Nat.mul_comm r d]

/-- At every nonnegative integer Hausdorff exponent d, almost every
point has bounded dyadic precision deficiency in any fixed oracle.
The bound is a pointwise constant, independent of the precision.
Lutz--Stull, Theorem 4.4, critical-exponent Kraft estimate. -/
theorem ae_boundedDyadicPrecisionDeficiency
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (A : Set ℕ) (d : ℕ) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ) : Measure X),
      ∃ D : ℕ, ∀ r : ℕ,
        d * r ≤ precisionComplexityNat P A x (dyadicRadius r) + D := by
  classical
  by_cases hd : d = 0
  · subst d
    exact Filter.Eventually.of_forall (fun _ => ⟨0, by simp⟩)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let Z : Set X := {x | ¬ ∃ D : ℕ, ∀ r : ℕ,
    d * r ≤ precisionComplexityNat P A x (dyadicRadius r) + D}
  let R (j i : ℕ) := directionDeficiencyScale d hdpos j
    (oracleNatComplexity A i)
  let T (j i : ℕ) : Set X := Metric.ball (P.ι i) (dyadicRadius (R j i))
  let ρ (j : ℕ) := ENNReal.ofReal (2 * dyadicRadius j)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have hrad : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [ρ, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hrad.const_mul 2)
  have hdiam (j i : ℕ) : Metric.ediam (T j i) ≤ ρ j := by
    have hscale := (directionDeficiencyScale_spec d hdpos j
      (oracleNatComplexity A i)).1
    have hrad := dyadicRadius_antitone hscale
    exact (directionBall_ediam_le _ _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrad (by norm_num)))
  have hcover (j : ℕ) : Z ⊆ ⋃ i : ℕ, T j i := by
    intro x hx
    have hfail : ¬ ∃ D : ℕ, ∀ r : ℕ,
        d * r ≤ precisionComplexityNat P A x (dyadicRadius r) + D := hx
    have hex : ∃ r : ℕ,
        precisionComplexityNat P A x (dyadicRadius r) + (d * j + j) <
          d * r := by
      by_contra hn
      apply hfail
      exact ⟨d * j + j, fun r =>
        Nat.le_of_not_gt (fun h => hn ⟨r, h⟩)⟩
    obtain ⟨r, hr⟩ := hex
    have hjr : j ≤ r := by
      by_contra hn
      have hh := Nat.mul_le_mul_left d (show r ≤ j by omega)
      omega
    obtain ⟨i, hi, hki⟩ :=
      staticPointDimensions_attained P A x (dyadicRadius r) (dyadicRadius_pos r)
    have hk : precisionComplexityNat P A x (dyadicRadius r) =
        oracleNatComplexity A i := by
      unfold precisionComplexityNat
      rw [hki, ENat.toNat_natCast]
    rw [hk] at hr
    have hbudget : oracleNatComplexity A i + j ≤ d * r := by omega
    have hRr : R j i ≤ r :=
      directionDeficiencyScale_le d hdpos j (oracleNatComplexity A i) r hjr hbudget
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change dist x (P.ι i) < dyadicRadius (R j i)
    rw [dist_comm]
    exact hi.trans_le (dyadicRadius_antitone hRr)
  have hterm (j i : ℕ) :
      (Metric.ediam (T j i)) ^ (d : ℝ) ≤
        ((2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ j) *
          (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := by
    have hs := (directionDeficiencyScale_spec d hdpos j
      (oracleNatComplexity A i)).2
    have hw : (2 : ℝ≥0∞)⁻¹ ^ (d * R j i) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (oracleNatComplexity A i + j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    calc
      _ ≤ (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ (d * R j i) :=
        directionDyadicBall_cost _ _ _
      _ ≤ (2 : ℝ≥0∞) ^ d *
          (2 : ℝ≥0∞)⁻¹ ^ (oracleNatComplexity A i + j) :=
        by gcongr
      _ = _ := by rw [pow_add]; ac_rfl
  have hsum (j : ℕ) :
      (∑' i : ℕ, (Metric.ediam (T j i)) ^ (d : ℝ)) ≤
        (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ j := by
    calc
      _ ≤ ∑' i : ℕ, ((2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ j) *
          (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i :=
        ENNReal.tsum_le_tsum (hterm j)
      _ = ((2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ j) *
          ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i :=
        ENNReal.tsum_mul_left
      _ ≤ ((2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ j) * 1 :=
        by gcongr; exact oracle_kraft A
      _ = _ := mul_one _
  have hgeom : Tendsto (fun j : ℕ => (2 : ℝ≥0∞)⁻¹ ^ j) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hscale : Tendsto
      (fun j : ℕ => (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ d) hgeom
        (Or.inr (ENNReal.pow_ne_top (by norm_num)))
  have hlim : Tendsto
      (fun j : ℕ => ∑' i : ℕ, (Metric.ediam (T j i)) ^ (d : ℝ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hsum)
  have hmeasure := Measure.hausdorffMeasure_le_liminf_tsum
    (d : ℝ) Z ρ hρ T (Eventually.of_forall hdiam)
      (Eventually.of_forall hcover)
  have hnull : Measure.hausdorffMeasure (d : ℝ) Z = 0 :=
    le_zero_iff.mp (by simpa only [hlim.liminf_eq] using hmeasure)
  exact ae_iff.mpr hnull

/-- The all-scale lower complexity hypothesis in the spherical
independence argument holds for every fixed source oracle.
Lutz--Stull, Theorem 4.4, second inequality. -/
theorem directionPrecision_ae_boundedDeficiency
    (n : ℕ) (A : Set ℕ) :
    ∀ᵐ e ∂directionSurfaceMeasure n,
      ∃ D : ℝ, ∀ r : ℕ,
        ((n - 1 : ℕ) : ℝ) * (r : ℝ) ≤
          (directionPrecisionComplexity n A e r : ℝ) + D := by
  have h := ae_boundedDyadicPrecisionDeficiency
    (euclideanPresentation n) A (n - 1)
  have hres :
      ∀ᵐ e ∂directionSurfaceMeasure n,
        ∃ D : ℕ, ∀ r : ℕ, (n - 1) * r ≤
          precisionComplexityNat (euclideanPresentation n) A e (dyadicRadius r) + D := by
    unfold directionSurfaceMeasure
    simpa only [NNReal.coe_natCast] using ae_restrict_of_ae h
  filter_upwards [hres] with e ⟨D, hD⟩
  refine ⟨(D : ℝ), fun r => ?_⟩
  unfold directionPrecisionComplexity
  exact_mod_cast hD r

/-- The sphere grid hypothesis is supplied by the explicit
codimension-one grid enumeration in every ambient dimension
at least two. Lutz--Stull, Theorem 4.4. -/
theorem directionGrid_upper (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ r : ℕ,
        (directionPrecisionComplexity n (∅ : Set ℕ) e r : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hd : 0 < d := by omega
  obtain ⟨C, hC, hgrid⟩ := sphere_precisionComplexity_upper d hd
  refine ⟨C, hC, fun e he r => ?_⟩
  simpa only [directionPrecisionComplexity, Nat.succ_sub_one] using hgrid e r he

/-- The second independence inequality holds almost everywhere,
with no additional grid or randomness hypothesis, in every
ambient dimension at least two. Lutz--Stull, Theorem 4.4. -/
theorem directionConditionedComplexity_ae
    (n : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ e ∂directionSurfaceMeasure n,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
        (directionPrecisionComplexity n (∅ : Set ℕ) e r : ℝ) ≤
          (directionPrecisionComplexity n (pointOracle z) e r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨C, hC, hgrid⟩ := directionGrid_upper n hn
  exact ⟨C, hC, directionConditionedComplexity_ae_of_grid n z C hC hgrid
    (directionPrecision_ae_boundedDeficiency n (pointOracle z))⟩

/-- Once the first-direction exceptional events are summable,
both independence inequalities follow with one pointwise
constant. There is no grid or lower-deficiency assumption.
Lutz--Stull, Theorem 4.4, conditional only on summability. -/
theorem sphericalDirectionIndependence_ae_of_summableBad
    (n : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin n))
    (hsum : (∑' r, directionSurfaceMeasure n
        (directionPrecisionBadEvent n z r)) ≠ ⊤) :
    ∀ᵐ e ∂directionSurfaceMeasure n,
      IsSphericalDirectionIndependent n z e := by
  have hfirst := directionPrecisionComplexity_ae_of_summableBad n z
    (directionSurfaceMeasure n) hsum
  obtain ⟨C, hC, hsecond⟩ := directionConditionedComplexity_ae n hn z
  filter_upwards [hfirst, hsecond] with e ⟨c, hc⟩ ⟨D, hD, hsecond'⟩
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  refine ⟨C + D + (c : ℝ) + 4, by linarith only [hC, hD, hc0], ?_⟩
  intro r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hfirstReal :
      (directionPrecisionComplexity n (∅ : Set ℕ) z r : ℝ) ≤
        (directionPrecisionComplexity n (pointOracle e) z r : ℝ) +
          (directionLogBudget r : ℝ) + (c : ℝ) := by
    exact_mod_cast hc r
  have hbudget := directionLogBudget_le_realLog r
  have hscale :
      2 * Real.logb 2 ((r : ℝ) + 2) ≤
        (C + D + (c : ℝ) + 4) * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC, hD, hc0]) hlog
  have hscale' :
      C * Real.logb 2 ((r : ℝ) + 2) ≤
        (C + D + (c : ℝ) + 4) * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hD, hc0]) hlog
  constructor
  · linarith only [hfirstReal, hbudget, hscale, hC, hD]
  · have hh := hsecond' r
    linarith only [hh, hscale', hC, hc0]

end Kolmogorov.PointToSet
