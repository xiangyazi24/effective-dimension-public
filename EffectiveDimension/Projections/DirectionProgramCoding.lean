/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionProgramStream
import EffectiveDimension.Projections.DirectionHausdorffDeficiency
import EffectiveDimension.Oracle.ConditionalKraftChaitin
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget
import EffectiveDimension.Euclidean.PointChainComparison

/-!
# Logarithmic noninterference from sampled program distributions
Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.

The argument is conditional on effective sampled output masses.
The countable intersection is over numerical evaluator indices,
not a uniform selection of optimal relative prefix machines.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Filter Set
open scoped ENNReal Computability

private theorem programWeight_cancel (k : ℕ) :
    (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- Domination by empty-oracle prefix weights, using the conditional
Kraft coding theorem with an unused condition. -/
theorem directionProgramMass_coding (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ univ ≤ 1)
    (j : ℕ)
    (hls : IsLSCIn (∅ : Set ℕ) (fun w _ => directionProgramMass n μ j w)) :
    ∃ c : ℕ, ∀ w : BitString,
      directionProgramMass n μ j w ≤
        (2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity (∅ : Set ℕ) w := by
  obtain ⟨c, hc⟩ := oracle_conditional_coding (∅ : Set ℕ) hls
    (fun _ => directionProgramMass_sum_le n μ hμ j)
  refine ⟨c, fun w => ?_⟩
  have h := hc w []
  rw [← oraclePrefixComplexity_coe, complexityWeight_coe] at h
  change (2 : ℝ≥0∞)⁻¹ ^ c * directionProgramMass n μ j w ≤
    (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity (∅ : Set ℕ) w at h
  calc
    _ = (2 : ℝ≥0∞) ^ c *
          ((2 : ℝ≥0∞)⁻¹ ^ c * directionProgramMass n μ j w) := by
      rw [← mul_assoc, programWeight_cancel, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h

/-- A coding bound for one evaluator controls logarithmically exceptional
word savings at every direction represented by that index. -/
theorem directionProgramWord_ae_at_index (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (j c : ℕ)
    (W : ℕ → BitString)
    (hcode : ∀ w : BitString, directionProgramMass n μ j w ≤
      (2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity (∅ : Set ℕ) w) :
    ∀ᵐ e ∂μ, directionProgramIndex n j e →
      ∃ C : ℕ, ∀ r : ℕ, oracleComplexity (∅ : Set ℕ) (W r) ≤
        oracleComplexity (pointOracle e) (W r) + pinnedMeasureScale r + C := by
  classical
  let K (r : ℕ) := oracleComplexity (∅ : Set ℕ) (W r)
  let T (r : ℕ) : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ (c + pinnedMeasureScale r) * (2 : ℝ≥0∞)⁻¹ ^ K r
  let bad (r : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {e | T r ≤ directionProgramSection n j (W r) e}
  have hmass (r : ℕ) : μ (bad r) ≤ (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r := by
    have hb : T r * μ (bad r) ≤ directionProgramMass n μ j (W r) := by
      rw [directionProgramMass_eq_integral]
      exact mul_meas_ge_le_lintegral₀
        (directionProgramSection_measurable n j (W r)).aemeasurable (T r)
    let I : ℝ≥0∞ :=
      (2 : ℝ≥0∞) ^ K r * (2 : ℝ≥0∞)⁻¹ ^ (c + pinnedMeasureScale r)
    have hI : I * T r = 1 := by
      dsimp only [I, T]
      calc
        _ = ((2 : ℝ≥0∞) ^ K r * (2 : ℝ≥0∞)⁻¹ ^ K r) *
          ((2 : ℝ≥0∞) ^ (c + pinnedMeasureScale r) *
            (2 : ℝ≥0∞)⁻¹ ^ (c + pinnedMeasureScale r)) := by ac_rfl
        _ = 1 := by rw [programWeight_cancel, programWeight_cancel, one_mul]
    have hmul := mul_le_mul' (le_refl I) (hb.trans (hcode (W r)))
    change I * (T r * μ (bad r)) ≤ I *
      ((2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞)⁻¹ ^ K r) at hmul
    rw [← mul_assoc, hI, one_mul] at hmul
    have hright : I * ((2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞)⁻¹ ^ K r) =
        (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r := by
      dsimp only [I]
      rw [pow_add]
      calc
        _ = ((2 : ℝ≥0∞) ^ K r * (2 : ℝ≥0∞)⁻¹ ^ K r) *
          (((2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞)⁻¹ ^ c) *
            (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r) := by ac_rfl
        _ = _ := by rw [programWeight_cancel, programWeight_cancel, one_mul, one_mul]
    exact hmul.trans_eq hright
  have hsum : (∑' r, μ (bad r)) ≠ ⊤ :=
    ne_top_of_le_ne_top pinnedMeasureScale_mass.ne (ENNReal.tsum_le_tsum hmass)
  filter_upwards [ae_eventually_notMem hsum] with e he
  intro hidx
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨c + ∑ i ∈ Finset.range N, K i, ?_⟩
  intro r
  by_cases hr : r < N
  · have hk : K r ≤ ∑ i ∈ Finset.range N, K i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (K i)) (Finset.mem_range.mpr hr)
    change K r ≤ oracleComplexity (pointOracle e) (W r) +
      pinnedMeasureScale r + (c + ∑ i ∈ Finset.range N, K i)
    omega
  · have hgood : K r ≤ oracleComplexity (pointOracle e) (W r) +
        (c + pinnedMeasureScale r) := by
      by_contra! h
      let k := oracleComplexity (pointOracle e) (W r)
      have hk : k + (c + pinnedMeasureScale r) ≤ K r := by
        change k + (c + pinnedMeasureScale r) < K r at h
        omega
      have hp : (2 : ℝ≥0∞)⁻¹ ^ K r ≤
          (2 : ℝ≥0∞)⁻¹ ^ (k + (c + pinnedMeasureScale r)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have ht : T r ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
        calc
          _ ≤ (2 : ℝ≥0∞) ^ (c + pinnedMeasureScale r) *
              (2 : ℝ≥0∞)⁻¹ ^ (k + (c + pinnedMeasureScale r)) :=
            mul_le_mul' le_rfl hp
          _ = (2 : ℝ≥0∞)⁻¹ ^ k := by
            rw [pow_add (2 : ℝ≥0∞)⁻¹ k (c + pinnedMeasureScale r)]
            calc
              _ = ((2 : ℝ≥0∞) ^ (c + pinnedMeasureScale r) *
                  (2 : ℝ≥0∞)⁻¹ ^ (c + pinnedMeasureScale r)) *
                    (2 : ℝ≥0∞)⁻¹ ^ k := by ac_rfl
              _ = _ := by rw [programWeight_cancel, one_mul]
      exact (hN r (by omega))
        (ht.trans (directionProgramSection_ge_weight n j e hidx (W r)))
    change K r ≤ oracleComplexity (pointOracle e) (W r) +
      pinnedMeasureScale r + (c + ∑ i ∈ Finset.range N, K i)
    omega

/-- Countably many numerical evaluator indices suffice to give almost
everywhere noninterference for any specified sequence of words.
The coding constant is allowed to depend on the direction. -/
theorem directionProgramWord_ae (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ univ ≤ 1)
    (hls : ∀ j, IsLSCIn (∅ : Set ℕ) (fun w _ => directionProgramMass n μ j w))
    (W : ℕ → BitString) :
    ∀ᵐ e ∂μ, ∃ C : ℕ, ∀ r : ℕ, oracleComplexity (∅ : Set ℕ) (W r) ≤
      oracleComplexity (pointOracle e) (W r) + pinnedMeasureScale r + C := by
  have hj (j : ℕ) : ∀ᵐ e ∂μ, directionProgramIndex n j e →
      ∃ C : ℕ, ∀ r : ℕ, oracleComplexity (∅ : Set ℕ) (W r) ≤
        oracleComplexity (pointOracle e) (W r) + pinnedMeasureScale r + C := by
    obtain ⟨c, hc⟩ := directionProgramMass_coding n μ hμ j (hls j)
    exact directionProgramWord_ae_at_index n μ j c W hc
  have hall := ae_all_iff.mpr hj
  filter_upwards [hall] with e he
  obtain ⟨j, hidx⟩ := exists_directionProgramIndex n e
  exact he j hidx

/-- The Euclidean grid comparison transports word noninterference
to the first precision inequality of Lutz--Stull, Theorem 4.4. -/
theorem directionPrecisionComplexity_ae_of_programMass (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ univ ≤ 1)
    (hls : ∀ j, IsLSCIn (∅ : Set ℕ) (fun w _ => directionProgramMass n μ j w))
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ e ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (directionPrecisionComplexity n (∅ : Set ℕ) z r : ℝ) ≤
      (directionPrecisionComplexity n (pointOracle e) z r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let W (r : ℕ) := rationalEuclideanVectorCode n (realDyadicGrid z r)
  obtain ⟨a, ha⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv (∅ : Set ℕ) n
  filter_upwards [directionProgramWord_ae n μ hμ hls W] with e he
  obtain ⟨c, hc⟩ := he
  obtain ⟨b, hb⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv (pointOracle e) n
  refine ⟨12 + |a| + |b| + (c : ℝ),
    by linarith [abs_nonneg a, abs_nonneg b, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)], ?_⟩
  intro r
  have hword : (oracleComplexity (∅ : Set ℕ) (W r) : ℝ) ≤
      (oracleComplexity (pointOracle e) (W r) : ℝ) +
        (pinnedMeasureScale r : ℝ) + (c : ℝ) := by exact_mod_cast hc r
  have h₁ := (ha z r).1
  have h₂ := (hb z r).2
  change (directionPrecisionComplexity n (∅ : Set ℕ) z r : ℝ) ≤
    (oracleComplexity (∅ : Set ℕ) (W r) : ℝ) +
      4 * Real.logb 2 ((r : ℝ) + 2) + a at h₁
  change (oracleComplexity (pointOracle e) (W r) : ℝ) ≤
    (directionPrecisionComplexity n (pointOracle e) z r : ℝ) +
      4 * Real.logb 2 ((r : ℝ) + 2) + b at h₂
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hscale := pinnedMeasureScale_log r
  have hcoeff :
      10 * Real.logb 2 ((r : ℝ) + 2) ≤
      (12 + |a| + |b| + (c : ℝ)) * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg a, abs_nonneg b, Nat.cast_nonneg (α := ℝ) c]) hlog
  linarith only [h₁, h₂, hword, hscale, hcoeff, le_abs_self a, le_abs_self b]

/-- A countable family of subprobability sampling laws suffices.
Only null-set domination is needed; their densities need not be
computed relative to the Hausdorff surface measure. -/
theorem sphericalDirectionIndependence_ae_of_samplingLaws
    (n : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin n))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ i, μ i univ ≤ 1)
    (hls : ∀ i j, IsLSCIn (∅ : Set ℕ)
      (fun w _ => directionProgramMass n (μ i) j w))
    (hnull : ∀ S : Set (EuclideanSpace ℝ (Fin n)),
      (∀ i, μ i S = 0) → directionSurfaceMeasure n S = 0) :
    ∀ᵐ e ∂directionSurfaceMeasure n, IsSphericalDirectionIndependent n z e := by
  let P (e : EuclideanSpace ℝ (Fin n)) := ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
    (directionPrecisionComplexity n (∅ : Set ℕ) z r : ℝ) ≤
      (directionPrecisionComplexity n (pointOracle e) z r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C
  have hP : ∀ᵐ e ∂directionSurfaceMeasure n, P e := by
    apply ae_iff.mpr
    apply hnull
    intro i
    exact ae_iff.mp
      (directionPrecisionComplexity_ae_of_programMass n (μ i) (hμ i) (hls i) z)
  obtain ⟨B, hB, hsecond⟩ := directionConditionedComplexity_ae n hn z
  filter_upwards [hP, hsecond] with e he ⟨D, hD, hret⟩
  obtain ⟨A, hA, hfirst⟩ := he
  refine ⟨A + B + D, by linarith, ?_⟩
  intro r
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have h₁ := mul_le_mul_of_nonneg_right
    (show A ≤ A + B + D by linarith) hl
  have h₂ := mul_le_mul_of_nonneg_right
    (show B ≤ A + B + D by linarith) hl
  constructor
  · linarith only [hfirst r, h₁, hB, hD]
  · linarith only [hret r, h₂, hA, hB]

end Kolmogorov.PointToSet
