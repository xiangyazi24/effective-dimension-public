/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleProjection
import EffectiveDimension.Projections.OptimalOracleMeasureRetention
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Optimal Hausdorff oracles from cofinal support measures -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology RealInnerProductSpace

abbrev commonMeasureRetention {X : Type*} [MetricSpace X] (P : Presentation X)
    (B J : Set ℕ) (y : X) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (precisionComplexityNat P B y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P (oracleJoin B J) y (dyadicRadius r) : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) + c

/-- A probability-measure retention theorem on a presentation provides
an extension of any base oracle whose precision information survives
joining each arbitrary auxiliary oracle, almost everywhere. -/
def PrecisionRetentionOnSubprobabilities {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Presentation X) : Prop :=
  ∀ (μ : Measure X), μ Set.univ ≤ 1 → ∀ A : Set ℕ,
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, commonMeasureRetention P B J y

theorem commonMeasureRetention_mixture {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Presentation X) (hRetain : PrecisionRetentionOnSubprobabilities P)
    {ι : Type*} [Encodable ι] (ν : ι → Measure X)
    (hfinite : ∀ i, ν i Set.univ ≠ ⊤) (hpos : ∀ i, ν i Set.univ ≠ 0) (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ (J : Set ℕ) (i : ι), ∀ᵐ y ∂ν i, commonMeasureRetention P B J y := by
  let w (i : ι) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ (Encodable.encode i + 1)
  let coeff (i : ι) : ℝ≥0∞ := w i * (ν i Set.univ)⁻¹
  let μ : Measure X := Measure.sum (fun i => coeff i • ν i)
  have hw : (∑' i, w i) ≤ 1 := by
    calc
      _ ≤ ∑' n : ℕ, (2:ℝ≥0∞)⁻¹ ^ (n + 1) :=
        ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective _
      _ = 1 := by
        simp only [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hμ : μ Set.univ ≤ 1 := by
    change Measure.sum (fun i => coeff i • ν i) Set.univ ≤ 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine le_trans (le_of_eq ?_) hw
    congr 1
    funext i
    simp only [Measure.smul_apply, smul_eq_mul, coeff, mul_assoc]
    rw [ENNReal.inv_mul_cancel (hpos i) (hfinite i), mul_one]
  obtain ⟨B,hAB,hB⟩ := hRetain μ hμ A
  refine ⟨B,hAB,fun J i => ?_⟩
  have hc (i : ι) : coeff i ≠ 0 :=
    mul_ne_zero (by simp [w]) (ENNReal.inv_ne_zero.mpr (hfinite i))
  have hdom : ν i ≪ μ :=
    (Measure.AbsolutelyContinuous.rfl.smul_right (hc i)).trans
      (Measure.absolutelyContinuous_of_le (Measure.le_sum (fun j => coeff j • ν j) i))
  exact hdom.ae_le (hB J)

theorem commonMeasureRetention_eventually_linear
    {X : Type*} [MetricSpace X] (P : Presentation X)
    {B J : Set ℕ} {y : X} (h : commonMeasureRetention P B J y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P (oracleJoin B J) y (dyadicRadius r) : ℝ) +
          ε * (r : ℝ) := by
  obtain ⟨c,_,R,hR⟩ := h
  filter_upwards [eventually_ge_atTop R, projectionScale_log_error_eventually c c hε] with r hr hlog
  linarith only [hR r hr, hlog]

/-- Cofinal support measures give almost-everywhere point dimension
at least any chosen positive rational exponent below the Hausdorff
dimension, uniformly in the sense that the measure is chosen before
the oracle. -/
def HasCofinalPointDimensionMeasures {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Presentation X) (E : Set X) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < dimH E →
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, ENNReal.ofReal (q : ℝ) ≤ (staticPointDimensions P J y).1

/-- A nonempty set of finite Hausdorff dimension has an optimal oracle
whenever it has cofinal point-dimension measures and the presentation
supports probability-measure precision retention. The single oracle is
obtained from a countable positive mixture of the chosen measures. -/
theorem exists_optimalHausdorffOracle_of_cofinalMeasures
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Presentation X) (E : Set X) (hne : E.Nonempty) (hfin : dimH E ≠ ⊤)
    (hcores : HasCofinalPointDimensionMeasures P E)
    (hRetain : PrecisionRetentionOnSubprobabilities P) :
    ∃ B : Set ℕ, OptimalHausdorffOracle P E B := by
  classical
  obtain ⟨z,hz⟩ := hne
  let T := {t : ℚ // 0 < (t:ℝ) ∧ ENNReal.ofReal (t:ℝ) < dimH E}
  have hs (q : T) : ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, ENNReal.ofReal (q.1 : ℝ) ≤ (staticPointDimensions P J y).1 :=
    hcores q.1 q.2.1 q.2.2
  choose μ hμfinite hμzero hμsupport hμdim using hs
  let ν : Option T → Measure X := fun i => match i with
    | none => Measure.dirac z
    | some q => μ q
  have hνfin : ∀ i, ν i Set.univ ≠ ⊤ := by
    intro i
    cases i with
    | none => simp [ν]
    | some q =>
      let _ : IsFiniteMeasure (μ q) := hμfinite q
      exact (measure_lt_top (μ q) Set.univ).ne
  have hνpos : ∀ i, ν i Set.univ ≠ 0 := by
    intro i
    cases i with
    | none => simp [ν]
    | some q =>
      exact fun h => hμzero q (Measure.measure_univ_eq_zero.mp h)
  obtain ⟨A,hA⟩ := hausdorffAchievingOracle P E
  obtain ⟨B,hAB,hB⟩ := commonMeasureRetention_mixture P hRetain ν hνfin hνpos A
  refine ⟨B,⟨le_antisymm
    (hausdorffAchievingOracle_stable P E A B hA hAB)
    (hausdorffLeSupPointDimension P E B),?_⟩⟩
  intro J ε hε
  by_cases hsmall : dimH E ≤ ENNReal.ofReal ε
  · have hdirac : ∀ᵐ y ∂(Measure.dirac z), commonMeasureRetention P B J y := hB J none
    have hzr : commonMeasureRetention P B J z := by
      rw [ae_dirac_eq] at hdirac
      exact hdirac
    exact ⟨z,hz,hsmall.trans (le_add_left le_rfl),commonMeasureRetention_eventually_linear P hzr hε⟩
  · let d := (dimH E).toReal
    have hd : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hfin
    have hεd : ε < d := by
      have hh : ENNReal.ofReal ε < ENNReal.ofReal d := by rw [hd]; exact lt_of_not_ge hsmall
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 hh
    obtain ⟨q,hqL,hqU⟩ := exists_rat_btwn (show d-ε < d by linarith)
    have hqpos : 0 < (q:ℝ) := by linarith
    let i : T := ⟨q,hqpos,by
      rw [← hd]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hqpos.le).2 hqU⟩
    have hmem : ∀ᵐ y ∂μ i, y ∈ E := ae_iff.mpr (hμsupport i)
    have hevent : ∀ᵐ y ∂μ i,
        (y ∈ E ∧ ENNReal.ofReal (q : ℝ) ≤
          (staticPointDimensions P (oracleJoin B J) y).1) ∧
        commonMeasureRetention P B J y :=
      (hmem.and (hμdim i (oracleJoin B J))).and (hB J (some i))
    let _ : NeZero (μ i) := ⟨hμzero i⟩
    obtain ⟨y,⟨hyE,hyD⟩,hyR⟩ := hevent.exists
    refine ⟨y,hyE,?_,commonMeasureRetention_eventually_linear P hyR hε⟩
    calc
      dimH E = ENNReal.ofReal (d-ε) + ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hεd.le) hε.le, sub_add_cancel, hd]
      _ ≤ (staticPointDimensions P (oracleJoin B J) y).1 +
          ENNReal.ofReal ε := by
        exact add_le_add ((ENNReal.ofReal_le_ofReal hqL.le).trans hyD) le_rfl

/-- A nonempty Euclidean set with cofinal support measures admits an
optimal Hausdorff oracle. The required measure retention is the checked
Euclidean coding theorem, not an extra premise. -/
theorem exists_optimalHausdorffOracle_euclidean_of_cofinalMeasures
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (hcores : HasCofinalPointDimensionMeasures (euclideanPresentation n) E) :
    ∃ B : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E B :=
  exists_optimalHausdorffOracle_of_cofinalMeasures (euclideanPresentation n)
    E hne (Real.dimH_ne_top E) hcores (euclideanProbabilityMeasure_precisionRetention n)

/-- The scalar Euclidean projection theorem from cofinal support measures,
in ambient dimension at least two. The theorem does not require the
source set to be analytic. -/
theorem projectionDimH_ae_of_cofinalMeasures (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (2+n))))
    (hcores : HasCofinalPointDimensionMeasures (euclideanPresentation (2+n)) E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n+1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (2+n)))).restrict (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  by_cases h : E.Nonempty
  · obtain ⟨B,hB⟩ := exists_optimalHausdorffOracle_euclidean_of_cofinalMeasures
      (2+n) E h hcores
    exact stullProjection_dimH_ae_of_optimalHausdorffOracle n E B hB
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h]

end Kolmogorov.PointToSet
