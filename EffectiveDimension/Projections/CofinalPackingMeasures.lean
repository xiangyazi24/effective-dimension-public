/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleCofinalMeasures
import EffectiveDimension.Projections.OptimalPackingOracle

/-!
# Optimal packing oracles from cofinal support measures

The packing counterpart of `exists_optimalHausdorffOracle_of_cofinalMeasures`.
If below the packing dimension of `E` there are cofinally many finite measures
carried by `E` whose typical points have upper point dimension at least the
exponent, relative to every oracle, then `E` has an optimal packing oracle in
the sense of Stull's Definition 32. A measure for which every set of packing
dimension below `t` is null has this property at exponent `t`.

This is the oracle-theoretic half of Stull, *Optimal Oracles for Point-to-Set
Principles* (arXiv:2101.11152v2), Theorem 39 and Lemma 40, in the measure form
used for the Hausdorff case (Theorem 13 and Corollary 14). The geometric input,
supplying such measures for compact or analytic sets, is separate.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal

/-- Cofinal support measures for upper point dimension below the packing
dimension. The measure is chosen before the oracle. -/
def HasCofinalUpperPointDimensionMeasures {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Presentation X) (E : Set X) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < metricPackingDimension E →
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, ENNReal.ofReal (q : ℝ) ≤ (staticPointDimensions P J y).2

/-- If every set of packing dimension below `t` is null for a measure, then
almost every point has upper point dimension at least `t` relative to any oracle. -/
theorem ae_upperPointDimension_ge_of_packingNull {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (P : Presentation X) (μ : Measure X) (t : ℝ≥0)
    (hNull : ∀ S : Set X, metricPackingDimension S < (t : ℝ≥0∞) → μ S = 0) (A : Set ℕ) :
    ∀ᵐ y ∂μ, (t : ℝ≥0∞) ≤ (staticPointDimensions P A y).2 := by
  let D (y : X) := (staticPointDimensions P A y).2
  let S (q : ℚ) := {y : X | D y ≤ ENNReal.ofReal (q : ℝ) ∧
    ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)}
  have hS (q : ℚ) : μ (S q) = 0 := by
    by_cases hq : ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)
    · apply hNull
      calc
        metricPackingDimension (S q) ≤ ⨆ y ∈ S q, D y := packingLeSupPointDimension P (S q) A
        _ ≤ ENNReal.ofReal (q : ℝ) := iSup_le fun y => iSup_le fun hy => hy.1
        _ < _ := hq
    · have he : S q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hq hy.2
      rw [he, measure_empty]
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr hS)
  intro y hy
  have hy' : D y < (t : ℝ≥0∞) := lt_of_not_ge hy
  have hyfin : D y ≠ ⊤ := ne_top_of_lt hy'
  have hyr : (D y).toReal < (t : ℝ) := by
    simpa only [ENNReal.coe_toReal] using
      (ENNReal.toReal_lt_toReal hyfin ENNReal.coe_ne_top).mpr hy'
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn hyr
  refine Set.mem_iUnion.mpr ⟨q, ?_⟩
  change D y ≤ ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)
  constructor
  · rw [← ENNReal.ofReal_toReal hyfin]
    exact ENNReal.ofReal_le_ofReal hq₀.le
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (le_trans ENNReal.toReal_nonneg hq₀.le)).2 hq₁

/-- Packing-null support measures below the packing dimension give cofinal
upper point-dimension measures. -/
theorem hasCofinalUpperPointDimensionMeasures_of_packingNull {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (P : Presentation X) (E : Set X)
    (h : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < metricPackingDimension E →
      ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
        ∀ S : Set X, metricPackingDimension S < (t : ℝ≥0∞) → μ S = 0) :
    HasCofinalUpperPointDimensionMeasures P E := by
  intro q hq hqE
  let t : ℝ≥0 := Real.toNNReal (q : ℝ)
  have htr : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.le
  have ht : 0 < t := by exact_mod_cast (htr.symm ▸ hq)
  have hof : ENNReal.ofReal (q : ℝ) = (t : ℝ≥0∞) := rfl
  obtain ⟨μ, hfin, hnz, hsupp, hnull⟩ := h t ht (hof ▸ hqE)
  refine ⟨μ, hfin, hnz, hsupp, fun J => ?_⟩
  rw [hof]
  exact ae_upperPointDimension_ge_of_packingNull P μ t hnull J

/-- A nonempty set of finite packing dimension with cofinal upper
point-dimension measures has an optimal packing oracle, once the presentation
supports probability-measure precision retention. The single oracle comes from
a countable positive mixture of the chosen measures.
Stull (arXiv:2101.11152v2), Theorem 39 and Lemma 40, measure form. -/
theorem exists_optimalPackingOracle_of_cofinalMeasures
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Presentation X) (E : Set X) (hne : E.Nonempty)
    (hfin : metricPackingDimension E ≠ ⊤)
    (hcores : HasCofinalUpperPointDimensionMeasures P E)
    (hRetain : PrecisionRetentionOnSubprobabilities P) :
    ∃ B : Set ℕ, OptimalPackingOracle P E B := by
  classical
  obtain ⟨z, hz⟩ := hne
  let T := {t : ℚ // 0 < (t : ℝ) ∧ ENNReal.ofReal (t : ℝ) < metricPackingDimension E}
  have hs (q : T) : ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, ENNReal.ofReal (q.1 : ℝ) ≤ (staticPointDimensions P J y).2 :=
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
    | some q => exact fun h => hμzero q (Measure.measure_univ_eq_zero.mp h)
  obtain ⟨A, hA⟩ := packingAchievingOracle P E
  obtain ⟨B, hAB, hB⟩ := commonMeasureRetention_mixture P hRetain ν hνfin hνpos A
  refine ⟨B, le_antisymm (packingAchievingOracle_stable P E A B hA hAB)
    (packingLeSupPointDimension P E B), ?_⟩
  intro J ε hε
  by_cases hsmall : metricPackingDimension E ≤ ENNReal.ofReal ε
  · have hdirac : ∀ᵐ y ∂(Measure.dirac z), commonMeasureRetention P B J y := hB J none
    have hzr : commonMeasureRetention P B J z := by
      rw [ae_dirac_eq] at hdirac
      exact hdirac
    exact ⟨z, ⟨hz, commonMeasureRetention_eventually_linear P hzr hε⟩,
      hsmall.trans (le_add_left le_rfl)⟩
  · let d := (metricPackingDimension E).toReal
    have hd : ENNReal.ofReal d = metricPackingDimension E := ENNReal.ofReal_toReal hfin
    have hεd : ε < d := by
      have hh : ENNReal.ofReal ε < ENNReal.ofReal d := by
        rw [hd]; exact lt_of_not_ge hsmall
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 hh
    obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn (show d - ε < d by linarith)
    have hqpos : 0 < (q : ℝ) := by linarith
    let i : T := ⟨q, hqpos, by
      rw [← hd]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hqpos.le).2 hqU⟩
    have hmem : ∀ᵐ y ∂μ i, y ∈ E := ae_iff.mpr (hμsupport i)
    have hevent : ∀ᵐ y ∂μ i,
        (y ∈ E ∧ ENNReal.ofReal (q : ℝ) ≤
          (staticPointDimensions P (oracleJoin B J) y).2) ∧
        commonMeasureRetention P B J y :=
      (hmem.and (hμdim i (oracleJoin B J))).and (hB J (some i))
    let _ : NeZero (μ i) := ⟨hμzero i⟩
    obtain ⟨y, ⟨hyE, hyD⟩, hyR⟩ := hevent.exists
    refine ⟨y, ⟨hyE, commonMeasureRetention_eventually_linear P hyR hε⟩, ?_⟩
    calc
      metricPackingDimension E = ENNReal.ofReal (d - ε) + ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hεd.le) hε.le, sub_add_cancel, hd]
      _ ≤ (staticPointDimensions P (oracleJoin B J) y).2 + ENNReal.ofReal ε :=
        add_le_add ((ENNReal.ofReal_le_ofReal hqL.le).trans hyD) le_rfl

/-- Euclidean form: the retention premise is the checked coding theorem. -/
theorem exists_optimalPackingOracle_euclidean_of_cofinalMeasures
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (hfin : metricPackingDimension E ≠ ⊤)
    (hcores : HasCofinalUpperPointDimensionMeasures (euclideanPresentation n) E) :
    ∃ B : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E B :=
  exists_optimalPackingOracle_of_cofinalMeasures (euclideanPresentation n)
    E hne hfin hcores (euclideanProbabilityMeasure_precisionRetention n)

end Kolmogorov.PointToSet
