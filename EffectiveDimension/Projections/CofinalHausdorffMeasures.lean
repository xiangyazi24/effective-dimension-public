/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleCofinalMeasures
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff-null measures and the cofinal support measure criterion -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped NNReal ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- If every set of Hausdorff dimension below `t` is null for a measure,
then its almost-everywhere lower effective dimension is at least `t`,
relative to any oracle. No measurability of the point-dimension sublevel
sets is necessary for this argument. -/
theorem ae_pointDimension_ge_of_hausdorffNull
    (P : Presentation X) (μ : Measure X) (t : ℝ≥0)
    (hNull : ∀ S : Set X, dimH S < (t : ℝ≥0∞) → μ S = 0) (A : Set ℕ) :
    ∀ᵐ y ∂μ, (t : ℝ≥0∞) ≤ (staticPointDimensions P A y).1 := by
  let D (y : X) := (staticPointDimensions P A y).1
  let S (q : ℚ) := {y : X | D y ≤ ENNReal.ofReal (q : ℝ) ∧
    ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)}
  have hS (q : ℚ) : μ (S q) = 0 := by
    by_cases hq : ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)
    · apply hNull
      calc
        dimH (S q) ≤ ⨆ y ∈ S q, D y := hausdorffLeSupPointDimension P (S q) A
        _ ≤ ENNReal.ofReal (q : ℝ) := iSup_le fun y => iSup_le fun hy => hy.1
        _ < _ := hq
    · have he : S q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hq hy.2
      rw [he,measure_empty]
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr hS)
  intro y hy
  have hy' : D y < (t : ℝ≥0∞) := lt_of_not_ge hy
  have hyfin : D y ≠ ⊤ := ne_top_of_lt hy'
  have hyr : (D y).toReal < (t : ℝ) := by
    simpa only [ENNReal.coe_toReal] using (ENNReal.toReal_lt_toReal hyfin ENNReal.coe_ne_top).mpr hy'
  obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn hyr
  refine Set.mem_iUnion.mpr ⟨q,?_⟩
  change D y ≤ ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)
  constructor
  · rw [← ENNReal.ofReal_toReal hyfin]
    exact ENNReal.ofReal_le_ofReal hq₀.le
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (ENNReal.toReal_nonneg.trans hq₀.le)).mpr hq₁

variable [BorelSpace X]

/-- Absolute continuity with respect to Hausdorff measure ensures
the lower effective dimension at the same exponent almost everywhere
for every chosen oracle. -/
theorem ae_pointDimension_ge_of_hausdorff_absolutelyContinuous
    (P : Presentation X) (μ : Measure X) (t : ℝ≥0)
    (hμ : μ ≪ Measure.hausdorffMeasure (t : ℝ)) (A : Set ℕ) :
    ∀ᵐ y ∂μ, (t : ℝ≥0∞) ≤ (staticPointDimensions P A y).1 :=
  ae_pointDimension_ge_of_hausdorffNull P μ t
    (fun _ hS => measure_zero_of_dimH_lt hμ hS) A

/-- A family of finite positive measures supported on `E`, each
absolutely continuous with respect to Hausdorff measure at its
subcritical exponent, gives the cofinal support measure criterion. -/
theorem hasCofinalPointDimensionMeasures_of_hausdorff_absolutelyContinuous
    (P : Presentation X) (E : Set X)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < dimH E →
      ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
        μ ≪ Measure.hausdorffMeasure (q : ℝ)) :
    HasCofinalPointDimensionMeasures P E := by
  intro q hq hqE
  obtain ⟨μ,hfinite,hzero,hsupport,hac⟩ := h q hq hqE
  let t := Real.toNNReal (q : ℝ)
  have ht : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.le
  have ht' : (t : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := rfl
  refine ⟨μ,hfinite,hzero,hsupport,fun A => ?_⟩
  rw [← ht']
  exact ae_pointDimension_ge_of_hausdorff_absolutelyContinuous P μ t (ht ▸ hac) A

/-- Finite positive Hausdorff-measure subsets suffice for cofinal
support measures. Thus a finite-positive compact extraction theorem
can be used directly, without a separate measure construction. -/
theorem hasCofinalPointDimensionMeasures_of_hausdorff_subsets
    (P : Presentation X) (E : Set X)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < dimH E →
      ∃ K ⊆ E, MeasurableSet K ∧
        0 < Measure.hausdorffMeasure (q : ℝ) K ∧
        Measure.hausdorffMeasure (q : ℝ) K < ⊤) :
    HasCofinalPointDimensionMeasures P E := by
  apply hasCofinalPointDimensionMeasures_of_hausdorff_absolutelyContinuous P E
  intro q hq hqE
  obtain ⟨K,hKE,hK,hpos,hfin⟩ := h q hq hqE
  let ν := Measure.hausdorffMeasure (q : ℝ) (X := X)
  let μ := ν.restrict K
  have hμ : μ Set.univ = ν K := by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  refine ⟨μ,⟨hμ.trans_lt hfin⟩,?_,?_,Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  · intro hzero
    exact hpos.ne' (hμ.symm.trans (by simp [hzero]))
  · rw [show μ = ν.restrict K from rfl, Measure.restrict_apply' hK]
    have he : Eᶜ ∩ K = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => hx.1 (hKE hx.2)
    rw [he,measure_empty]

end Kolmogorov.PointToSet
