/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullOuterMeasureRetention
import Mathlib.MeasureTheory.OuterMeasure.OfFunction

/-!
# Packing outer measure and its dimension threshold

Stull, Optimal Oracles for Point-to-Set Principles, Section 2.1
and Theorem 39. Use the specified-radius packing convention of
the classical packing point-to-set principle.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

private theorem stull_packingPremeasure_empty (s : ℝ) :
    metricPackingPremeasure (∅ : Set X) s = 0 := by
  apply le_antisymm _ bot_le
  refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
  unfold metricPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  have he : F = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha =>
    (Set.notMem_empty _ (hF.1.2.1 a ha).1)
  subst F
  simp [metricPackingSum]

/-- The specified-radius packing outer measure is an actual
outer measure, by countable covering regularization. -/
noncomputable def stullPackingMeasure (s : ℝ) : OuterMeasure X :=
  OuterMeasure.ofFunction (fun S : Set X => metricPackingPremeasure S s)
    (stull_packingPremeasure_empty s)

/-- Evaluation of the outer measure agrees with the packing
outer envelope used by the point-to-set principle. -/
theorem stullPackingMeasure_apply (s : ℝ) (S : Set X) :
    stullPackingMeasure s S = metricPackingOuterMeasure S s := rfl

private theorem stull_packingPremeasure_anti_exponent (S : Set X)
    {s t : ℝ} (hst : s ≤ t) :
    metricPackingPremeasure S t ≤ metricPackingPremeasure S s := by
  unfold metricPackingPremeasure
  refine le_iInf fun δ => le_iInf fun hδ => ?_
  let d := min δ (1 / 2 : ℝ)
  have hd : 0 < d := lt_min hδ (by norm_num)
  refine (iInf_le_of_le d (iInf_le_of_le hd le_rfl)).trans ?_
  unfold metricPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  have hF' : IsMetricPacking S δ F :=
    ⟨hF.1, fun a ha => (hF.2 a ha).trans (min_le_left _ _)⟩
  refine le_trans ?_ (le_iSup_of_le F (le_iSup_of_le hF' le_rfl))
  unfold metricPackingSum
  apply ENNReal.tsum_le_tsum
  intro a
  have hrad : a.val.2 ≤ 1 / 2 := (hF.2 a.val a.property).trans (min_le_right _ _)
  have hbase : ENNReal.ofReal (2 * a.val.2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hrad])
  exact ENNReal.rpow_le_rpow_of_exponent_ge hbase hst

/-- Packing measure decreases as the exponent increases. -/
theorem stullPackingMeasure_anti_exponent (S : Set X)
    {s t : ℝ} (hst : s ≤ t) :
    stullPackingMeasure t S ≤ stullPackingMeasure s S := by
  rw [stullPackingMeasure_apply, stullPackingMeasure_apply]
  unfold metricPackingOuterMeasure
  exact iInf_mono fun Y => iInf_mono fun _ =>
    ENNReal.tsum_le_tsum fun j => stull_packingPremeasure_anti_exponent (Y j) hst

/-- A set strictly below an exponent in packing dimension is
null for the corresponding packing outer measure.
Stull, Theorem 39. -/
theorem stullPackingMeasure_null_of_dim_lt (S : Set X)
    (s : ℝ) (h : metricPackingDimension S < ENNReal.ofReal s) :
    stullPackingMeasure s S = 0 := by
  unfold metricPackingDimension at h
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp h
  obtain ⟨ht₀,ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨htz,ht⟩ := iInf_lt_iff.mp ht
  have hts : t < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht₀).mp ht
  apply le_antisymm _ bot_le
  calc
    stullPackingMeasure s S ≤ stullPackingMeasure t S :=
      stullPackingMeasure_anti_exponent S hts.le
    _ = 0 := (stullPackingMeasure_apply t S).trans htz

end Kolmogorov.PointToSet
