/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedCoverStreamExists
import EffectiveDimension.Gauge.GaugedPointOrder
import EffectiveDimension.Gauge.GaugedPrecisionSampling
import EffectiveDimension.Gauge.GaugedSampledCover

/-! # Gauged Hausdorff point-to-set with diameter-compatible precisions -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- For every oracle, the classical gauged Hausdorff dimension is at most
the supremum of lower gauged point dimensions, assuming the precision
weights also control diameters of radius balls. This is the corrected
reverse inequality for Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
theorem gaugedHausdorff_le_sup_of_radiusCompatible
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X) :
    gaugedHausdorffDimension φ E ≤ ⨆ x ∈ E, gaugedPointDimension P φ A x := by
  by_contra! h
  obtain ⟨t,ht,hsupt,hHaus⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨s,hs,hsup,hst⟩ := ENNReal.lt_iff_exists_real_btwn.mp hsupt
  have hspos : 0 < s := ENNReal.ofReal_pos.mp
    (bot_lt_of_lt hsup)
  have hst' : s < t := lt_of_not_ge fun hab =>
    (not_le_of_gt hst) (ENNReal.ofReal_le_ofReal hab)
  let si : PositiveGaugeIndex := ⟨s, hspos⟩
  let ti : PositiveGaugeIndex := ⟨t, hspos.trans hst'⟩
  have hsample (x : X) (hx : x ∈ E) :
      ∃ᶠ k : ℕ in Filter.atTop, gaugedPointMass P φ A x si (α.alpha si k : ℝ) ≤ 1 := by
    have hk : gaugedPointDimension P φ A x ≤ ⨆ x ∈ E, gaugedPointDimension P φ A x :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hz := gaugedPointZero_of_dimension_lt P φ A x si (hk.trans_lt hsup)
    exact (gaugedPointZero_precisionFamily_frequently_lt P φ α A x si hz zero_lt_one).mono
      fun _ hm => hm.le
  have hz := gaugedHausdorffMeasure_zero_of_sampled_mass P φ α hα A E
    (s := si) (t := ti) hst' hsample
  exact (not_le_of_gt hHaus) (gaugedHausdorffDimension_le_of_zero φ E ti hz)

/-- The gauged Hausdorff dimension is the infimum of the oracle
suprema, and this infimum is attained, when the precision family
controls actual diameters. Lutz–Lutz–Mayordomo (2023), Theorem 4.1
with the additional radius compatibility condition. -/
theorem gaugedHausdorff_pointToSet_of_radiusCompatible
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (E : Set X) :
    (gaugedHausdorffDimension φ E = ⨅ A : Set ℕ, ⨆ x ∈ E, gaugedPointDimension P φ A x) ∧
      ∃ A : Set ℕ, (⨆ x ∈ E, gaugedPointDimension P φ A x) = gaugedHausdorffDimension φ E := by
  have hl := fun A => gaugedHausdorff_le_sup_of_radiusCompatible P φ α hα A E
  obtain ⟨A,ha⟩ := gaugedHausdorff_achieving P φ E
  exact ⟨(le_iInf hl).antisymm ((iInf_le _ A).trans ha), A, ha.antisymm (hl A)⟩

end Kolmogorov.PointToSet
