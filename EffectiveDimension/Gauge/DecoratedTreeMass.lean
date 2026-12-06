/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import KolmogorovMathlib.MonotoneComplexity.CylinderMass
import KolmogorovMathlib.AlgorithmicRandomness.EffectiveNull

/-! # Hausdorff mass bound from separated binary ends -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Filter
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem binaryEnd_outerMeasure_le_cylinder
    (f : CantorSeq → X) (U : Set X) (a : CantorSeq) (n : ℕ)
    (h : ∀ b, f b ∈ U → ∀ i < n, a i = b i) :
    OuterMeasure.map f uniformMeasure.toOuterMeasure U ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [OuterMeasure.map_apply, Measure.coe_toOuterMeasure]
  calc
    uniformMeasure (f ⁻¹' U) ≤ uniformMeasure (cantorCylinder (cantorPrefix a n)) := by
      apply measure_mono
      intro b hb i hi
      have hin : i < n := by simpa using hi
      rw [cantorPrefix_getElem a n i hi]
      exact (h b hb i hin).symm
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [uniformMeasure_cantorCylinder, cantorPrefix_length]

/-- A binary-end embedding with first-difference distance at least
`2/(n+1)` has positive Hausdorff measure for the critical fast gauge.
The outer measure pushforward controls arbitrary cover pieces, with no
measurability assumption on individual pieces. Lutz–Lutz–Mayordomo
(2023), §4.1, actual-diameter counterexample. -/
theorem binaryEnds_gaugedHausdorffMeasure_pos
    (f : CantorSeq → X) (φ : GaugeFamily) (s : PositiveGaugeIndex)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (hweight : ∀ n : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ (n+1) ≤
        (φ.gaugeAt s).weight (ENNReal.ofReal (2 / ((n : ℝ) + 1)))) :
    0 < gaugedHausdorffMeasure φ s (Set.range f) := by
  classical
  let μ := OuterMeasure.map f uniformMeasure.toOuterMeasure
  let ν := (2 : ℝ≥0∞)⁻¹ • μ
  have hbound (U : Set X) : ν U ≤ (φ.gaugeAt s).weight (ediam U) := by
    by_cases hdiff : ∃ n : ℕ, ∃ a b : CantorSeq, f a ∈ U ∧ f b ∈ U ∧ a n ≠ b n
    · let n := Nat.find hdiff
      obtain ⟨a,b,ha,hb,hab⟩ := Nat.find_spec hdiff
      have hp (c : CantorSeq) (hc : f c ∈ U) (i : ℕ) (hi : i < n) :
          a i = c i := by
        by_contra h
        exact Nat.find_min hdiff hi ⟨a,c,ha,hc,h⟩
      have he : ENNReal.ofReal (2 / ((n : ℝ) + 1)) ≤ ediam U := by
        exact (ENNReal.ofReal_le_ofReal (hsep a b n (hp b hb) hab)).trans
          (by simpa only [edist_dist] using edist_le_ediam_of_mem ha hb)
      have hμ := binaryEnd_outerMeasure_le_cylinder f U a n hp
      change (2 : ℝ≥0∞)⁻¹ * μ U ≤ _
      refine (mul_le_mul_right hμ _).trans ?_
      rw [← pow_succ']
      exact (hweight n).trans ((φ.gaugeAt s).mono he)
    · have hz : μ U = 0 := by
        by_cases hne : (f ⁻¹' U).Nonempty
        · obtain ⟨a,ha⟩ := hne
          have he (n : ℕ) : μ U ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
            apply binaryEnd_outerMeasure_le_cylinder f U a n
            intro b hb i hi
            by_contra h
            exact hdiff ⟨i,a,b,ha,hb,h⟩
          apply le_antisymm _ bot_le
          have ht : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
            ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht he
        · change uniformMeasure (f ⁻¹' U) = 0
          rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      change (2 : ℝ≥0∞)⁻¹ * μ U ≤ _
      simp [hz]
  have hν : ν ≤ OuterMeasure.mkMetric (φ.gaugeAt s).weight :=
    OuterMeasure.le_mkMetric _ ν 1 (by norm_num) (fun U _ => hbound U)
  have hmass : ν (Set.range f) = (2 : ℝ≥0∞)⁻¹ := by
    change (2 : ℝ≥0∞)⁻¹ * uniformMeasure (f ⁻¹' Set.range f) = _
    simp
  have h := hν (Set.range f)
  rw [hmass, OuterMeasure.coe_mkMetric] at h
  exact lt_of_lt_of_le (by norm_num) h

/-- Positive critical measure for the binary ends gives a classical
dimension lower bound. Lutz–Lutz–Mayordomo (2023), §4.1,
actual-diameter counterexample. -/
theorem binaryEnds_le_gaugedHausdorffDimension
    (f : CantorSeq → X) (φ : GaugeFamily) (s : PositiveGaugeIndex)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (hweight : ∀ n : ℕ,
      (2 : ℝ≥0∞)⁻¹ ^ (n+1) ≤
        (φ.gaugeAt s).weight (ENNReal.ofReal (2 / ((n : ℝ) + 1)))) :
    ENNReal.ofReal s.1 ≤ gaugedHausdorffDimension φ (Set.range f) := by
  have hp := binaryEnds_gaugedHausdorffMeasure_pos f φ s hsep hweight
  have hne : Set.range f ≠ ∅ := (Set.range_nonempty f).ne_empty
  rw [gaugedHausdorffDimension, ite_eq_right hne]
  refine le_iInf fun t => le_iInf fun ht => ?_
  by_cases h : s.1 ≤ t.1
  · exact ENNReal.ofReal_le_ofReal h
  · exact ((ne_of_gt hp) (gaugedHausdorffMeasure_zero_mono φ (lt_of_not_ge h) _ ht)).elim

end Kolmogorov.PointToSet
