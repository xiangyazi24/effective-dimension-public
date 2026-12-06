/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerHausdorffMassLower

/-!
# Power thresholds for local dimensions

A lower power bound for ball mass controls the extended logarithmic exponent.
Frequent and eventual bounds control the lower and upper local dimensions,
respectively.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

/-- The upper classical local dimension is the limsup of ball exponents
as the positive radius tends to zero. -/
noncomputable def cutlerUpperLocalDimension {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) : ℝ≥0∞ :=
  limsup (cutlerBallExponent μ x) (𝓝[>] (0 : ℝ))

/-- If the mass dominates a positive radius raised to a nonnegative power,
the logarithmic exponent is at most that power. -/
theorem cutlerBallExponent_le_of_rpow_le_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {s : ℝ≥0}
    (h : (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    cutlerBallExponent μ x r ≤ s := by
  have hp : 0 < r ^ (s : ℝ) := Real.rpow_pos_of_pos hr₀ _
  rw [ENNReal.ofReal_rpow_of_pos hr₀] at h
  have hpos : 0 < μ (ball x r) := (ENNReal.ofReal_pos.mpr hp).trans_le h
  have hfin : μ (ball x r) ≠ ⊤ := measure_ne_top _ _
  have hm : 0 < (μ (ball x r)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have hpow : r ^ (s : ℝ) ≤ (μ (ball x r)).toReal := by
    have hh := ENNReal.toReal_mono hfin h
    rwa [ENNReal.toReal_ofReal hp.le] at hh
  have hlog : (s : ℝ) * Real.log r ≤ Real.log (μ (ball x r)).toReal := by
    have hh := Real.log_le_log hp hpow
    rwa [Real.rpow_def_of_pos hr₀, Real.log_exp, mul_comm] at hh
  have hdiv : Real.log (μ (ball x r)).toReal / Real.log r ≤ (s : ℝ) :=
    (div_le_iff_of_neg (Real.log_neg hr₀ hr₁)).mpr hlog
  rw [cutlerBallExponent, ite_eq_right hpos.ne', ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hdiv

/-- A frequent exact power lower mass bound controls the lower dimension. -/
theorem cutlerLowerLocalDimension_le_of_frequently_rpow_le_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X) {s : ℝ≥0}
    (h : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    cutlerLowerLocalDimension μ x ≤ s := by
  apply liminf_le_of_frequently_le'
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
  exact (h.and_eventually (hpos.and hsmall)).mono fun r hr =>
    cutlerBallExponent_le_of_rpow_le_mass μ x hr.2.1 hr.2.2 hr.1

/-- An eventual exact power lower mass bound controls the upper dimension. -/
theorem cutlerUpperLocalDimension_le_of_eventually_rpow_le_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X) {s : ℝ≥0}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    cutlerUpperLocalDimension μ x ≤ s := by
  apply limsup_le_of_le (by isBoundedDefault)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
  exact (h.and (hpos.and hsmall)).mono fun r hr =>
    cutlerBallExponent_le_of_rpow_le_mass μ x hr.2.1 hr.2.2 hr.1

/-- A strict upper local-dimension bound guarantees the corresponding
power lower bound at all sufficiently small positive radii. -/
theorem eventually_rpow_le_mass_of_cutlerUpperLocalDimension_lt {X : Type*}
    [MetricSpace X] [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {s : ℝ≥0} (h : cutlerUpperLocalDimension μ x < s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r) := by
  have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), cutlerBallExponent μ x r < (s : ℝ≥0∞) :=
    eventually_lt_of_limsup_lt (h := h)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
  exact (hlt.and (hpos.and hsmall)).mono fun r hr =>
    rpow_le_ball_mass_of_cutlerBallExponent_lt μ x hr.2.1 hr.2.2 hr.1

/-- Small-diameter covers with an arbitrarily small total
power budget exist when the corresponding Hausdorff measure is zero.
The cover sets themselves need not be measurable. -/
theorem exists_cutler_diameter_cover {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) {s : ℝ} (hs : 0 < s) (hE : μH[s] E = 0)
    {δ ε : ℝ≥0∞} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : ℕ → Set X, E ⊆ (⋃ n, t n) ∧
      (∀ n, ediam (t n) ≤ δ) ∧ (∑' n, ediam (t n) ^ s) < ε := by
  have h :
      (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) < ε :=
    calc
      _ ≤ μH[s] E := by
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂ (f := fun r (_ : 0 < r) =>
          ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
            ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) δ hδ
      _ = 0 := hE
      _ < ε := hε
  obtain ⟨t, ht, hc, hm⟩ := by simpa only [iInf_lt_iff] using h
  refine ⟨t, ht, hc, ?_⟩
  convert hm using 1
  apply tsum_congr
  intro n
  by_cases hn : (t n).Nonempty
  · simp [hn]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp [hs]

end Kolmogorov.PointToSet
