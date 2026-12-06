/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Gauge families and generalized Hausdorff measures

The diameter weights and precision families of Lutz, Lutz, and
Mayordomo, "Extending the Reach of the Point-to-Set Principle",
§§2–4. Antitonicity is not part of the paper's definition of a
precision family.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- Positive gauge parameters of Lutz–Lutz–Mayordomo, §2. -/
abbrev PositiveGaugeIndex := {s : ℝ // 0 < s}

/-- A continuous, nondecreasing gauge extended to infinite diameters,
as in Lutz–Lutz–Mayordomo, §2. -/
structure Gauge where
  weight : ℝ≥0∞ → ℝ≥0∞
  zero : weight 0 = 0
  mono : Monotone weight
  pos_finite : ∀ r : ℝ≥0∞, 0 < r → r < ⊤ →
    0 < weight r ∧ weight r < ⊤
  continuous_finite : ContinuousOn weight {r : ℝ≥0∞ | r < ⊤}
  top : weight ⊤ = ⊤

/-- A cross-parameter gauge family, Lutz–Lutz–Mayordomo, §2.
The small-multiplier form of little-o includes radius zero, where
both weights vanish. It is equivalent to the positive-radius quotient
limit for strictly positive finite gauge weights. -/
structure GaugeFamily where
  gaugeAt : PositiveGaugeIndex → Gauge
  little_o : ∀ s t : PositiveGaugeIndex, s.1 < t.1 →
    ∀ c : ℝ≥0, 0 < c →
      (gaugeAt t).weight ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
        (fun r => (c : ℝ≥0∞) * (gaugeAt s).weight r)

/-- The precision-family conditions of Lutz–Lutz–Mayordomo, §4,
without an antitonicity assumption on the rational radii. -/
structure PaperPrecisionFamily (φ : GaugeFamily) where
  alpha : PositiveGaugeIndex → ℕ → ℚ
  alpha_pos : ∀ s r, 0 < alpha s r
  alpha_zero : ∀ s,
    Tendsto (fun r => (alpha s r : ℝ)) atTop (𝓝 0)
  next_cost : ∀ s, ∃ M : ℝ, 0 < M ∧
    ∀ᶠ r : ℕ in atTop,
      (φ.gaugeAt s).weight (ENNReal.ofReal (alpha s r : ℝ)) ≤
        ENNReal.ofReal M *
          (φ.gaugeAt s).weight (ENNReal.ofReal (alpha s (r + 1) : ℝ))
  cross_summable : ∀ s t : PositiveGaugeIndex, s.1 < t.1 →
    Summable (fun r : ℕ =>
      ((φ.gaugeAt t).weight
        (ENNReal.ofReal (alpha s r : ℝ))).toReal /
      ((φ.gaugeAt s).weight
        (ENNReal.ofReal (alpha s r : ℝ))).toReal)

/-- A strictly stronger antitone precision family,
Lutz–Lutz–Mayordomo, §4. -/
structure AntitonePrecisionFamily (φ : GaugeFamily)
    extends PaperPrecisionFamily φ where
  alpha_antitone : ∀ s : PositiveGaugeIndex, Antitone (alpha s)

/-- The paper's precision-family existence condition, §4. -/
def HasPrecisionFamily (φ : GaugeFamily) : Prop :=
  Nonempty (PaperPrecisionFamily φ)

/-- Existence of a precision family whose radii are antitone, §4. -/
def HasAntitonePrecisionFamily (φ : GaugeFamily) : Prop :=
  Nonempty (AntitonePrecisionFamily φ)

/-- The diameter-aware weighted summability needed when a ball
of radius α may have actual diameter twice α,
Lutz–Lutz–Mayordomo, §§2, 4. -/
def RadiusCompatible (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) : Prop :=
  ∀ s t : PositiveGaugeIndex, s.1 < t.1 →
    Summable (fun r : ℕ =>
      ((φ.gaugeAt t).weight
        (ENNReal.ofReal (2 * (α.alpha s r : ℝ)))).toReal /
      ((φ.gaugeAt s).weight
        (ENNReal.ofReal (α.alpha s r : ℝ))).toReal)

/-- The actual-diameter gauged Hausdorff measure of
Lutz–Lutz–Mayordomo, §2, via Mathlib's metric outer measure. -/
def gaugedHausdorffMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) (s : PositiveGaugeIndex) : MeasureTheory.Measure X :=
  MeasureTheory.Measure.mkMetric (φ.gaugeAt s).weight

/-- Raising the gauge parameter either gives zero measure or
the smaller-parameter measure is infinite, Lutz–Lutz–Mayordomo, §2. -/
theorem gaugedHausdorffMeasure_zero_or_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) {s t : PositiveGaugeIndex}
    (hst : s.1 < t.1) (E : Set X) :
    gaugedHausdorffMeasure φ t E = 0 ∨
      gaugedHausdorffMeasure φ s E = ⊤ := by
  by_cases hzero : gaugedHausdorffMeasure φ t E = 0
  · exact Or.inl hzero
  · right
    by_contra hfinite
    have hbound (c : ℝ≥0) (hc : c ≠ 0) :
        gaugedHausdorffMeasure φ t E ≤
          (c : ℝ≥0∞) * gaugedHausdorffMeasure φ s E := by
      have hcpos : 0 < c := pos_iff_ne_zero.mpr hc
      have hweight :
          (φ.gaugeAt t).weight ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
            (c : ℝ≥0∞) • (φ.gaugeAt s).weight := by
        filter_upwards [φ.little_o s t hst c hcpos] with r hr
        simpa only [Pi.smul_apply, smul_eq_mul] using hr
      have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
      exact (MeasureTheory.Measure.mkMetric_mono_smul
        ENNReal.coe_ne_top hc0
        (hweight.filter_mono nhdsWithin_le_nhds)) E
    obtain ⟨c, hc, hstrict⟩ :=
      ENNReal.exists_nnreal_pos_mul_lt hfinite hzero
    exact (not_le_of_gt hstrict) (hbound c hc.ne')

/-- Zero gauged Hausdorff measure is upward closed in the gauge
parameter, Lutz–Lutz–Mayordomo, §§2–4. -/
theorem gaugedHausdorffMeasure_zero_mono
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) {s t : PositiveGaugeIndex}
    (hst : s.1 < t.1) (E : Set X)
    (h : gaugedHausdorffMeasure φ s E = 0) :
    gaugedHausdorffMeasure φ t E = 0 := by
  rcases gaugedHausdorffMeasure_zero_or_top φ hst E with hzero | htop
  · exact hzero
  · have : (0 : ℝ≥0∞) = ⊤ := h.symm.trans htop
    exact (ENNReal.zero_ne_top this).elim

/-- The critical zero-measure index for gauged Hausdorff dimension,
Lutz–Lutz–Mayordomo, §2. The empty-set case is explicit. -/
def gaugedHausdorffDimension
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  if E = ∅ then 0 else
    ⨅ s : PositiveGaugeIndex,
      ⨅ (_ : gaugedHausdorffMeasure φ s E = 0),
        ENNReal.ofReal s.1

/-- The empty set has zero gauged Hausdorff dimension,
Lutz–Lutz–Mayordomo, §2. -/
@[simp] theorem gaugedHausdorffDimension_empty
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) :
    gaugedHausdorffDimension φ (∅ : Set X) = 0 := by
  simp [gaugedHausdorffDimension]

/-- A nonempty set with no zero-measure parameter has infinite
gauged Hausdorff dimension, Lutz–Lutz–Mayordomo, §2. -/
theorem gaugedHausdorffDimension_eq_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : GaugeFamily) {E : Set X}
    (hE : E ≠ ∅)
    (h : ∀ s : PositiveGaugeIndex,
      gaugedHausdorffMeasure φ s E ≠ 0) :
    gaugedHausdorffDimension φ E = ⊤ := by
  simp [gaugedHausdorffDimension, hE, h]

/-- The rational logarithmic precision α(r) = 2^(-2^r)
of Lutz–Lutz–Mayordomo, §4. -/
def logarithmicPrecision (r : ℕ) : ℚ :=
  ((2 : ℚ)⁻¹) ^ (2 ^ r)

/-- Positivity of each logarithmic precision radius,
Lutz–Lutz–Mayordomo, §4. -/
theorem logarithmicPrecision_pos (r : ℕ) :
    0 < logarithmicPrecision r := by
  unfold logarithmicPrecision
  positivity

/-- The initial logarithmic precision is one half,
Lutz–Lutz–Mayordomo, §4. -/
@[simp] theorem logarithmicPrecision_zero :
    logarithmicPrecision 0 = (1 / 2 : ℚ) := by
  norm_num [logarithmicPrecision]

/-- The doubled initial logarithmic precision is one,
Lutz–Lutz–Mayordomo, §4. -/
@[simp] theorem logarithmicPrecision_double_zero :
    2 * logarithmicPrecision 0 = (1 : ℚ) := by
  norm_num

/-- Antitonicity of the logarithmic precision sequence,
Lutz–Lutz–Mayordomo, §4. -/
theorem logarithmicPrecision_antitone :
    Antitone logarithmicPrecision := by
  intro r k hrk
  unfold logarithmicPrecision
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hrk)

/-- Convergence of the logarithmic precision sequence to zero,
Lutz–Lutz–Mayordomo, §4. -/
theorem logarithmicPrecision_tendsto_zero :
    Tendsto (fun r : ℕ => (logarithmicPrecision r : ℝ))
      atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun r : ℕ => 2 ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hcomp :
      Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ (2 ^ r))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hp.comp he
  have hfun :
      (fun r : ℕ => (logarithmicPrecision r : ℝ)) =
        (fun r : ℕ => (1 / 2 : ℝ) ^ (2 ^ r)) := by
    funext r
    norm_num [logarithmicPrecision, one_div]
  rw [hfun]
  exact hcomp

/-- The logarithmic diameter weight from Lutz–Lutz–Mayordomo,
§§2, 4: (log₂(2/r))^(-s) below one, extended at zero and
infinite diameter. -/
def logarithmicWeight (s : PositiveGaugeIndex)
    (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = 0 then 0
  else if r = ⊤ then ⊤
  else if r < 1 then
    ENNReal.ofReal ((Real.logb 2 (2 / r.toReal)) ^ (-s.1))
  else 1

/-- The logarithmic weight vanishes at zero,
Lutz–Lutz–Mayordomo, §2. -/
@[simp] theorem logarithmicWeight_zero (s : PositiveGaugeIndex) :
    logarithmicWeight s 0 = 0 := by
  simp [logarithmicWeight]

/-- The logarithmic weight equals one at radius one,
Lutz–Lutz–Mayordomo, §2. -/
@[simp] theorem logarithmicWeight_one (s : PositiveGaugeIndex) :
    logarithmicWeight s 1 = 1 := by
  simp [logarithmicWeight]

/-- The logarithmic weight takes value infinity at infinite
diameter, Lutz–Lutz–Mayordomo, §2. -/
@[simp] theorem logarithmicWeight_top (s : PositiveGaugeIndex) :
    logarithmicWeight s ⊤ = ⊤ := by
  simp [logarithmicWeight]

/-- Positive power weights satisfy the ordinary gauge axioms,
Lutz–Lutz–Mayordomo, §2. -/
private def powerGaugeAt (s : PositiveGaugeIndex) : Gauge where
  weight := fun r => r ^ s.1
  zero := ENNReal.zero_rpow_of_pos s.2
  mono := ENNReal.monotone_rpow_of_nonneg s.2.le
  pos_finite := by
    intro r hr htop
    exact ⟨ENNReal.rpow_pos_of_nonneg hr s.2.le,
      ENNReal.rpow_lt_top_of_nonneg s.2.le htop.ne⟩
  continuous_finite := ENNReal.continuous_rpow_const.continuousOn
  top := ENNReal.top_rpow_of_pos s.2

/-- The power family satisfies the cross-parameter little-o
condition, Lutz–Lutz–Mayordomo, §2. -/
def powerGauge : GaugeFamily where
  gaugeAt := powerGaugeAt
  little_o := by
    intro s t hst c hc
    have hexp : 0 < t.1 - s.1 := sub_pos.mpr hst
    have hlim : Tendsto
        (fun r : ℝ≥0∞ => r ^ (t.1 - s.1))
        (𝓝 (0 : ℝ≥0∞)) (𝓝 (0 : ℝ≥0∞)) := by
      convert (ENNReal.continuous_rpow_const
        (y := t.1 - s.1)).tendsto 0 using 1
      simp [ENNReal.zero_rpow_of_pos hexp]
    have hc' : (0 : ℝ≥0∞) < c := by exact_mod_cast hc
    have hev : ∀ᶠ r : ℝ≥0∞ in 𝓝 0,
        r ^ (t.1 - s.1) < (c : ℝ≥0∞) :=
      hlim.eventually (Iio_mem_nhds hc')
    filter_upwards [hev] with r hr
    change r ^ t.1 ≤ (c : ℝ≥0∞) * r ^ s.1
    calc
      r ^ t.1 = r ^ ((t.1 - s.1) + s.1) :=
        congrArg (fun u : ℝ => r ^ u) (by ring)
      _ = r ^ (t.1 - s.1) * r ^ s.1 :=
        ENNReal.rpow_add_of_nonneg (t.1 - s.1) s.1
          (sub_nonneg.mpr hst.le) s.2.le
      _ ≤ (c : ℝ≥0∞) * r ^ s.1 :=
        mul_le_mul_of_nonneg_right hr.le (by positivity)

/-- The power-gauge Hausdorff measure equals Mathlib's ordinary
Hausdorff measure, Lutz–Lutz–Mayordomo, §2. -/
theorem gaugedHausdorffMeasure_power
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : PositiveGaugeIndex) :
    gaugedHausdorffMeasure (X := X) powerGauge s =
      MeasureTheory.Measure.hausdorffMeasure s.1 := by
  rfl

end

end Kolmogorov.PointToSet
