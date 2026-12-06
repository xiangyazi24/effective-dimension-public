/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet

/-! Frostman mass transfer on an arbitrary metric space. -/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A measure with a power-law upper bound on every
open ball. The exponent is a nonnegative real and the constant is
strictly positive, as in Frostman’s lemma. -/
structure MetricFrostmanBallBound
    (μ : Measure X) (t : ℝ≥0) (C : ℝ) : Prop where
  /-- The Frostman exponent is positive. -/
  exponent_pos : 0 < t
  /-- The ball-growth constant is positive. -/
  constant_pos : 0 < C
  /-- Power-law upper mass bound for each positive-radius ball. -/
  bound : ∀ x : X, ∀ r : ℝ, 0 < r →
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ (t : ℝ))

/-- A Frostman ball bound makes every singleton null. This is the
atomlessness consequence of Frostman's lemma. -/
theorem MetricFrostmanBallBound.measure_singleton_eq_zero
    {μ : Measure X} {t : ℝ≥0} {C : ℝ}
    (h : MetricFrostmanBallBound μ t C) (x : X) :
    μ ({x} : Set X) = 0 := by
  by_contra hne
  have hpos : 0 < μ ({x} : Set X) :=
    lt_of_le_of_ne bot_le (Ne.symm hne)
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have htpos : 0 < (t : ℝ) := by
    exact_mod_cast h.exponent_pos
  have hpow : Tendsto
      (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ (t : ℝ))
      atTop (𝓝 0) :=
    hinv.rpow_const_nhds_zero htpos
  have hscaled : Tendsto
      (fun n : ℕ => C * (((n : ℝ) + 1)⁻¹) ^ (t : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  have hlim : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (C * (((n : ℝ) + 1)⁻¹) ^ (t : ℝ)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hscaled
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (C * (((n : ℝ) + 1)⁻¹) ^ (t : ℝ)) <
        μ ({x} : Set X) :=
    hlim.eventually (Iio_mem_nhds hpos)
  obtain ⟨n, hn⟩ := hev.exists
  have hr : 0 < ((n : ℝ) + 1)⁻¹ :=
    inv_pos.mpr (by positivity)
  have hsubset :
      ({x} : Set X) ⊆
        Metric.ball x (((n : ℝ) + 1)⁻¹) := by
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact Metric.mem_ball_self hr
  have hle :
      μ ({x} : Set X) ≤
        ENNReal.ofReal (C * (((n : ℝ) + 1)⁻¹) ^ (t : ℝ)) :=
    (measure_mono hsubset).trans (h.bound x _ hr)
  exact (not_lt_of_ge hle) hn

/-- A ball Frostman bound controls the measure of every set of
extended diameter at most one. The factor 2^t accounts for using
open balls in the Frostman hypothesis. This is the mass-distribution
estimate needed by Hausdorff measure. -/
theorem MetricFrostmanBallBound.measure_le_diameter_power
    {μ : Measure X} {t : ℝ≥0} {C : ℝ}
    (h : MetricFrostmanBallBound μ t C)
    (s : Set X) (hs : Metric.ediam s ≤ 1) :
    μ s ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (t : ℝ)) *
        Metric.ediam s ^ (t : ℝ) := by
  have htpos : 0 < (t : ℝ) := by
    exact_mod_cast h.exponent_pos
  by_cases hEmpty : s = ∅
  · simp [hEmpty, ENNReal.zero_rpow_of_pos htpos]
  have hnonempty : s.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hEmpty
  by_cases hzero : Metric.ediam s = 0
  · have hsubsingleton : s.Subsingleton :=
      Metric.ediam_eq_zero_iff.mp hzero
    obtain ⟨x, hx⟩ := hnonempty
    have hsubset : s ⊆ ({x} : Set X) := by
      intro y hy
      exact Set.mem_singleton_iff.mpr (hsubsingleton hy hx)
    calc
      μ s ≤ μ ({x} : Set X) := measure_mono hsubset
      _ = 0 := h.measure_singleton_eq_zero x
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ (t : ℝ)) *
            Metric.ediam s ^ (t : ℝ) := by
        simp [hzero, ENNReal.zero_rpow_of_pos htpos]
  · have hdiampos : 0 < Metric.ediam s :=
      lt_of_le_of_ne bot_le (Ne.symm hzero)
    have hdiamtop : Metric.ediam s ≠ ⊤ :=
      ne_top_of_le_ne_top
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hs
    let D : ℝ := (Metric.ediam s).toReal
    have hDpos : 0 < D := by
      dsimp [D]
      exact ENNReal.toReal_pos (ne_of_gt hdiampos) hdiamtop
    have hDcast : ENNReal.ofReal D = Metric.ediam s := by
      dsimp [D]
      exact ENNReal.ofReal_toReal hdiamtop
    obtain ⟨x, hx⟩ := hnonempty
    have hsubset : s ⊆ Metric.ball x (2 * D) := by
      intro y hy
      have hed : edist x y ≤ Metric.ediam s :=
        Metric.edist_le_ediam_of_mem hx hy
      have hed' : ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal D := by
        simpa only [edist_dist, ← hDcast] using hed
      have hdist : dist x y ≤ D :=
        (ENNReal.ofReal_le_ofReal_iff hDpos.le).mp hed'
      have hdist' : dist y x ≤ D := by
        simpa [dist_comm] using hdist
      exact Metric.mem_ball.mpr (by linarith)
    have hrad : 0 < 2 * D := mul_pos (by norm_num) hDpos
    have hC2 : 0 ≤ C * (2 : ℝ) ^ (t : ℝ) :=
      mul_nonneg h.constant_pos.le
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (t : ℝ))
    have hscale :
        ENNReal.ofReal (C * (2 * D) ^ (t : ℝ)) =
          ENNReal.ofReal (C * (2 : ℝ) ^ (t : ℝ)) *
            Metric.ediam s ^ (t : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hDpos.le]
      have hring :
          C * ((2 : ℝ) ^ (t : ℝ) * D ^ (t : ℝ)) =
            (C * (2 : ℝ) ^ (t : ℝ)) * D ^ (t : ℝ) := by
        ring
      rw [hring, ENNReal.ofReal_mul hC2,
        ← ENNReal.ofReal_rpow_of_nonneg hDpos.le htpos.le, hDcast]
    calc
      μ s ≤ μ (Metric.ball x (2 * D)) :=
        measure_mono hsubset
      _ ≤ ENNReal.ofReal (C * (2 * D) ^ (t : ℝ)) :=
        h.bound x (2 * D) hrad
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ (t : ℝ)) *
            Metric.ediam s ^ (t : ℝ) :=
        hscale

variable [BorelSpace X]

/-- The mass-distribution principle: a Frostman ball bound
implies domination by a constant multiple of Hausdorff measure.
This uses le_hausdorffMeasure from Mathlib. -/
theorem MetricFrostmanBallBound.le_smul_hausdorff
    {μ : Measure X} {t : ℝ≥0} {C : ℝ}
    (h : MetricFrostmanBallBound μ t C) :
    μ ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (t : ℝ)) •
        Measure.hausdorffMeasure (t : ℝ) := by
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (C * (2 : ℝ) ^ (t : ℝ))
  have hcpos : 0 < C * (2 : ℝ) ^ (t : ℝ) :=
    mul_pos h.constant_pos
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (t : ℝ))
  have hcne : c ≠ 0 := by
    dsimp [c]
    exact (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hcTop : c ≠ ⊤ := by
    dsimp [c]
    exact ENNReal.ofReal_ne_top
  let ν : Measure X := c⁻¹ • μ
  have hν : ν ≤ Measure.hausdorffMeasure (t : ℝ) := by
    apply MeasureTheory.Measure.le_hausdorffMeasure
      (t : ℝ) ν 1 (by norm_num)
    intro s hs
    change c⁻¹ * μ s ≤ Metric.ediam s ^ (t : ℝ)
    have hdiam : μ s ≤ c * Metric.ediam s ^ (t : ℝ) := by
      simpa [c] using h.measure_le_diameter_power s hs
    calc
      c⁻¹ * μ s ≤ c⁻¹ * (c * Metric.ediam s ^ (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiam (by positivity)
      _ = Metric.ediam s ^ (t : ℝ) :=
        ENNReal.inv_mul_cancel_left hcne hcTop
  apply Measure.le_iff'.2
  intro s
  change μ s ≤ c * Measure.hausdorffMeasure (t : ℝ) s
  have hνs :
      c⁻¹ * μ s ≤ Measure.hausdorffMeasure (t : ℝ) s := by
    simpa [ν] using (Measure.le_iff'.1 hν s)
  calc
    μ s = c * (c⁻¹ * μ s) :=
      (ENNReal.mul_inv_cancel_left hcne hcTop).symm
    _ ≤ c * Measure.hausdorffMeasure (t : ℝ) s :=
      mul_le_mul_of_nonneg_left hνs (by positivity)

/-- Frostman measures are absolutely continuous with respect to
Hausdorff measure at their exponent, by the mass-distribution
principle and Mathlib's scalar-domination theorem. -/
theorem MetricFrostmanBallBound.absolutelyContinuous_hausdorff
    {μ : Measure X} {t : ℝ≥0} {C : ℝ}
    (h : MetricFrostmanBallBound μ t C) :
    Measure.AbsolutelyContinuous μ
      (Measure.hausdorffMeasure (t : ℝ)) :=
  Measure.absolutelyContinuous_of_le_smul h.le_smul_hausdorff

/-- A Frostman measure gives zero mass to every set of Hausdorff
dimension strictly below its exponent, as used in Stull, Lemma 33. -/
theorem MetricFrostmanBallBound.measure_zero_of_dimH_lt
    {μ : Measure X} {t : ℝ≥0} {C : ℝ}
    (h : MetricFrostmanBallBound μ t C)
    {s : Set X} (hs : dimH s < (t : ℝ≥0∞)) :
    μ s = 0 :=
  _root_.measure_zero_of_dimH_lt h.absolutelyContinuous_hausdorff hs


/-- Under a Frostman ball bound, every oracle has lower point dimension
strictly above every prescribed smaller threshold almost everywhere. -/
theorem MetricFrostmanBallBound.ae_staticPointDimension_gt
    {μ : Measure X} {t : ℝ≥0} {C : ℝ}
    (h : MetricFrostmanBallBound μ t C) (P : Presentation X)
    (A : Set ℕ) {s : ℝ≥0∞} (hs : s < (t : ℝ≥0∞)) :
    ∀ᵐ x ∂μ, s < (staticPointDimensions P A x).1 := by
  rw [ae_iff]
  apply h.measure_zero_of_dimH_lt
  refine lt_of_le_of_lt (hausdorffLeSupPointDimension P _ A) ?_
  refine lt_of_le_of_lt (iSup₂_le fun x hx => ?_) hs
  exact le_of_not_gt hx

end Kolmogorov.PointToSet
