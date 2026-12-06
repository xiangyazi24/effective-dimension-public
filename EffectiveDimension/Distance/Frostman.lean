/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Frostman measures on compact planar sets

The Frostman measure criterion for Hausdorff dimension, as used to
replace the finite-positive-Hausdorff-measure extraction in Stull,
"Theorem 8", and the two-support argument in Stull, Lemma 30.

This module proves the measure-theoretic consequences of a planar
Frostman ball estimate. The dyadic construction of the measure is
recorded as the remaining existence statement.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section



/-- If the Hausdorff dimension is greater than t, the t-dimensional
Hausdorff measure is infinite. This is the dimension input to
Frostman's lemma. -/
theorem hausdorffMeasure_eq_top_of_dimH_gt
    (K : Set PlanePoint) (t : ℝ≥0)
    (h : (t : ℝ≥0∞) < dimH K) :
    Measure.hausdorffMeasure (t : ℝ) K = ⊤ := by
  exact hausdorffMeasure_of_lt_dimH h

/-- A finite nonzero measure with a power-law upper bound on every
open ball. The exponent is a nonnegative real and the constant is
strictly positive, as in the planar Frostman lemma. -/
structure FrostmanBallBound
    (μ : Measure PlanePoint) (t : ℝ≥0) (C : ℝ) : Prop where
  exponent_pos : 0 < t
  constant_pos : 0 < C
  bound : ∀ x : PlanePoint, ∀ r : ℝ, 0 < r →
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ (t : ℝ))

/-- A Frostman ball bound makes every singleton null. This is the
atomlessness consequence of Frostman's lemma. -/
theorem FrostmanBallBound.measure_singleton_eq_zero
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) (x : PlanePoint) :
    μ ({x} : Set PlanePoint) = 0 := by
  by_contra hne
  have hpos : 0 < μ ({x} : Set PlanePoint) :=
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
        μ ({x} : Set PlanePoint) :=
    hlim.eventually (Iio_mem_nhds hpos)
  obtain ⟨n, hn⟩ := hev.exists
  have hr : 0 < ((n : ℝ) + 1)⁻¹ :=
    inv_pos.mpr (by positivity)
  have hsubset :
      ({x} : Set PlanePoint) ⊆
        Metric.ball x (((n : ℝ) + 1)⁻¹) := by
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact Metric.mem_ball_self hr
  have hle :
      μ ({x} : Set PlanePoint) ≤
        ENNReal.ofReal (C * (((n : ℝ) + 1)⁻¹) ^ (t : ℝ)) :=
    (measure_mono hsubset).trans (h.bound x _ hr)
  exact (not_lt_of_ge hle) hn

/-- A ball Frostman bound controls the measure of every set of
extended diameter at most one. The factor 2^t accounts for using
open balls in the Frostman hypothesis. This is the mass-distribution
estimate needed by Hausdorff measure. -/
theorem FrostmanBallBound.measure_le_diameter_power
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C)
    (s : Set PlanePoint) (hs : Metric.ediam s ≤ 1) :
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
    have hsubset : s ⊆ ({x} : Set PlanePoint) := by
      intro y hy
      exact Set.mem_singleton_iff.mpr (hsubsingleton hy hx)
    calc
      μ s ≤ μ ({x} : Set PlanePoint) := measure_mono hsubset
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

/-- The mass-distribution principle: a planar Frostman ball bound
implies domination by a constant multiple of Hausdorff measure.
This uses le_hausdorffMeasure from Mathlib. -/
theorem FrostmanBallBound.le_smul_hausdorff
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) :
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
  let ν : Measure PlanePoint := c⁻¹ • μ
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
theorem FrostmanBallBound.absolutelyContinuous_hausdorff
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) :
    Measure.AbsolutelyContinuous μ
      (Measure.hausdorffMeasure (t : ℝ)) :=
  Measure.absolutelyContinuous_of_le_smul h.le_smul_hausdorff

/-- A Frostman measure gives zero mass to every set of Hausdorff
dimension strictly below its exponent, as used in Stull, Lemma 33. -/
theorem FrostmanBallBound.measure_zero_of_dimH_lt
    {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C)
    {s : Set PlanePoint} (hs : dimH s < (t : ℝ≥0∞)) :
    μ s = 0 :=
  _root_.measure_zero_of_dimH_lt h.absolutelyContinuous_hausdorff hs

/-- A finite nonzero Frostman measure supported on a compact planar
set. Its ball estimate is the measure hypothesis in Stull,
Theorem 8 and Lemma 30. -/
structure FrostmanMeasureWitness
    (K : Set PlanePoint) (t : ℝ≥0) where
  measure : Measure PlanePoint
  finite : IsFiniteMeasure measure
  nonzero : measure ≠ 0
  supported : measure Kᶜ = 0
  constant : ℝ
  growth : FrostmanBallBound measure t constant

/-- The exact finite, nonzero, compactly supported measure conclusion
of the planar Frostman lemma. -/
def FrostmanMeasureExists
    (K : Set PlanePoint) (t : ℝ≥0) : Prop :=
  Nonempty (FrostmanMeasureWitness K t)

/-- A Frostman witness has the finite positive mass, support, and
ball-growth properties required in Stull, Theorem 8. -/
theorem FrostmanMeasureWitness.exists_spec
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) :
    0 < t ∧
      ∃ μ : Measure PlanePoint,
        IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Kᶜ = 0 ∧
          ∃ C : ℝ, 0 < C ∧
            ∀ x r, 0 < r →
              μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ (t : ℝ)) := by
  exact ⟨w.growth.exponent_pos, w.measure, w.finite, w.nonzero,
    w.supported, w.constant, w.growth.constant_pos, w.growth.bound⟩

/-- A Frostman witness is dominated by a constant multiple of
Hausdorff measure, the mass-distribution principle in Stull,
Theorem 8. -/
theorem FrostmanMeasureWitness.mass_distribution
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) :
    w.measure ≤
      ENNReal.ofReal (w.constant * (2 : ℝ) ^ (t : ℝ)) •
        Measure.hausdorffMeasure (t : ℝ) :=
  w.growth.le_smul_hausdorff

/-- A Frostman witness is absolutely continuous with respect to
Hausdorff measure at its exponent, as used in Stull, Lemma 33. -/
theorem FrostmanMeasureWitness.absolutelyContinuous_hausdorff
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) :
    Measure.AbsolutelyContinuous w.measure
      (Measure.hausdorffMeasure (t : ℝ)) :=
  w.growth.absolutelyContinuous_hausdorff

/-- A Frostman witness gives zero mass to all sets of Hausdorff
dimension below its exponent, as used in Stull, Lemma 33. -/
theorem FrostmanMeasureWitness.measure_zero_of_dimH_lt
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t)
    {s : Set PlanePoint} (hs : dimH s < (t : ℝ≥0∞)) :
    w.measure s = 0 :=
  w.growth.measure_zero_of_dimH_lt hs

/-- A Frostman witness is atomless, as needed for the two disjoint
restrictions in Stull, Lemma 30. -/
theorem FrostmanMeasureWitness.measure_singleton_eq_zero
    {K : Set PlanePoint} {t : ℝ≥0}
    (w : FrostmanMeasureWitness K t) (x : PlanePoint) :
    w.measure ({x} : Set PlanePoint) = 0 :=
  w.growth.measure_singleton_eq_zero x

/-- The planar Frostman existence statement: every compact set of
Hausdorff dimension greater than t supports a finite nonzero
t-Frostman measure. This is the remaining existence theorem. -/
def FrostmanLemma : Prop :=
  ∀ K : Set PlanePoint, IsCompact K →
    ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) < dimH K →
        FrostmanMeasureExists K t

end

end Kolmogorov.PointToSet
