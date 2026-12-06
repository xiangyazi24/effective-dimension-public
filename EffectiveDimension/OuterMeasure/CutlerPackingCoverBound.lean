/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerExponentThresholds
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Covering number bounds for the packing half of Cutler weak duality

A uniform local ball-mass bound controls external covering numbers using
the countable disjoint ball selection lemma. A strict bound on the upper
local dimensions produces a countable family of such strata.
-/

namespace Kolmogorov.PointToSet

open Metric MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-- A uniform lower bound on the probability of a radius-r ball at each point
of a set bounds the cardinality of a fivefold-radius external cover.
The set need not be bounded or measurable. -/
theorem cutler_externalCoveringNumber_mul_le_one {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X)
    {r : ℝ} (hr : 0 < r) {m : ℝ≥0∞} (h : ∀ x ∈ E, m ≤ μ (ball x r)) :
    (externalCoveringNumber (5 * r).toNNReal E : ℝ≥0∞) * m ≤ 1 := by
  obtain ⟨u, _, _, _, hcover, hmass⟩ :=
    exists_countable_disjoint_fivefold_ball_cover_with_mass_bound μ E id
      (fun _ => r) (fun _ => m) r (fun _ _ => hr) (fun _ _ => le_rfl) h
  have hε : 0 ≤ 5 * r := mul_nonneg (by norm_num) hr.le
  have hcov : IsCover (5 * r).toNNReal E u := by
    intro x hx
    obtain ⟨y, hy, hsub⟩ := hcover x hx
    refine ⟨y, hy, ?_⟩
    have hball : x ∈ ball y (5 * r) := hsub (mem_ball_self hr)
    exact (edist_le_ofReal hε).mpr (mem_ball.mp hball).le
  calc
    (externalCoveringNumber (5 * r).toNNReal E : ℝ≥0∞) * m ≤
        (u.encard : ℝ≥0∞) * m :=
      mul_le_mul_left (ENat.toENNReal_le.mpr hcov.externalCoveringNumber_le_encard) _
    _ = ∑' _ : u, m := by exact (ENNReal.tsum_const (α := u) m).symm
    _ ≤ 1 := hmass.trans_eq (measure_univ (μ := μ))

/-- A uniform positive power mass bound gives the reciprocal-power cover
bound with all quantities retained in the extended nonnegative reals. -/
theorem cutler_externalCoveringNumber_le_rpow_inv {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X)
    {r : ℝ} (hr : 0 < r) (s : ℝ≥0)
    (h : ∀ x ∈ E, (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)) :
    (externalCoveringNumber (5 * r).toNNReal E : ℝ≥0∞) ≤
      ((ENNReal.ofReal r) ^ (s : ℝ))⁻¹ := by
  have hfin : (ENNReal.ofReal r) ^ (s : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg ENNReal.ofReal_ne_top).ne
  have hpos : 0 < (ENNReal.ofReal r) ^ (s : ℝ) :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hr) s.coe_nonneg
  simpa only [ENNReal.div_eq_inv_mul, mul_one] using
    (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hfin)).mpr
      (cutler_externalCoveringNumber_mul_le_one μ E hr h)

/-- A pointwise strict upper local-dimension bound yields a countable cover by
subsets with uniform reciprocal-power external covering number bounds at all
sufficiently small radii. No measurability of the subsets is needed. -/
theorem exists_cutlerPacking_covering_strata {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) (s : ℝ≥0)
    (h : ∀ x ∈ E, cutlerUpperLocalDimension μ x < s) :
    ∃ F : ℕ → Set X, (∀ n, F n ⊆ E) ∧ E ⊆ (⋃ n, F n) ∧
      ∀ n (r : ℝ), 0 < r → r < (1 / 2 : ℝ) ^ n →
        (externalCoveringNumber (5 * r).toNNReal (F n) : ℝ≥0∞) ≤
          ((ENNReal.ofReal r) ^ (s : ℝ))⁻¹ := by
  let F (n : ℕ) : Set X := {x ∈ E | ∀ r : ℝ, 0 < r → r < (1 / 2 : ℝ) ^ n →
    (ENNReal.ofReal r) ^ (s : ℝ) ≤ μ (ball x r)}
  refine ⟨F, fun _ _ hx => hx.1, ?_, ?_⟩
  · intro x hx
    have hf := eventually_rpow_le_mass_of_cutlerUpperLocalDimension_lt μ x (h x hx)
    obtain ⟨δ, hδ, hall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hf
    have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hδ).exists
    exact Set.mem_iUnion.mpr ⟨n, hx, fun r hr hrn => hall ⟨hr, hrn.trans hn⟩⟩
  · intro n r hr hrn
    exact cutler_externalCoveringNumber_le_rpow_inv μ (F n) hr s
      (fun _ hx => hx.2 r hr hrn)

end Kolmogorov.PointToSet
