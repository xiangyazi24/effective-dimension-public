/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Weighted atomic probabilities for the upper cuts in Cutler's duality
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal

/-- Normalize the sum of weighted Dirac measures by the sum of the weights. -/
noncomputable def weightedDiracProbability {X ι : Type*} [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ≥0∞) : Measure X :=
  (∑' j, w j)⁻¹ • Measure.sum (fun j => w j • Measure.dirac (x j))

/-- On a measurable set, normalization divides the sum of the weights of
the atoms in that set by the total weight. -/
theorem weightedDiracProbability_apply {X ι : Type*} [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ≥0∞) {E : Set X} (hE : MeasurableSet E) :
    weightedDiracProbability x w E = (∑' j, w j)⁻¹ *
      (∑' j, (x ⁻¹' E).indicator w j) := by
  classical
  rw [weightedDiracProbability, Measure.smul_apply, Measure.sum_apply _ hE]
  congr 1
  apply tsum_congr
  intro j
  rw [Measure.smul_apply]
  by_cases hj : x j ∈ E
  · simp [Measure.dirac_apply_of_mem hj, hj]
  · simp [Measure.dirac_apply' _ hE, hj]

/-- Positive finite total weight makes the normalized sum a genuine probability. -/
theorem weightedDiracProbability_isProbability {X ι : Type*} [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ≥0∞)
    (h₀ : (∑' j, w j) ≠ 0) (htop : (∑' j, w j) ≠ ⊤) :
    IsProbabilityMeasure (weightedDiracProbability x w) := by
  refine ⟨?_⟩
  rw [weightedDiracProbability_apply x w MeasurableSet.univ]
  simp only [Set.preimage_univ, Set.indicator_univ]
  exact ENNReal.inv_mul_cancel h₀ htop

/-- Every measurable set containing each atom has full mass. -/
theorem weightedDiracProbability_apply_eq_one_of_mem {X ι : Type*} [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ≥0∞)
    (h₀ : (∑' j, w j) ≠ 0) (htop : (∑' j, w j) ≠ ⊤)
    {E : Set X} (hE : MeasurableSet E) (hx : ∀ j, x j ∈ E) :
    weightedDiracProbability x w E = 1 := by
  classical
  rw [weightedDiracProbability_apply x w hE]
  simp only [Set.indicator_of_mem (show _ ∈ x ⁻¹' E from hx _), ENNReal.inv_mul_cancel h₀ htop]

/-- A measurable set containing even one atom has mass at least its
normalized weight. The indexing can repeat points. -/
theorem weightedDiracProbability_atom_le {X ι : Type*} [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ≥0∞) {E : Set X} (hE : MeasurableSet E)
    (j : ι) (hj : x j ∈ E) :
    (∑' k, w k)⁻¹ * w j ≤ weightedDiracProbability x w E := by
  classical
  rw [weightedDiracProbability_apply x w hE]
  gcongr
  exact (Set.indicator_of_mem (show j ∈ x ⁻¹' E from hj) w).symm.le.trans
    (ENNReal.le_tsum (f := (x ⁻¹' E).indicator w) j)

/-- Membership in an open cover-ball guarantees the normalized weight of
its center in the equal-radius ball about the covered point. No twofold
radius loss is necessary, because the same center is at distance less than
the cover radius by symmetry. -/
theorem weightedDiracProbability_ball_le {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x : ι → X) (w : ι → ℝ≥0∞)
    (j : ι) {y : X} {r : ℝ} (hy : y ∈ ball (x j) r) :
    (∑' k, w k)⁻¹ * w j ≤ weightedDiracProbability x w (ball y r) := by
  apply weightedDiracProbability_atom_le x w isOpen_ball.measurableSet j
  rw [mem_ball, dist_comm]
  exact hy

end Kolmogorov.PointToSet
