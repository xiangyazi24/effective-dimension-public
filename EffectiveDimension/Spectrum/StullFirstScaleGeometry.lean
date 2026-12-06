/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Line.Intersection

/-!
# The first reciprocal block on full-dimensional lines

Stull, arXiv:2102.00134v3, Proposition 16 and Lemma 20. Near slope 16 and
intercept 10, the first two positive raw shifts at precision four belong
to different rational approximation balls. The parameter box has positive
volume and contains pairs of effective dimension two.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Stull, Proposition 16 and Lemma 20. Full-dimensional parameters exist
inside the open rectangle used at the first scale. -/
theorem stull2102_exists_parameters_near :
    ∃ a b : ℝ, 16 < a ∧ a < 16 + 1/128 ∧ 10 < b ∧ b < 10 + 1/128 ∧
      (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 = 2 := by
  let c := lineParameters (16 + 1/256) (10 + 1/256)
  obtain ⟨z, hz, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure PlanePoint) c (by norm_num : (0 : ℝ) < 1/256)).ne'
    (ae_restrict_of_ae (euclidean_ae_full_relative_dimension 2 ∅))
  have h0 := (euclidean_coordinate_dist_le z c 0).trans_lt (Metric.mem_ball.mp hz)
  have h1 := (euclidean_coordinate_dist_le z c 1).trans_lt (Metric.mem_ball.mp hz)
  simp only [c, lineParameters_zero, lineParameters_one, Real.dist_eq] at h0 h1
  have he : lineParameters (z 0) (z 1) = z := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  refine ⟨z 0, z 1, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [(abs_lt.mp h0).1]
  · linarith only [(abs_lt.mp h0).2]
  · linarith only [(abs_lt.mp h1).1]
  · linarith only [(abs_lt.mp h1).2]
  · simpa only [he, Nat.cast_ofNat] using hd

private theorem pairCenter (u v : ℚ) :
    rationalEuclideanPoint ![u, v] = lineParameters (u : ℝ) (v : ℝ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rationalEuclideanPoint_apply]

private theorem linePoint_pair (a b x : ℝ) :
    linePoint a b x = lineParameters x (a*x+b) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

private theorem pair_dist_le_sum (a b c d : ℝ) :
    dist (lineParameters a b) (lineParameters c d) ≤ |a-c| + |b-d| := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [lineParameters_dist_sq, ← sq_abs (a-c), ← sq_abs (b-d)]
  nlinarith only [mul_nonneg (abs_nonneg (a-c)) (abs_nonneg (b-d))]

/-- Stull, Proposition 16. The cheap rational parameter pair is admissible
at the smallest precision allowed by the first scale condition. -/
theorem stull2102_first_parameters_dist (a b : ℝ)
    (ha : 16 < a) (ha' : a < 16 + 1/128) (hb : 10 < b) (hb' : b < 10 + 1/128) :
    dist (rationalEuclideanPoint ![(16 : ℚ),10]) (lineParameters a b) < dyadicRadius 4 := by
  rw [pairCenter]
  norm_num only [Rat.cast_ofNat, dyadicRadius, one_div, Nat.reducePow]
  refine (pair_dist_le_sum 16 10 a b).trans_lt ?_
  rw [abs_of_neg (sub_neg.mpr ha), abs_of_neg (sub_neg.mpr hb)]
  norm_num at *
  linarith

/-- Stull, Lemma 20(2). These are the two raw positive endpoints with
zero base, block length two, total length four, and indices one and two.
A cheap rational center works at the first endpoint. Both cheap pair
outputs are separated from the second endpoint by their ordinates. -/
theorem stull2102_first_reciprocal_dist (a b : ℝ)
    (ha : 16 < a) (hb : 10 < b) (hb' : b < 10 + 1/128) :
    let P := fun n : ℕ => linePoint a b (dyadicRadius (4-n) / a)
    dist (rationalEuclideanPoint ![(1/128 : ℚ),10+1/8]) (P 1) < dyadicRadius 4 ∧
    dyadicRadius 4 ≤ dist (rationalEuclideanPoint ![(16 : ℚ),10]) (P 2) ∧
    dyadicRadius 4 ≤ dist (rationalEuclideanPoint ![(1/128 : ℚ),10+1/8]) (P 2) := by
  have ha0 : 0 < a := by linarith
  have hmul (r : ℕ) : a * (dyadicRadius r / a) = dyadicRadius r := by
    field_simp
  dsimp only
  constructor
  · rw [pairCenter, linePoint_pair, hmul]
    apply (pair_dist_le_sum _ _ _ _).trans_lt
    norm_num [dyadicRadius]
    have hu : 0 < 1 / 8 / a := by positivity
    have hv : 1 / 8 / a < 1 / 128 := (div_lt_iff₀ ha0).mpr (by linarith)
    have e1 : |(1 : ℝ) / 128 - 1 / 8 / a| < 1 / 128 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have e2 : |(81 : ℝ) / 8 - (1 / 8 + b)| < 1 / 128 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · constructor <;>
      apply le_trans _ (euclidean_coordinate_dist_le _ _ (1 : Fin 2)) <;>
      simp only [rationalEuclideanPoint_apply, Matrix.cons_val_one,
        linePoint_one, Real.dist_eq, hmul] <;>
      norm_num [dyadicRadius] <;> linarith [neg_le_abs ((10 : ℝ) - (4⁻¹+b)),
        neg_le_abs ((81 : ℝ)/8 - (4⁻¹+b))]

end Kolmogorov.PointToSet
