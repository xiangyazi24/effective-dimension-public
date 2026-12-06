/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Line.FurstenbergDirectionDimension

/-!
# The dimension-one level set on the real line

Stull, arXiv:2102.00134v3, Theorem 1 quotes Turetsky's connectedness
theorem. In ambient dimension one, zero separates two full-dimensional
points. The same separation works relative to any fixed oracle.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

private theorem fullDimension_near (A : Set ℕ) (t : ℝ) :
    ∃ x : RealPoint, |x 0 - t| < 1 ∧
      (staticPointDimensions (euclideanPresentation 1) A x).1 = 1 := by
  obtain ⟨x, hx, hdim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure RealPoint) (euclideanOne t) one_pos).ne'
    (ae_restrict_of_ae (euclidean_ae_full_relative_dimension 1 A))
  have he : euclideanOne (x 0) = x := by
    apply PiLp.ext
    intro j
    fin_cases j
    rfl
  have hd := Metric.mem_ball.mp hx
  rw [← he, euclideanOne_dist, Real.dist_eq] at hd
  exact ⟨x, hd, by simpa using hdim⟩

/-- In dimension one, the dimension-one points on opposite sides of zero
witness failure of connectedness in Stull, Theorem 1. -/
theorem stull2102_theorem1_counterexample (A : Set ℕ) :
    ¬ IsPreconnected {x : RealPoint |
      (staticPointDimensions (euclideanPresentation 1) A x).1 = 1} := by
  intro h
  obtain ⟨x, hx, hxmem⟩ := fullDimension_near A (-1)
  obtain ⟨y, hy, hymem⟩ := fullDimension_near A 1
  have hc : Continuous (fun z : RealPoint => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hi := h.image (fun z : RealPoint => z 0) hc.continuousOn
  have hx' := (abs_lt.mp hx).2
  have hy' := (abs_lt.mp hy).1
  obtain ⟨z, hz, hz0⟩ := hi.Icc_subset
    (mem_image_of_mem (fun z : RealPoint => z 0) hxmem)
    (mem_image_of_mem (fun z : RealPoint => z 0) hymem)
    (show (0 : ℝ) ∈ Icc (x 0) (y 0) from ⟨by linarith, by linarith⟩)
  have he : z = rationalEuclideanPoint (fun _ : Fin 1 => (0 : ℚ)) := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change z 0 = ((0 : ℚ) : ℝ)
    simpa only [Rat.cast_zero] using hz0
  change (staticPointDimensions (euclideanPresentation 1) A z).1 = 1 at hz
  rw [he, rationalEuclideanPoint_lowerDimension_zero] at hz
  exact zero_ne_one hz

end Kolmogorov.PointToSet
