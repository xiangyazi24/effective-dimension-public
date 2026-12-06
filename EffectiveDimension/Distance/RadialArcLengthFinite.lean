/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Arc length of the planar unit sphere is a finite measure. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

private theorem angular_dist_sq (a b : ℝ) :
    dist (angularDirection a) (angularDirection b) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [angularDirection, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hc : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    calc
      Real.cos (a - b) = Real.cos (2 * ((a - b) / 2)) := by congr 1; ring
      _ = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
        rw [Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq ((a-b)/2)]
  rw [Real.cos_sub] at hc
  nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

theorem lipschitzWith_angularDirection : LipschitzWith 1 angularDirection := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hs := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have ht : dist (angularDirection a) (angularDirection b) =
      2 * |Real.sin ((a-b) / 2)| := by
    have hh := angular_dist_sq a b
    rw [← sq_abs (Real.sin ((a-b) / 2))] at hh
    nlinarith [dist_nonneg (x := angularDirection a) (y := angularDirection b),
      abs_nonneg (Real.sin ((a-b)/2))]
  rw [ht]
  linarith

theorem sphere_subset_angularDirection_image_Icc :
    Metric.sphere (0 : PlanePoint) 1 ⊆ angularDirection '' Icc (-Real.pi) Real.pi := by
  intro x hx
  have hx' : ‖x‖ = 1 := by simpa using (Metric.mem_sphere.mp hx)
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      have hh : ‖x‖ ^ 2 = 1 := by rw [hx']; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at hh
      simpa [z, Complex.normSq_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pow_two] using hh
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  ext i
  fin_cases i
  · simp [angularDirection, Complex.cos_arg hz0, hz, z]
  · simp [angularDirection, Complex.sin_arg, hz, z]

instance isFiniteMeasure_planarArcLength : IsFiniteMeasure planarArcLength := by
  refine ⟨?_⟩
  rw [planarArcLength, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  refine ((measure_mono sphere_subset_angularDirection_image_Icc).trans
    (lipschitzWith_angularDirection.hausdorffMeasure_image_le (d := 1) (by norm_num) _)).trans_lt ?_
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real,
    Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

end Kolmogorov.PointToSet

