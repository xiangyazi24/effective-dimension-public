/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OrthogonalExceptional
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal projections onto lines through the origin

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 1.4. The scalar coordinate
of a projection onto the line of a unit vector identifies that line
isometrically with the real axis.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

/-- **Csörnyei–Stull, Theorem 1.4** with the orthogonal projection onto
the line spanned by each unit vector. -/
theorem csornyeiStull_orthogonal_projection_exceptional {Y : Set PlanePoint} (hY : MeasurableSet Y)
    {u : ℝ} (hu : 0 ≤ u) (huY : u ≤ (dimH Y).toReal) (hu₁ : u ≤ 1) :
    dimH {e : PlanePoint | e ∈ Metric.sphere 0 1 ∧
        dimH ((Submodule.span ℝ {e}).starProjection '' Y) < ENNReal.ofReal u} ≤
      ENNReal.ofReal (2*u-(dimH Y).toReal) := by
  apply le_trans (b := dimH {e : PlanePoint | e ∈ Metric.sphere 0 1 ∧
    dimH ((fun z : PlanePoint => inner ℝ e z) '' Y) < ENNReal.ofReal u}) _
    (csornyeiStull_orthogonal_exceptional hY hu huY hu₁)
  apply dimH_mono
  rintro e ⟨he,hbad⟩
  have he₁ : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
  have hi : Isometry (fun t : ℝ => t • e) := Isometry.of_dist_eq fun v w => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he₁, mul_one, dist_eq_norm]
  have himage : (fun t : ℝ => t • e) '' ((fun z : PlanePoint => inner ℝ e z) '' Y) =
      (Submodule.span ℝ {e}).starProjection '' Y := by
    rw [Set.image_image]
    exact Set.image_congr fun z _ => (Submodule.starProjection_unit_singleton ℝ he₁ z).symm
  refine ⟨he,?_⟩
  rw [← himage, hi.dimH_image] at hbad
  exact hbad

end Kolmogorov.PointToSet
