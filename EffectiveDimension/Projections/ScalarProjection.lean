/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Scalar line projections and their Euclidean realizations -/

namespace Kolmogorov.PointToSet

open scoped ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scalar coordinate of an orthogonal projection. Lutz–Stull,
Section 1 and Theorems 1.2–1.3. -/
noncomputable def lutzStullProjection (e x : H) : ℝ :=
  inner ℝ e x

/-- Scalar projection in a unit direction is 1-Lipschitz.
Lutz–Stull, Section 1. -/
theorem lutzStullProjection_lipschitz (e : H) (he : ‖e‖ = 1) :
    LipschitzWith 1 (lutzStullProjection e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := abs_real_inner_le_norm e (x-y)
  rw [inner_sub_right, he, one_mul] at h
  simpa only [lutzStullProjection, NNReal.coe_one, one_mul,
    Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using h

/-- The geometric upper half of Lutz–Stull Theorem 1.2 holds
for every ambient real inner-product space and every subset. -/
theorem lutzStullProjection_dimH_le (e : H) (he : ‖e‖ = 1) (E : Set H) :
    dimH (lutzStullProjection e '' E) ≤ min (dimH E) 1 := by
  refine le_min ((lutzStullProjection_lipschitz e he).dimH_image_le E) ?_
  rw [← Real.dimH_univ]
  exact dimH_mono (Set.subset_univ _)

/-- The coordinate map from the real line to the unit direction is
an isometry. Lutz–Stull, Section 1, equivalence of projection conventions. -/
theorem lutzStullDirection_isometry (e : H) (he : ‖e‖ = 1) :
    Isometry (fun t : ℝ => t • e) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.dist_eq]

/-- The vector projection has the same Hausdorff dimension as its
scalar coordinate image. Lutz–Stull, Theorem 1.2. -/
theorem lutzStullProjection_dimH_vector (e : H) (he : ‖e‖ = 1) (E : Set H) :
    dimH ((fun x : H => lutzStullProjection e x • e) '' E) =
      dimH (lutzStullProjection e '' E) := by
  calc
    dimH ((fun x : H => lutzStullProjection e x • e) '' E) =
        dimH ((fun t : ℝ => t • e) '' (lutzStullProjection e '' E)) := by
      rw [Set.image_image]
    _ = dimH (lutzStullProjection e '' E) :=
      (lutzStullDirection_isometry e he).dimH_image _

end Kolmogorov.PointToSet
