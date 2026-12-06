/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Equator nullity for spherical Hausdorff measure -/

namespace Kolmogorov.PointToSet

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- A positive-radius sphere section by the kernel of a surjective scalar
linear form has zero codimension-one Hausdorff measure. On the kernel
that Hausdorff measure is top-dimensional Haar measure; isometric
inclusion preserves it. This is the coordinate exception needed in
Lutz–Stull, Section 4.1. -/
theorem hausdorffMeasure_sphere_inter_ker_eq_zero
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : E →ₗ[ℝ] ℝ)
    (hf : Function.Surjective f) (r : ℝ) (hr : r ≠ 0) :
    Measure.hausdorffMeasure ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
      ((Metric.sphere (0 : E) r) ∩ {x | f x = 0}) = 0 := by
  let K := LinearMap.ker f
  borelize (↥K)
  have hK : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self] at h
    change 1 + Module.finrank ℝ K = Module.finrank ℝ E at h
    omega
  have hS :
      (fun x : K => (x : E)) '' Metric.sphere (0 : K) r =
        Metric.sphere (0 : E) r ∩ {x | f x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hfx⟩, hx, rfl⟩
  rw [← hK, ← hS]
  rw [isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity))]
  exact Measure.addHaar_sphere_of_ne_zero _ 0 hr

/-- A specified coordinate equator has zero ambient Hausdorff surface
measure. Lutz–Stull, Section 4.1. -/
theorem euclidean_hausdorffMeasure_sphere_coordinate_zero
    (n : ℕ) (i : Fin n) :
    Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {e | e i = 0}) = 0 := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
  have hsurj : Function.Surjective f := by
    intro a
    use PiLp.single 2 i a
    exact PiLp.single_eq_same (β := fun _ : Fin n => ℝ) 2 i a
  change Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {e | f e = 0}) = 0
  simpa only [finrank_euclideanSpace_fin] using
    hausdorffMeasure_sphere_inter_ker_eq_zero _ f hsurj 1 one_ne_zero

/-- Almost every direction for ambient Hausdorff surface measure on the
unit sphere has all coordinates nonzero. Lutz–Stull, Section 4.1. -/
theorem euclidean_ae_sphere_coordinates_ne_zero (n : ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1),
      ∀ i : Fin n, e i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  apply ae_iff.mpr
  simp only [not_not]
  rw [Measure.restrict_apply' isClosed_sphere.measurableSet, inter_comm]
  exact euclidean_hausdorffMeasure_sphere_coordinate_zero n i

end Kolmogorov.PointToSet
