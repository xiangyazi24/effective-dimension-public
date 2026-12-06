/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.Geometry
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Scalar projections of planar sets supported on affine lines

A scalar orthogonal projection is 1-Lipschitz in a unit direction.
On an affine line with unit tangent, projection in every nonperpendicular
direction is a similarity. Thus it preserves Hausdorff dimension for
arbitrary subsets of that line, with no descriptive-set hypothesis.

Lutz–Stull, *Projection Theorems Using Effective Dimension*,
MFCS 2018, Theorems 2–3, elementary geometric case.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal NNReal RealInnerProductSpace

/-- Scalar projection onto the direction of a planar vector.
Lutz–Stull (2018), Section 1, scalar orthogonal projection. -/
noncomputable def projectionScalar (e z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ e z

/-- Image of a planar set under scalar projection onto a direction.
Lutz–Stull (2018), Theorems 2–3. -/
noncomputable def projectionImage (e : EuclideanSpace ℝ (Fin 2))
    (E : Set (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  projectionScalar e '' E

/-- Projection along a unit vector changes each scalar coordinate
by no more than the Euclidean displacement.
Lutz–Stull (2018), Section 1, Cauchy–Schwarz inequality. -/
theorem projectionScalar_dist_le
    (e z w : EuclideanSpace ℝ (Fin 2))
    (he : ‖e‖ = 1) :
    |projectionScalar e z - projectionScalar e w| ≤ ‖z - w‖ := by
  change |inner ℝ e z - inner ℝ e w| ≤ ‖z - w‖
  rw [← inner_sub_right]
  simpa only [he, one_mul] using abs_real_inner_le_norm e (z - w)

/-- Unit-direction scalar projection is a 1-Lipschitz map.
Lutz–Stull (2018), Section 1, projection geometry. -/
theorem projectionScalar_lipschitz
    (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1) :
    LipschitzWith 1 (projectionScalar e) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    projectionScalar_dist_le e z w he

/-- The Hausdorff dimension of a scalar projection never exceeds
the Hausdorff dimension of its source.
Lutz–Stull (2018), Theorems 2–3, upper Lipschitz estimate. -/
theorem projection_dimH_le
    (e : EuclideanSpace ℝ (Fin 2))
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (he : ‖e‖ = 1) :
    dimH (projectionImage e E) ≤ dimH E :=
  (projectionScalar_lipschitz e he).dimH_image_le E

/-- A unit-speed parametrization of an affine line is an isometry.
Lutz–Stull (2018), Section 1, affine-line geometry. -/
private theorem projection_line_isometry
    (z₀ u : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) :
    Isometry (fun t : ℝ => z₀ + t • u) := by
  apply Isometry.of_dist_eq
  intro t s
  calc
    dist (z₀ + t • u) (z₀ + s • u) =
        ‖(t - s) • u‖ := by
      rw [dist_eq_norm]
      congr 1
      rw [add_sub_add_left_eq_sub, sub_smul]
    _ = dist t s := by
      simp only [norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq]

/-- On a line with unit tangent, every nonperpendicular scalar
projection preserves the Hausdorff dimension of any subset.
No analyticity or measurability condition is required.
Lutz–Stull (2018), Theorem 2, affine-line-supported case. -/
theorem projection_dimH_lineSupported
    (e u z₀ : EuclideanSpace ℝ (Fin 2))
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hu : ‖u‖ = 1) (_he : ‖e‖ = 1)
    (hc : inner ℝ e u ≠ 0)
    (hE : E ⊆ Set.range (fun t : ℝ => z₀ + t • u)) :
    dimH (projectionImage e E) = dimH E := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => z₀ + t • u
  let T : Set ℝ := f ⁻¹' E
  let c : ℝ := inner ℝ e u
  let g : ℝ → ℝ := fun t => projectionScalar e (f t)
  have hf : Isometry f :=
    projection_line_isometry z₀ u hu
  have hEimage : f '' T = E := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      obtain ⟨t, rfl⟩ := hE hx
      exact ⟨t, hx, rfl⟩
  have hproj : projectionImage e E = g '' T := by
    change (projectionScalar e) '' E = g '' T
    rw [← hEimage, Set.image_image]
  have hg (t : ℝ) :
      g t = projectionScalar e z₀ + c * t := by
    dsimp only [g, f, projectionScalar, c]
    rw [inner_add_right, real_inner_smul_right]
    ring
  have hgdist (t s : ℝ) :
      dist (g t) (g s) = |c| * dist t s := by
    rw [hg t, hg s, Real.dist_eq, Real.dist_eq]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  let K : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  have hK : (K : ℝ) = |c| := rfl
  have hKne : (K : ℝ) ≠ 0 := by
    rw [hK]
    exact ne_of_gt (abs_pos.mpr hc)
  have hLip : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    simpa only [hgdist, hK] using
      (le_refl (|c| * dist t s))
  have hAnti : AntilipschitzWith K⁻¹ g := by
    apply AntilipschitzWith.of_le_mul_dist
    intro t s
    apply le_of_eq
    calc
      dist t s = ((K : ℝ)⁻¹ * (K : ℝ)) * dist t s := by
        simp [hKne]
      _ = ((K⁻¹ : ℝ≥0) : ℝ) * dist (g t) (g s) := by
        simp only [hgdist, NNReal.coe_inv, hK, mul_assoc]
  have hT :
      dimH (g '' T) = dimH T :=
    le_antisymm (hLip.dimH_image_le T) (hAnti.le_dimH_image T)
  calc
    dimH (projectionImage e E) = dimH (g '' T) := by rw [hproj]
    _ = dimH T := hT
    _ = dimH (f '' T) := (hf.dimH_image T).symm
    _ = dimH E := by rw [hEimage]

/-- For a unit tangent vector in the plane, at most two unit
directions are perpendicular to it.
Lutz–Stull (2018), Theorems 2–3, exceptional directions. -/
theorem projection_perpendicular_directions_finite
    (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    {e : EuclideanSpace ℝ (Fin 2) |
      ‖e‖ = 1 ∧ inner ℝ e u = 0}.Finite := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[-(u 1), u 0]
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = (1 : ℝ) := by
    simpa only [hu, one_pow, Fin.sum_univ_two] using
      (EuclideanSpace.real_norm_sq_eq u).symm
  have hsubset :
      {e : EuclideanSpace ℝ (Fin 2) |
        ‖e‖ = 1 ∧ inner ℝ e u = 0} ⊆
          ({v, -v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro e he
    change ‖e‖ = 1 ∧ inner ℝ e u = 0 at he
    obtain ⟨henorm, heort⟩ := he
    have he_sq : (e 0) ^ 2 + (e 1) ^ 2 = (1 : ℝ) := by
      simpa only [henorm, one_pow, Fin.sum_univ_two] using
        (EuclideanSpace.real_norm_sq_eq e).symm
    have hdot : e 0 * u 0 + e 1 * u 1 = 0 := by
      simpa only [PiLp.inner_apply, Fin.sum_univ_two,
        Real.inner_apply] using heort
    let c : ℝ := u 0 * e 1 - u 1 * e 0
    have hc_sq : c ^ 2 = 1 := by
      calc
        c ^ 2 =
            ((u 0) ^ 2 + (u 1) ^ 2) *
              ((e 0) ^ 2 + (e 1) ^ 2) -
                (e 0 * u 0 + e 1 * u 1) ^ 2 := by
                  dsimp only [c]
                  ring
        _ = 1 := by simp [hu_sq, he_sq, hdot]
    have he0 : e 0 = -(u 1) * c := by
      calc
        e 0 = ((u 0) ^ 2 + (u 1) ^ 2) * e 0 := by
          simp only [hu_sq, one_mul]
        _ = -(u 1) * c +
            (u 0) * (e 0 * u 0 + e 1 * u 1) := by
              dsimp only [c]
              ring
        _ = -(u 1) * c := by simp only [hdot, mul_zero, add_zero]
    have he1 : e 1 = (u 0) * c := by
      calc
        e 1 = ((u 0) ^ 2 + (u 1) ^ 2) * e 1 := by
          simp only [hu_sq, one_mul]
        _ = (u 0) * c +
            (u 1) * (e 0 * u 0 + e 1 * u 1) := by
              dsimp only [c]
              ring
        _ = (u 0) * c := by simp only [hdot, mul_zero, add_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (sq_eq_one_iff).mp hc_sq with hc | hc
    · left
      apply PiLp.ext
      intro i
      fin_cases i
      · simpa [v, hc] using he0
      · simpa [v, hc] using he1
    · right
      apply PiLp.ext
      intro i
      fin_cases i
      · simpa [v, hc] using he0
      · simpa [v, hc] using he1
  have hpair :
      ({v, -v} : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
    (Set.finite_singleton (-v)).insert v
  exact hpair.subset hsubset

/-- Projection of a singleton has Hausdorff dimension zero.
Lutz–Stull (2018), Theorems 2–3, singleton test. -/
theorem projection_dimH_singleton
    (e z : EuclideanSpace ℝ (Fin 2)) :
    dimH (projectionImage e
      ({z} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  simp only [projectionImage, Set.image_singleton, dimH_singleton]

/-- Projection of the empty set has Hausdorff dimension zero.
Lutz–Stull (2018), Theorems 2–3, empty-set test. -/
theorem projection_dimH_empty
    (e : EuclideanSpace ℝ (Fin 2)) :
    dimH (projectionImage e
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  simp only [projectionImage, Set.image_empty, dimH_empty]

end Kolmogorov.PointToSet
