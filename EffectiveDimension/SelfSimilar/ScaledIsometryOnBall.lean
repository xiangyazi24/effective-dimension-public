/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaled isometries on Euclidean balls

Distance scaling on a set containing an ambient ball determines a
linear isometry after translation and normalization. A finite
orthogonal frame in the ball supplies the orthonormal basis of image
directions. The resulting affine formula proves that the image of the
ball contains the ambient ball with the scaled radius.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar
Fractals, Section 5 and Theorem 6.6, interior balls in cylinders.
-/

namespace Kolmogorov.PointToSet

open Metric Set
open scoped BigOperators

noncomputable section

private theorem scaledIsometry_inner_sub {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q x y : D) :
    inner ℝ (f x - f q) (f y - f q) =
      c ^ 2 * inner ℝ
        ((x : EuclideanSpace ℝ (Fin n)) - q)
        ((y : EuclideanSpace ℝ (Fin n)) - q) := by
  have hx : ‖f x - f q‖ =
      c * ‖(x : EuclideanSpace ℝ (Fin n)) - q‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hf x q
  have hy : ‖f y - f q‖ =
      c * ‖(y : EuclideanSpace ℝ (Fin n)) - q‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hf y q
  have hxy : ‖f x - f y‖ =
      c * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hf x y
  have hout := norm_sub_sq_real (f x - f q) (f y - f q)
  have hin := norm_sub_sq_real
    ((x : EuclideanSpace ℝ (Fin n)) - q)
    ((y : EuclideanSpace ℝ (Fin n)) - q)
  have hsubOut : (f x - f q) - (f y - f q) = f x - f y := by
    abel
  have hsubIn :
      ((x : EuclideanSpace ℝ (Fin n)) - q) -
        ((y : EuclideanSpace ℝ (Fin n)) - q) =
        (x : EuclideanSpace ℝ (Fin n)) - y := by
    abel
  rw [hsubOut, hxy, hx, hy] at hout
  rw [hsubIn] at hin
  have hscaled := congrArg (fun t : ℝ => c ^ 2 * t) hin
  nlinarith only [hout, hscaled]

private def normalizedImageFrame {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) (q : D)
    (c a : ℝ) (p : Fin n → D) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  (c * a)⁻¹ • (f (p i) - f q)

private theorem frame_displacement {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (q : D) (a : ℝ) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i)
    (i : Fin n) :
    (p i : EuclideanSpace ℝ (Fin n)) - q =
      a • EuclideanSpace.basisFun (Fin n) ℝ i := by
  rw [hp i]
  abel

private theorem normalizedImageFrame_orthonormal {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i) :
    Orthonormal ℝ (normalizedImageFrame f q c a p) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  dsimp only [normalizedImageFrame]
  rw [real_inner_smul_left, real_inner_smul_right,
    scaledIsometry_inner_sub f hf q,
    frame_displacement q a p hp i,
    frame_displacement q a p hp j,
    real_inner_smul_left, real_inner_smul_right,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite]
  split_ifs <;> field_simp [hc.ne', ha.ne']

private noncomputable def normalizedImageBasis {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := by
  classical
  have horth : Orthonormal ℝ (normalizedImageFrame f q c a p) :=
    normalizedImageFrame_orthonormal f hc hf q a ha p hp
  have hcard : Fintype.card (Fin n) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp
  have hspan : Submodule.span ℝ
      (Set.range (normalizedImageFrame f q c a p)) = ⊤ :=
    horth.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  exact OrthonormalBasis.mk horth hspan.ge

private theorem normalizedImageBasis_apply {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i)
    (i : Fin n) :
    normalizedImageBasis f hc hf q a ha p hp i =
      normalizedImageFrame f q c a p i := by
  classical
  simp only [normalizedImageBasis, OrthonormalBasis.coe_mk]

private theorem normalizedImageFrame_inner_coordinate {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i)
    (x : D) (i : Fin n) :
    inner ℝ (normalizedImageFrame f q c a p i)
      ((c⁻¹ : ℝ) • (f x - f q)) =
      (((x : EuclideanSpace ℝ (Fin n)) - q) i) := by
  dsimp only [normalizedImageFrame]
  rw [real_inner_smul_left, real_inner_smul_right,
    scaledIsometry_inner_sub f hf q,
    frame_displacement q a p hp i,
    real_inner_smul_left, EuclideanSpace.basisFun_inner]
  field_simp [hc.ne', ha.ne']

private theorem normalizedImageBasis_coordinates {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i)
    (x : D) :
    (normalizedImageBasis f hc hf q a ha p hp).repr
      ((c⁻¹ : ℝ) • (f x - f q)) =
      (x : EuclideanSpace ℝ (Fin n)) - q := by
  classical
  ext i
  rw [OrthonormalBasis.repr_apply_apply,
    normalizedImageBasis_apply f hc hf q a ha p hp i,
    normalizedImageFrame_inner_coordinate f hc hf q a ha p hp x i]

/-- A similarity on a Euclidean set containing a translated orthogonal
frame has an affine formula with a linear isometry equivalence.
The equivalence is derived from the distance equations.
Lutz--Mayordomo, Section 5 and Theorem 6.6. -/
theorem scaledIsometry_linearIsometryEquiv_of_frame {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i, L (EuclideanSpace.basisFun (Fin n) ℝ i) =
        (c * a)⁻¹ • (f (p i) - f q)) ∧
      ∀ x : D, f x =
        f q + c • L ((x : EuclideanSpace ℝ (Fin n)) - q) := by
  classical
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    normalizedImageBasis f hc hf q a ha p hp
  have hb : ∀ i : Fin n, b i = normalizedImageFrame f q c a p i := by
    intro i
    exact normalizedImageBasis_apply f hc hf q a ha p hp i
  refine ⟨b.repr.symm, ?_, ?_⟩
  · intro i
    rw [EuclideanSpace.basisFun_apply, b.repr_symm_single]
    simpa only [normalizedImageFrame] using hb i
  · intro x
    have hcoordinates :
        b.repr ((c⁻¹ : ℝ) • (f x - f q)) =
          (x : EuclideanSpace ℝ (Fin n)) - q := by
      exact normalizedImageBasis_coordinates f hc hf q a ha p hp x
    have hvector :
        (c⁻¹ : ℝ) • (f x - f q) =
          b.repr.symm ((x : EuclideanSpace ℝ (Fin n)) - q) := by
      apply b.repr.injective
      rw [hcoordinates, b.repr.apply_symm_apply]
    calc
      f x = f q + c • ((c⁻¹ : ℝ) • (f x - f q)) := by
        simp only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        abel
      _ = f q + c •
          b.repr.symm ((x : EuclideanSpace ℝ (Fin n)) - q) := by
        rw [hvector]

/-- The affine formula of a similarity is determined by its values on
a translated orthogonal frame, with explicit coordinate coefficients.
Lutz--Mayordomo, Section 5 and Theorem 6.6, finite similarity data. -/
theorem scaledIsometry_eq_affine_frame {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (a : ℝ) (ha : 0 < a) (p : Fin n → D)
    (hp : ∀ i, (p i : EuclideanSpace ℝ (Fin n)) =
      (q : EuclideanSpace ℝ (Fin n)) +
        a • EuclideanSpace.basisFun (Fin n) ℝ i)
    (x : D) :
    f x = f q + ∑ i : Fin n,
      (((x : EuclideanSpace ℝ (Fin n)) - q) i / a) •
        (f (p i) - f q) := by
  obtain ⟨L, hLb, hL⟩ :=
    scaledIsometry_linearIsometryEquiv_of_frame f hc hf q a ha p hp
  have hsum :
      (x : EuclideanSpace ℝ (Fin n)) - q =
        ∑ i : Fin n, (((x : EuclideanSpace ℝ (Fin n)) - q) i) •
          EuclideanSpace.basisFun (Fin n) ℝ i := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
        ((x : EuclideanSpace ℝ (Fin n)) - q)).symm
  rw [hL x]
  congr 1
  calc
    c • L ((x : EuclideanSpace ℝ (Fin n)) - q) =
        c • L (∑ i : Fin n,
          (((x : EuclideanSpace ℝ (Fin n)) - q) i) •
            EuclideanSpace.basisFun (Fin n) ℝ i) :=
      congrArg (fun v => c • L v) hsum
    _ = ∑ i : Fin n,
        c • ((((x : EuclideanSpace ℝ (Fin n)) - q) i) •
          L (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
      simp only [map_sum, map_smul, Finset.smul_sum]
    _ = ∑ i : Fin n,
        (((x : EuclideanSpace ℝ (Fin n)) - q) i / a) •
          (f (p i) - f q) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hLb i, smul_smul, smul_smul]
      congr 1
      field_simp [hc.ne', ha.ne']

private theorem half_frame_mem_ball {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (q : D) (r : ℝ) (hr : 0 < r) (i : Fin n) :
    (q : EuclideanSpace ℝ (Fin n)) +
        (r / 2) • EuclideanSpace.basisFun (Fin n) ℝ i ∈
      Metric.ball (q : EuclideanSpace ℝ (Fin n)) r := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub :
      ((q : EuclideanSpace ℝ (Fin n)) +
        (r / 2) • EuclideanSpace.basisFun (Fin n) ℝ i) - q =
      (r / 2) • EuclideanSpace.basisFun (Fin n) ℝ i := by
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (half_pos hr),
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one, mul_one]
  exact half_lt_self hr

private def halfFramePoint {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (q : D) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball (q : EuclideanSpace ℝ (Fin n)) r ⊆ D)
    (i : Fin n) : D :=
  ⟨(q : EuclideanSpace ℝ (Fin n)) +
      (r / 2) • EuclideanSpace.basisFun (Fin n) ℝ i,
    hball (half_frame_mem_ball q r hr i)⟩

/-- A Euclidean distance-scaling map on a set containing an ambient
ball maps that ball onto the ambient ball with the scaled radius.
This inclusion supplies the interior balls of similarity cylinders.
Lutz--Mayordomo, Section 5 and Theorem 6.6. -/
theorem scaledIsometry_ball_image {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (f : D → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : D, dist (f x) (f y) = c * dist x y)
    (q : D) (r : ℝ)
    (hball : Metric.ball (q : EuclideanSpace ℝ (Fin n)) r ⊆ D) :
    Metric.ball (f q) (c * r) ⊆
      f '' {x : D |
        (x : EuclideanSpace ℝ (Fin n)) ∈
          Metric.ball (q : EuclideanSpace ℝ (Fin n)) r} := by
  intro z hz
  have hcr : 0 < c * r :=
    lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz)
  have hr : 0 < r := by
    by_contra hnot
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hc.le
      (le_of_not_gt hnot)
    exact (not_lt_of_ge hnonpos) hcr
  obtain ⟨L, hLb, hL⟩ :=
    scaledIsometry_linearIsometryEquiv_of_frame f hc hf q (r / 2)
      (half_pos hr) (halfFramePoint q r hr hball) (fun i => rfl)
  have hsub :
      ((q : EuclideanSpace ℝ (Fin n)) +
        L.symm ((c⁻¹ : ℝ) • (z - f q))) - q =
      L.symm ((c⁻¹ : ℝ) • (z - f q)) := by
    abel
  have hx :
      (q : EuclideanSpace ℝ (Fin n)) +
        L.symm ((c⁻¹ : ℝ) • (z - f q)) ∈
      Metric.ball (q : EuclideanSpace ℝ (Fin n)) r := by
    rw [Metric.mem_ball, dist_eq_norm, hsub, L.symm.norm_map,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    have hzNorm : ‖z - f q‖ < c * r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    calc
      c⁻¹ * ‖z - f q‖ < c⁻¹ * (c * r) :=
        mul_lt_mul_of_pos_left hzNorm (inv_pos.mpr hc)
      _ = r := by field_simp [hc.ne']
  refine ⟨⟨(q : EuclideanSpace ℝ (Fin n)) +
    L.symm ((c⁻¹ : ℝ) • (z - f q)), hball hx⟩, hx, ?_⟩
  calc
    f ⟨(q : EuclideanSpace ℝ (Fin n)) +
        L.symm ((c⁻¹ : ℝ) • (z - f q)), hball hx⟩ =
      f q + c • L
        (((q : EuclideanSpace ℝ (Fin n)) +
          L.symm ((c⁻¹ : ℝ) • (z - f q))) - q) := hL _
    _ = z := by
      rw [hsub, L.apply_symm_apply, smul_smul]
      simp only [mul_inv_cancel₀ hc.ne', one_smul]
      abel

end

end Kolmogorov.PointToSet
