/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.PackingLipschitz
import EffectiveDimension.Projections.LineSupported
import EffectiveDimension.Intersections.Similarity
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Packing dimension under line projection and product similarities

Unit-direction scalar projections do not increase specified-radius packing
dimension. On a supported affine line, nonperpendicular projections preserve
packing dimension. In Euclidean products, an orthogonal transformation and
a positive dilation of the second factor preserve packing dimension, giving
the translated-intersection estimate for each prescribed similarity.

Lutz–Stull (2018), *Projection Theorems Using Effective Dimension*,
planar projection geometry; Neil Lutz (2017), *Fractal Intersections and
Products via Algorithmic Dimension*, Theorem 8 and the packing analogue
of Corollary 7.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-- A unit-direction scalar projection does not increase the
specified-radius packing dimension of an arbitrary planar set.
Lutz–Stull (2018), Theorem 3, Lipschitz upper estimate. -/
theorem projection_metricPacking_le
    (e : EuclideanSpace ℝ (Fin 2))
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (he : ‖e‖ = 1) :
    metricPackingDimension (projectionImage e E) ≤
      metricPackingDimension E := by
  change metricPackingDimension ((projectionScalar e) '' E) ≤
    metricPackingDimension E
  exact metricPackingDimension_image_le_of_lipschitz
    (projectionScalar_lipschitz e he) E

/-- On a line with unit tangent, any nonperpendicular scalar
projection preserves specified-radius packing dimension for every
subset of the line, including non-Borel and empty subsets.
Lutz–Stull (2018), Theorem 3, affine-line similarity case. -/
theorem projection_metricPacking_lineSupported
    (e u z₀ : EuclideanSpace ℝ (Fin 2))
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hu : ‖u‖ = 1) (_he : ‖e‖ = 1)
    (hc : inner ℝ e u ≠ 0)
    (hE : E ⊆ Set.range (fun t : ℝ => z₀ + t • u)) :
    metricPackingDimension (projectionImage e E) =
      metricPackingDimension E := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => z₀ + t • u
  let T : Set ℝ := f ⁻¹' E
  let c : ℝ := inner ℝ e u
  let g : ℝ → ℝ := fun t => projectionScalar e (f t)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro t s
    calc
      dist (z₀ + t • u) (z₀ + s • u) =
          ‖(t - s) • u‖ := by
        rw [dist_eq_norm]
        congr 1
        rw [add_sub_add_left_eq_sub, sub_smul]
      _ = dist t s := by
        simp only [norm_smul, hu, mul_one,
          Real.norm_eq_abs, Real.dist_eq]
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
      metricPackingDimension (g '' T) =
        metricPackingDimension T :=
    metricPackingDimension_image_eq_of_bilipschitz hLip hAnti T
  calc
    metricPackingDimension (projectionImage e E) =
        metricPackingDimension (g '' T) := by rw [hproj]
    _ = metricPackingDimension T := hT
    _ = metricPackingDimension (f '' T) :=
      (Kolmogorov.PointToSet.Isometry.metricPackingDimension_image hf T).symm
    _ = metricPackingDimension E := by rw [hEimage]

/-- The Euclidean coordinate equivalence extracts the two blocks
of a concatenated vector.
Lutz (2017), Corollary 7, Euclidean product coordinates. -/
private theorem euclideanPackingFinAdd_append
    (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := n))
      (euclideanAppend x y) = (x, y) := by
  apply Prod.ext
  · ext i
    change euclideanAppend x y (Fin.castAdd n i) = x i
    exact euclideanAppend_castAdd x y i
  · ext j
    change euclideanAppend x y (Fin.natAdd m j) = y j
    exact euclideanAppend_natAdd x y j

/-- A nonzero scalar dilation after an orthogonal equivalence
is a continuous linear equivalence.
Lutz (2017), Corollary 7, similarity geometry. -/
private noncomputable def euclideanPackingScaledOrthogonalEquiv
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  O.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n))

/-- The continuous linear similarity acts by the indicated
orthogonal transformation and scalar dilation.
Lutz (2017), Corollary 7, similarity action. -/
private theorem euclideanPackingScaledOrthogonalEquiv_apply
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    euclideanPackingScaledOrthogonalEquiv n r hr O y =
      r • O y := by
  change (Units.mk0 r hr : ℝˣ) • O y = r • O y
  simp [Units.smul_def]

/-- The block-diagonal similarity fixes the first Euclidean block
and applies the prescribed invertible similarity to the second.
Lutz (2017), Corollary 7, product similarity geometry. -/
private noncomputable def euclideanPackingProductSimilarityEquiv
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + n)) :=
  ((EuclideanSpace.finAddEquivProd
      (𝕜 := ℝ) (n := n) (m := n)).trans
    ((ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin n))).prodCongr
      (euclideanPackingScaledOrthogonalEquiv n r hr O))).trans
    (EuclideanSpace.finAddEquivProd
      (𝕜 := ℝ) (n := n) (m := n)).symm

/-- The product similarity transforms only the second block
of a concatenated Euclidean point.
Lutz (2017), Corollary 7, product similarity formula. -/
private theorem euclideanPackingProductSimilarityEquiv_append
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanPackingProductSimilarityEquiv n r hr O
      (euclideanAppend x y) =
        euclideanAppend x (r • O y) := by
  let e : EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.finAddEquivProd
      (𝕜 := ℝ) (n := n) (m := n)
  let f :
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin n))).prodCongr
        (euclideanPackingScaledOrthogonalEquiv n r hr O)
  have hleft : e (euclideanAppend x y) = (x, y) :=
    euclideanPackingFinAdd_append n n x y
  have hright :
      e (euclideanAppend x (r • O y)) = (x, r • O y) :=
    euclideanPackingFinAdd_append n n x (r • O y)
  have hblock : f (x, y) = (x, r • O y) := by
    change (x, euclideanPackingScaledOrthogonalEquiv
      n r hr O y) = (x, r • O y)
    rw [euclideanPackingScaledOrthogonalEquiv_apply]
  have hcomposition :
      euclideanPackingProductSimilarityEquiv n r hr O
        (euclideanAppend x y) =
          e.symm (f (e (euclideanAppend x y))) := by
    rfl
  apply e.injective
  rw [hcomposition, e.apply_symm_apply, hleft, hblock, hright]

/-- A product with the second factor transformed by an invertible
similarity is the image of the original product under the
corresponding continuous linear block equivalence.
Lutz (2017), Corollary 7, product identity. -/
private theorem euclideanPackingProductSimilarity_image
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n))
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanProductSet n n E
      (euclideanScaledOrthogonalImage n r O F) =
    euclideanPackingProductSimilarityEquiv n r hr O ''
      euclideanProductSet n n E F := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    change (∃ v ∈ F, r • O v = y) at hy
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨euclideanAppend x v,
      euclideanAppend_mem_productSet hx hv, ?_⟩
    exact euclideanPackingProductSimilarityEquiv_append n r hr O x v
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    rw [euclideanPackingProductSimilarityEquiv_append]
    exact euclideanAppend_mem_productSet hx ⟨y, hy, rfl⟩

/-- Applying a prescribed positive dilation and orthogonal
transformation to the second factor of a Euclidean product
preserves specified-radius packing dimension, including for
empty and arbitrary nonmeasurable factors.
Lutz (2017), Corollary 7, product similarity argument;
packing version via Theorem 8. -/
theorem euclideanProduct_metricPacking_scaledOrthogonal
    (n : ℕ) (r : ℝ) (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n))
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    metricPackingDimension (euclideanProductSet n n E
      (euclideanScaledOrthogonalImage n r O F)) =
    metricPackingDimension (euclideanProductSet n n E F) := by
  rw [euclideanPackingProductSimilarity_image
    n r (ne_of_gt hr) O E F]
  exact Kolmogorov.PointToSet.ContinuousLinearEquiv.metricPackingDimension_image
    (euclideanPackingProductSimilarityEquiv n r (ne_of_gt hr) O) _

/-- For any prescribed positive dilation and orthogonal map,
the packing dimension of almost every translated intersection
is bounded by the packing dimension of the original product,
minus the ambient dimension using truncated subtraction.
This is the packing analogue of Corollary 7, **not printed as a
separate packing corollary in Lutz (2017)**; it follows from
Theorem 8 by the same product-similarity argument. -/
theorem euclideanIntersection_similarity_metricPacking_ae
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      metricPackingDimension (E ∩
        euclideanTranslatedSet n
          (euclideanScaledOrthogonalImage n r O F) z) ≤
      metricPackingDimension (euclideanProductSet n n E F) -
        (n : ℝ≥0∞) := by
  have hProduct :=
    euclideanProduct_metricPacking_scaledOrthogonal n r hr O E F
  filter_upwards
    [euclideanIntersection_metricPacking_ae n hn E
      (euclideanScaledOrthogonalImage n r O F)] with z hz
  rw [hProduct] at hz
  exact hz

end Kolmogorov.PointToSet
