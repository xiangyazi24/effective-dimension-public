/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Intersections.TranslationTheorem
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Similarity images and translated intersections

For each prescribed positive scale and orthogonal transformation, the
Hausdorff dimension of a Euclidean product is preserved by transforming
its second factor. The translated-intersection theorem then gives the
Hausdorff intersection bound for almost every translation.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, MFCS 2017, Corollary 7, equation (4).
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped Topology ENNReal

/-- The image of a Euclidean set under a dilation and orthogonal transformation.
Lutz (2017), Corollary 7, similarity transformations. -/
def euclideanScaledOrthogonalImage
    (n : ℕ) (r : ℝ)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun y => r • O y) '' F

/-- The canonical linear identification of concatenated Euclidean coordinates
with their two blocks sends a concatenation to its constituent pair.
Lutz (2017), Corollary 7, product coordinates. -/
private theorem euclideanFinAddEquivProd_append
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

/-- An orthogonal equivalence followed by a nonzero scalar dilation is a
continuous linear equivalence.
Lutz (2017), Corollary 7, bi-Lipschitz similarities. -/
private noncomputable def euclideanScaledOrthogonalEquiv
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  O.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The continuous linear similarity acts by orthogonal transformation and
scalar dilation.
Lutz (2017), Corollary 7, similarity action. -/
private theorem euclideanScaledOrthogonalEquiv_apply
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    euclideanScaledOrthogonalEquiv n r hr O y = r • O y := by
  change (Units.mk0 r hr : ℝˣ) • O y = r • O y
  simp [Units.smul_def]

/-- A continuous linear equivalence on concatenated coordinates changes
the second block by an invertible similarity and leaves the first fixed.
Lutz (2017), Corollary 7, product bi-Lipschitz map. -/
private noncomputable def euclideanProductSimilarityEquiv
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + n)) :=
  ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := n)).trans
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      (euclideanScaledOrthogonalEquiv n r hr O))).trans
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := n)).symm

/-- The block similarity sends each concatenation to the concatenation
with its transformed second block.
Lutz (2017), Corollary 7, product similarity formula. -/
private theorem euclideanProductSimilarityEquiv_append
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanProductSimilarityEquiv n r hr O (euclideanAppend x y) =
      euclideanAppend x (r • O y) := by
  let e : EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := n)
  let f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      (euclideanScaledOrthogonalEquiv n r hr O)
  have hleft : e (euclideanAppend x y) = (x, y) :=
    euclideanFinAddEquivProd_append n n x y
  have hright :
      e (euclideanAppend x (r • O y)) = (x, r • O y) :=
    euclideanFinAddEquivProd_append n n x (r • O y)
  have hblock : f (x, y) = (x, r • O y) := by
    change (x, euclideanScaledOrthogonalEquiv n r hr O y) =
      (x, r • O y)
    rw [euclideanScaledOrthogonalEquiv_apply]
  have hcomposition :
      euclideanProductSimilarityEquiv n r hr O (euclideanAppend x y) =
        e.symm (f (e (euclideanAppend x y))) := by
    rfl
  apply e.injective
  rw [hcomposition, e.apply_symm_apply, hleft, hblock, hright]

/-- Transforming the second factor is exactly the image under the
continuous linear block similarity, including for empty factors.
Lutz (2017), Corollary 7, Euclidean product identity. -/
private theorem euclideanProductSimilarity_image
    (n : ℕ) (r : ℝ) (hr : r ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanProductSet n n E (euclideanScaledOrthogonalImage n r O F) =
      euclideanProductSimilarityEquiv n r hr O ''
        euclideanProductSet n n E F := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    change (∃ v ∈ F, r • O v = y) at hy
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨euclideanAppend x v, euclideanAppend_mem_productSet hx hv, ?_⟩
    exact euclideanProductSimilarityEquiv_append n r hr O x v
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    rw [euclideanProductSimilarityEquiv_append]
    exact euclideanAppend_mem_productSet hx ⟨y, hy, rfl⟩

/-- Replacing the second factor by any positive dilation of its orthogonal
image preserves the Hausdorff dimension of the Euclidean product.
This holds for arbitrary, including empty and non-Borel, sets.
Lutz (2017), Corollary 7, product bi-Lipschitz invariance. -/
theorem euclideanProduct_dimH_scaledOrthogonal
    (n : ℕ) (r : ℝ) (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet n n E
      (euclideanScaledOrthogonalImage n r O F)) =
    dimH (euclideanProductSet n n E F) := by
  rw [euclideanProductSimilarity_image n r (ne_of_gt hr) O E F]
  exact (euclideanProductSimilarityEquiv n r (ne_of_gt hr) O).dimH_image _

/-- For each prescribed positive scale and orthogonal transformation,
the Hausdorff dimension of the intersection with the transformed
translate is bounded by the original product dimension minus the
ambient dimension, for Lebesgue-almost every translation.
Lutz (2017), Corollary 7, equation (4), fixed similarity parameters. -/
theorem euclideanIntersection_similarity_dimH_ae
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      dimH (E ∩
        euclideanTranslatedSet n
          (euclideanScaledOrthogonalImage n r O F) z) ≤
      dimH (euclideanProductSet n n E F) - (n : ℝ≥0∞) := by
  have hProduct :=
    euclideanProduct_dimH_scaledOrthogonal n r hr O E F
  filter_upwards
    [euclideanIntersection_dimH_ae n hn E
      (euclideanScaledOrthogonalImage n r O F)] with z hz
  rw [hProduct] at hz
  exact hz

/-- For each orthogonal transformation, including reflections, the
rigid-motion intersection bound holds for almost every translation.
Lutz (2017), Corollary 7, isometric specialization. -/
theorem euclideanIntersection_rigidMotion_dimH_ae
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      dimH (E ∩
        euclideanTranslatedSet n
          (euclideanScaledOrthogonalImage n 1 O F) z) ≤
      dimH (euclideanProductSet n n E F) - (n : ℝ≥0∞) := by
  exact euclideanIntersection_similarity_dimH_ae
    n hn E F 1 (zero_lt_one : (0 : ℝ) < 1) O

/-- The fixed-similarity Hausdorff intersection estimate in the real
maximum-of-zero form, with no measurability assumptions on the sets.
Lutz (2017), Corollary 7, equation (4), real dimension convention. -/
theorem euclideanIntersection_similarity_dimH_ae_real
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (hr : 0 < r)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (dimH (E ∩
        euclideanTranslatedSet n
          (euclideanScaledOrthogonalImage n r O F) z)).toReal ≤
      max (0 : ℝ)
        ((dimH (euclideanProductSet n n E F)).toReal - (n : ℝ)) := by
  have hFinite :
      dimH (euclideanProductSet n n E F) ≠ ⊤ :=
    Real.dimH_ne_top (euclideanProductSet n n E F)
  have hDifference :
      dimH (euclideanProductSet n n E F) - (n : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite tsub_le_self
  filter_upwards
    [euclideanIntersection_similarity_dimH_ae n hn E F r hr O] with z hz
  calc
    (dimH (E ∩
      euclideanTranslatedSet n
        (euclideanScaledOrthogonalImage n r O F) z)).toReal ≤
        (dimH (euclideanProductSet n n E F) - (n : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono hDifference hz
    _ = max (0 : ℝ)
          ((dimH (euclideanProductSet n n E F)).toReal - (n : ℝ)) :=
      euclideanIntersection_toReal_sub_nat n
        (dimH (euclideanProductSet n n E F)) hFinite

end Kolmogorov.PointToSet
