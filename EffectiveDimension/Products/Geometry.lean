/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean product sets

The Euclidean product is represented by concatenating the coordinate
blocks in their natural order. The underlying squared distance is the
sum of the squared distances of the two blocks.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, MFCS 2017, Section 5, Theorem 9.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal

/-- The product of two Euclidean sets in the concatenated-coordinate
presentation. Lutz (2017), Section 5, product geometry. -/
def euclideanProductSet (m n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {z | ∃ x ∈ E, ∃ y ∈ F, z = euclideanAppend x y}

/-- Membership in the concatenated product is exactly the existence
of an element of each factor. Lutz (2017), Section 5. -/
theorem euclideanProductSet_mem_iff
    (m n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin (m + n))) :
    z ∈ euclideanProductSet m n E F ↔
      ∃ x ∈ E, ∃ y ∈ F, z = euclideanAppend x y :=
  Iff.rfl

/-- Concatenating points of the factors gives a point of their
Euclidean product. Lutz (2017), Section 5. -/
theorem euclideanAppend_mem_productSet
    {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ E) (hy : y ∈ F) :
    euclideanAppend x y ∈ euclideanProductSet m n E F := by
  exact ⟨x, hx, y, hy, rfl⟩

/-- The Euclidean product of nonempty sets is nonempty.
Lutz (2017), Theorem 9, nonempty-factor convention. -/
theorem euclideanProductSet_nonempty
    (m n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (hF : F.Nonempty) :
    (euclideanProductSet m n E F).Nonempty := by
  obtain ⟨x, hx⟩ := hE
  obtain ⟨y, hy⟩ := hF
  exact ⟨euclideanAppend x y,
    euclideanAppend_mem_productSet hx hy⟩

/-- An empty factor gives an empty Euclidean product, explaining
the nonemptiness convention in the Hausdorff product inequality.
Lutz (2017), Theorem 9, empty-factor test. -/
theorem euclideanProductSet_empty_right
    (m n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m))) :
    euclideanProductSet m n E
      (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  ext z
  simp only [euclideanProductSet_mem_iff]
  simp

/-- An empty first factor also gives an empty product.
Lutz (2017), Theorem 9, empty-factor test. -/
theorem euclideanProductSet_empty_left
    (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanProductSet m n
      (∅ : Set (EuclideanSpace ℝ (Fin m))) F = ∅ := by
  ext z
  simp only [euclideanProductSet_mem_iff]
  simp

/-- Distances between concatenations are symmetric under
interchanging the two coordinate blocks; this is the metric
part of the Euclidean block-swap isometry.
Lutz (2017), Section 3, Euclidean coordinate permutations. -/
theorem euclideanAppend_swap_dist
    {m n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanAppend x y) (euclideanAppend x' y') =
      dist (euclideanAppend y x) (euclideanAppend y' x') := by
  apply le_antisymm
  · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simp only [euclideanAppend_dist_sq]
    exact le_of_eq (add_comm _ _)
  · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simp only [euclideanAppend_dist_sq]
    exact le_of_eq (add_comm _ _)

end Kolmogorov.PointToSet
