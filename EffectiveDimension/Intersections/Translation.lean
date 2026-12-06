/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.Geometry

/-!
# Translated intersections and extended-real subtraction

Translation identifies membership in an intersection with membership
of a concatenated point in a Euclidean product. Truncated subtraction
then isolates a dimension bound after a finite-dimensional shift.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, MFCS 2017, Section 5; TOCT 2021.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal

/-- Translation of a Euclidean set by a vector, as used in
Lutz (2017), Section 5, intersection geometry. -/
def euclideanTranslatedSet
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun y => y + z) '' F

/-- A point belongs to the translate of a Euclidean set exactly
when subtracting the translation vector puts it in the original set.
Lutz (2017), Section 5, intersection geometry. -/
theorem euclideanTranslatedSet_mem_iff
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (x z : EuclideanSpace ℝ (Fin n)) :
    x ∈ euclideanTranslatedSet n F z ↔ x - z ∈ F := by
  change (∃ y ∈ F, y + z = x) ↔ x - z ∈ F
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - z, hx, sub_add_cancel x z⟩

/-- A point of the intersection with a translate determines
a product point with second coordinate given by its difference
from the translation vector.
Lutz (2017), Section 5, intersection geometry. -/
theorem euclidean_intersection_mem_product
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (x z : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ E ∩ euclideanTranslatedSet n F z) :
    euclideanAppend x (x - z) ∈ euclideanProductSet n n E F := by
  exact euclideanAppend_mem_productSet hx.1
    ((euclideanTranslatedSet_mem_iff n F x z).mp hx.2)

/-- For a finite natural shift, an extended nonnegative real
addition bound yields the corresponding truncated-subtraction
bound, including when the upper bound is infinite.
Lutz (2017), Section 5, intersection dimension arithmetic. -/
theorem euclideanIntersection_sub_of_add_le
    (n : ℕ) (d D : ℝ≥0∞)
    (h : (n : ℝ≥0∞) + d ≤ D) :
    d ≤ D - (n : ℝ≥0∞) := by
  exact ENNReal.le_sub_of_add_le_left (by simp) h

end Kolmogorov.PointToSet
