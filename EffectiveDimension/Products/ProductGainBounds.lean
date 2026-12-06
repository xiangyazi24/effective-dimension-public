/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ProductPacking
import EffectiveDimension.Products.BlockSwap
import EffectiveDimension.Intersections.TranslationTheorem
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Hausdorff product symmetry and packing-dimension gain bounds

Interchanging coordinate blocks preserves the Hausdorff dimension
of an arbitrary Euclidean product. The mixed Hausdorff-packing
product bound then controls the Hausdorff product gain, both with
extended nonnegative and with ordinary real subtraction.

Empty factors and zero-dimensional coordinate spaces are treated
without a positivity assumption on the ambient dimension.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Theorem 2 and the product inequalities of Theorem 9.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal

private theorem euclideanProduct_lowerPointSup_swap
    (m n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (A : Set ℕ) :
    (⨆ z ∈ euclideanProductSet m n E F,
      (staticPointDimensions (euclideanPresentation (m + n)) A z).1) =
    (⨆ z ∈ euclideanProductSet n m F E,
      (staticPointDimensions (euclideanPresentation (n + m)) A z).1) := by
  apply le_antisymm
  · apply iSup_le
    intro z
    apply iSup_le
    intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      (euclideanProductSet_mem_iff m n E F z).mp hz
    subst z
    calc
      (staticPointDimensions (euclideanPresentation (m + n)) A
          (euclideanAppend x y)).1 =
          (staticPointDimensions (euclideanPresentation (n + m)) A
            (euclideanAppend y x)).1 :=
        euclideanAppend_dimension_swap m n A x y
      _ ≤ ⨆ z ∈ euclideanProductSet n m F E,
            (staticPointDimensions (euclideanPresentation (n + m)) A z).1 :=
        le_iSup_of_le (euclideanAppend y x)
          (le_iSup_of_le (euclideanAppend_mem_productSet hy hx) le_rfl)
  · apply iSup_le
    intro z
    apply iSup_le
    intro hz
    obtain ⟨y, hy, x, hx, hxy⟩ :=
      (euclideanProductSet_mem_iff n m F E z).mp hz
    subst z
    calc
      (staticPointDimensions (euclideanPresentation (n + m)) A
          (euclideanAppend y x)).1 =
          (staticPointDimensions (euclideanPresentation (m + n)) A
            (euclideanAppend x y)).1 :=
        euclideanAppend_dimension_swap n m A y x
      _ ≤ ⨆ z ∈ euclideanProductSet m n E F,
            (staticPointDimensions (euclideanPresentation (m + n)) A z).1 :=
        le_iSup_of_le (euclideanAppend x y)
          (le_iSup_of_le (euclideanAppend_mem_productSet hx hy) le_rfl)

/-- Hausdorff dimension is invariant under transposing the two
Euclidean coordinate blocks, including empty sets and zero-dimensional
coordinate spaces. N. Lutz, Fractal Intersections and Products,
Theorems 2 and 9. -/
theorem euclideanProduct_dimH_swap
    (m n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n E F) =
      dimH (euclideanProductSet n m F E) := by
  calc
    dimH (euclideanProductSet m n E F) =
        ⨅ A : Set ℕ, ⨆ z ∈ euclideanProductSet m n E F,
          (staticPointDimensions (euclideanPresentation (m + n))
            A z).1 :=
      classicalPointToSet (euclideanPresentation (m + n))
        (euclideanProductSet m n E F)
    _ = ⨅ A : Set ℕ, ⨆ z ∈ euclideanProductSet n m F E,
          (staticPointDimensions (euclideanPresentation (n + m))
            A z).1 :=
      iInf_congr (fun A => euclideanProduct_lowerPointSup_swap m n E F A)
    _ = dimH (euclideanProductSet n m F E) :=
      (classicalPointToSet (euclideanPresentation (n + m))
        (euclideanProductSet n m F E)).symm

/-- The mixed Hausdorff-packing product inequality with the
packing dimension on the first factor, obtained by interchanging
the coordinate blocks. N. Lutz, Fractal Intersections and Products,
Theorem 2, using Theorem 9(8). -/
theorem euclideanProduct_dimH_le_packing_add_dimH
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n E F) ≤
      metricPackingDimension E + dimH F := by
  calc
    dimH (euclideanProductSet m n E F) =
        dimH (euclideanProductSet n m F E) :=
      euclideanProduct_dimH_swap m n E F
    _ ≤ dimH F + metricPackingDimension E :=
      euclideanProduct_dimension_hausdorff_upper n m hn hm F E
    _ = metricPackingDimension E + dimH F := add_comm _ _

private theorem euclideanZeroPoint_eq
    (x y : EuclideanSpace ℝ (Fin 0)) : x = y := by
  ext i
  exact Fin.elim0 i

private theorem euclideanZero_dimH
    (E : Set (EuclideanSpace ℝ (Fin 0))) : dimH E = 0 := by
  apply dimH_subsingleton
  intro x hx y hy
  exact euclideanZeroPoint_eq x y

/-- Every subset of the zero-dimensional Euclidean space has zero
packing dimension. N. Lutz, Fractal Intersections and Products,
Theorem 2, zero-dimensional boundary. -/
theorem euclideanPackingDimension_zero
    (E : Set (EuclideanSpace ℝ (Fin 0))) :
    metricPackingDimension E = 0 := by
  apply le_antisymm
  · simpa using euclideanPackingDimension_le_ambient 0 E
  · exact bot_le

/-- The packing dimension of the empty Euclidean set vanishes
in every ambient dimension. N. Lutz, Fractal Intersections and
Products, Theorem 2, empty-set boundary. -/
theorem euclideanPackingDimension_empty (n : ℕ) :
    metricPackingDimension
      (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [classicalPointToSet_upper (euclideanPresentation n)
    (∅ : Set (EuclideanSpace ℝ (Fin n)))]
  simp

/-- The Hausdorff dimensions of a Euclidean product and its
second factor, and the packing dimension of the first factor,
are all finite. N. Lutz, Fractal Intersections and Products,
Theorem 2, finite-dimensional interpretation. -/
theorem euclideanProduct_gain_dimensions_finite
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet n n E F) ≠ ⊤ ∧
      dimH F ≠ ⊤ ∧
      metricPackingDimension E ≠ ⊤ := by
  refine ⟨Real.dimH_ne_top _, Real.dimH_ne_top _, ?_⟩
  have h : metricPackingDimension E ≤ (n : ℝ≥0∞) :=
    euclideanPackingDimension_le_ambient n E
  exact (lt_of_le_of_lt h (by simp)).ne

/-- If the first factor is nonempty, the Hausdorff dimension of
the second factor does not exceed that of the product. The empty
second factor and zero-dimensional ambient space are included.
N. Lutz, Fractal Intersections and Products, Theorem 2,
using Theorem 9(7). -/
theorem euclideanProduct_dimH_second_le_of_nonempty
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) :
    dimH F ≤ dimH (euclideanProductSet n n E F) := by
  by_cases hn : n = 0
  · subst n
    simp [euclideanZero_dimH]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hF : F.Nonempty
    · calc
        dimH F ≤ dimH E + dimH F := le_add_self
        _ ≤ dimH (euclideanProductSet n n E F) :=
          euclideanProduct_dimension_lower n n hnpos hnpos E F hE hF
    · have hFempty : F = ∅ := by
        ext y
        constructor
        · intro hy
          exact (hF ⟨y, hy⟩).elim
        · intro hy
          exact (Set.notMem_empty y hy).elim
      subst F
      simp [euclideanProductSet_empty_right]

/-- For a nonempty first factor, truncating the nonnegative
Hausdorff dimension difference makes no change after conversion
to real dimensions. N. Lutz, Fractal Intersections and Products,
Theorem 2, nonempty-factor convention. -/
theorem euclideanProduct_gain_toReal_sub_of_nonempty
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) :
    (dimH (euclideanProductSet n n E F) - dimH F).toReal =
      (dimH (euclideanProductSet n n E F)).toReal -
        (dimH F).toReal := by
  exact ENNReal.toReal_sub_of_le
    (euclideanProduct_dimH_second_le_of_nonempty n E F hE)
    (Real.dimH_ne_top _)

/-- The real value of a truncated Hausdorff product gain is the
nonnegative part of the ordinary real difference. This identity
is valid for empty factors as well.
N. Lutz, Fractal Intersections and Products, Theorem 2,
signed and extended-nonnegative formulations. -/
theorem euclideanProduct_gain_toReal_eq_max
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    (dimH (euclideanProductSet n n E F) - dimH F).toReal =
      max (0 : ℝ)
        ((dimH (euclideanProductSet n n E F)).toReal -
          (dimH F).toReal) := by
  by_cases h : dimH F ≤ dimH (euclideanProductSet n n E F)
  · rw [ENNReal.toReal_sub_of_le h (Real.dimH_ne_top _)]
    have hr : (dimH F).toReal ≤
        (dimH (euclideanProductSet n n E F)).toReal :=
      ENNReal.toReal_mono (Real.dimH_ne_top _) h
    exact (max_eq_right (sub_nonneg.mpr hr)).symm
  · have hle : dimH (euclideanProductSet n n E F) ≤ dimH F :=
      le_of_not_ge h
    have hr : (dimH (euclideanProductSet n n E F)).toReal ≤
        (dimH F).toReal :=
      ENNReal.toReal_mono (Real.dimH_ne_top F) hle
    rw [tsub_eq_zero_iff_le.mpr hle, ENNReal.toReal_zero]
    exact (max_eq_left (sub_nonpos.mpr hr)).symm

/-- The zero-dimensional Hausdorff product gain vanishes in both
truncated nonnegative and signed real arithmetic, and the
packing dimension of the first factor is zero.
N. Lutz, Fractal Intersections and Products, Theorem 2. -/
theorem euclideanProduct_gain_zero_dimension
    (E F : Set (EuclideanSpace ℝ (Fin 0))) :
    dimH (euclideanProductSet 0 0 E F) - dimH F = 0 ∧
      (dimH (euclideanProductSet 0 0 E F)).toReal -
        (dimH F).toReal = 0 ∧
      metricPackingDimension E = 0 := by
  have hprod : dimH (euclideanProductSet 0 0 E F) = 0 :=
    euclideanZero_dimH _
  have hF : dimH F = 0 := euclideanZero_dimH F
  exact ⟨by simp [hprod, hF],
    by simp [hprod, hF], euclideanPackingDimension_zero E⟩

/-- An empty first factor gives zero truncated gain but signed
real gain equal to the negative of the second factor's Hausdorff
dimension. N. Lutz, Fractal Intersections and Products,
Theorem 2, empty-set convention. -/
theorem euclideanProduct_gain_empty_first
    (n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet n n
      (∅ : Set (EuclideanSpace ℝ (Fin n))) F) - dimH F = 0 ∧
      (dimH (euclideanProductSet n n
        (∅ : Set (EuclideanSpace ℝ (Fin n))) F)).toReal -
        (dimH F).toReal = -(dimH F).toReal := by
  constructor
  · simp [euclideanProductSet_empty_left]
  · simp [euclideanProductSet_empty_left]

/-- The Hausdorff product gain never exceeds the packing
dimension of its first factor, for any ambient dimension and
arbitrary factors. N. Lutz, Fractal Intersections and Products,
Theorem 2, upper bound in extended nonnegative arithmetic. -/
theorem euclideanProduct_gain_upper
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet n n E F) - dimH F ≤
      metricPackingDimension E := by
  by_cases hn : n = 0
  · subst n
    have hprod : dimH (euclideanProductSet 0 0 E F) = 0 :=
      euclideanZero_dimH _
    have hF : dimH F = 0 := euclideanZero_dimH F
    simp [hprod, hF]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    apply (tsub_le_iff_right).mpr
    exact euclideanProduct_dimH_le_packing_add_dimH
      n n hnpos hnpos E F

/-- The same product-gain upper bound uses ordinary real
subtraction, as in the literal packing-dimension identity
of N. Lutz, Fractal Intersections and Products, Theorem 2.
It includes empty sets and zero-dimensional factors. -/
theorem euclideanProduct_gain_upper_real
    (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    (dimH (euclideanProductSet n n E F)).toReal -
      (dimH F).toReal ≤ (metricPackingDimension E).toReal := by
  have hfinite :
      metricPackingDimension E ≠ ⊤ :=
    (euclideanProduct_gain_dimensions_finite n E F).2.2
  have hupper :
      (dimH (euclideanProductSet n n E F) - dimH F).toReal ≤
        (metricPackingDimension E).toReal :=
    ENNReal.toReal_mono hfinite
      (euclideanProduct_gain_upper n E F)
  have hmax := euclideanProduct_gain_toReal_eq_max n E F
  calc
    (dimH (euclideanProductSet n n E F)).toReal -
        (dimH F).toReal ≤
      max (0 : ℝ)
        ((dimH (euclideanProductSet n n E F)).toReal -
          (dimH F).toReal) :=
      le_max_right _ _
    _ = (dimH (euclideanProductSet n n E F) - dimH F).toReal :=
      hmax.symm
    _ ≤ (metricPackingDimension E).toReal := hupper

end Kolmogorov.PointToSet
