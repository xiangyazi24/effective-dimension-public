/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Intersections.Translation
import EffectiveDimension.Intersections.MixedChain
import EffectiveDimension.Products.ShearDimension
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Basic.ENNReal.Operations

/-!
# Dimensions of translated intersections

For arbitrary Euclidean sets, the Hausdorff and packing dimensions
of almost every translated intersection are bounded by the respective
dimensions of the Euclidean product minus the ambient dimension.

The pointwise argument uses an oracle attaining both product
dimensions, invariance under an involutive rational shear, and the
lower-condition/upper-output chain inequality for packing dimension.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, MFCS 2017, Theorem 1 and Theorem 8.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped Topology ENNReal

/-- The real value of a truncated nonnegative dimension difference
is the maximum of zero and the ordinary real difference, provided
the minuend is finite.
Lutz (2017), Theorems 1 and 8, dimension subtraction. -/
theorem euclideanIntersection_toReal_sub_nat
    (n : ℕ) (D : ℝ≥0∞) (hD : D ≠ ⊤) :
    (D - (n : ℝ≥0∞)).toReal =
      max (0 : ℝ) (D.toReal - (n : ℝ)) := by
  by_cases hnD : (n : ℝ≥0∞) ≤ D
  · have hnDreal : (n : ℝ) ≤ D.toReal := by
      simpa using (ENNReal.toReal_mono hD hnD)
    rw [ENNReal.toReal_sub_of_le hnD hD]
    simp only [ENNReal.toReal_natCast]
    exact (max_eq_right (sub_nonneg.mpr hnDreal)).symm
  · have hDn : D ≤ (n : ℝ≥0∞) := le_of_not_ge hnD
    have hDnreal : D.toReal ≤ (n : ℝ) := by
      simpa using
        (ENNReal.toReal_mono
          (by simp : (n : ℝ≥0∞) ≠ ⊤) hDn)
    rw [tsub_eq_zero_iff_le.mpr hDn]
    simp only [ENNReal.toReal_zero]
    exact (max_eq_left (sub_nonpos.mpr hDnreal)).symm

/-- The packing dimension of a subset of a Euclidean coordinate
space does not exceed its number of coordinates.
This is the ambient bound used in Lutz (2017), Theorem 8,
via the upper point-to-set principle. -/
theorem euclideanPackingDimension_le_ambient
    (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    metricPackingDimension S ≤ (n : ℝ≥0∞) := by
  calc
    metricPackingDimension S ≤
        ⨆ z ∈ S,
          (staticPointDimensions (euclideanPresentation n)
            (∅ : Set ℕ) z).2 :=
      packingLeSupPointDimension
        (euclideanPresentation n) S (∅ : Set ℕ)
    _ ≤ (n : ℝ≥0∞) := by
      apply iSup_le
      intro z
      apply iSup_le
      intro hz
      exact euclidean_upper_relative_dimension_le_ambient
        n (∅ : Set ℕ) z

/-- For a point of a translated intersection, the lower dimension
of the translation plus the lower dimension of the intersection
point relative to its point oracle does not exceed the supremum
of the product's lower point dimensions.
Lutz (2017), Theorem 1; Theorem 4, lower chain inequality. -/
theorem euclideanIntersection_pointwise_dimH_le_productSup
    (n : ℕ) (hn : 0 < n)
    (A : Set ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (x z : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ E ∩ euclideanTranslatedSet n F z) :
    (staticPointDimensions (euclideanPresentation n) A z).1 +
      (staticPointDimensions (euclideanPresentation n)
        (oracleJoin A (euclideanPointOracle n z)) x).1 ≤
    ⨆ w ∈ euclideanProductSet n n E F,
      (staticPointDimensions (euclideanPresentation (n + n))
        A w).1 := by
  have hmem :
      euclideanAppend x (x - z) ∈
        euclideanProductSet n n E F :=
    euclidean_intersection_mem_product n E F x z hx
  calc
    (staticPointDimensions (euclideanPresentation n) A z).1 +
        (staticPointDimensions (euclideanPresentation n)
          (oracleJoin A (euclideanPointOracle n z)) x).1 ≤
      (staticPointDimensions (euclideanPresentation (n + n))
        A (euclideanAppend x z)).1 :=
      euclideanProduct_pointwise_oracle_chain_right
        n n hn hn A x z
    _ =
      (staticPointDimensions (euclideanPresentation (n + n))
        A (euclideanAppend x (x - z))).1 :=
      congrArg Prod.fst
        (euclideanAppend_dimensions_shear n hn A x z)
    _ ≤ ⨆ w ∈ euclideanProductSet n n E F,
        (staticPointDimensions (euclideanPresentation (n + n))
          A w).1 :=
      le_iSup_of_le (euclideanAppend x (x - z))
        (le_iSup_of_le hmem le_rfl)

/-- For a point of a translated intersection, the lower dimension
of the translation plus the upper dimension of the intersection
point relative to its point oracle does not exceed the supremum
of the product's upper point dimensions.
Lutz (2017), Theorem 8; Theorem 4, mixed chain inequality. -/
theorem euclideanIntersection_pointwise_packing_le_productSup
    (n : ℕ) (hn : 0 < n)
    (A : Set ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n)))
    (x z : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ E ∩ euclideanTranslatedSet n F z) :
    (staticPointDimensions (euclideanPresentation n) A z).1 +
      (staticPointDimensions (euclideanPresentation n)
        (oracleJoin A (euclideanPointOracle n z)) x).2 ≤
    ⨆ w ∈ euclideanProductSet n n E F,
      (staticPointDimensions (euclideanPresentation (n + n))
        A w).2 := by
  have hmem :
      euclideanAppend x (x - z) ∈
        euclideanProductSet n n E F :=
    euclidean_intersection_mem_product n E F x z hx
  calc
    (staticPointDimensions (euclideanPresentation n) A z).1 +
        (staticPointDimensions (euclideanPresentation n)
          (oracleJoin A (euclideanPointOracle n z)) x).2 ≤
      (staticPointDimensions (euclideanPresentation (n + n))
        A (euclideanAppend x z)).2 :=
      euclideanProduct_pointwise_oracle_chain_mixed_right
        n n hn hn A x z
    _ =
      (staticPointDimensions (euclideanPresentation (n + n))
        A (euclideanAppend x (x - z))).2 :=
      congrArg Prod.snd
        (euclideanAppend_dimensions_shear n hn A x z)
    _ ≤ ⨆ w ∈ euclideanProductSet n n E F,
        (staticPointDimensions (euclideanPresentation (n + n))
          A w).2 :=
      le_iSup_of_le (euclideanAppend x (x - z))
        (le_iSup_of_le hmem le_rfl)

/-- One product-attaining oracle yields both translated intersection
bounds on the same almost-everywhere set of translations. The
Hausdorff factor uses lower point dimensions; the packing factor
uses upper point dimensions with a lower-dimensional condition.
Lutz (2017), Theorems 1 and 8. -/
theorem euclideanIntersection_dimensions_ae
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      dimH (E ∩ euclideanTranslatedSet n F z) ≤
        dimH (euclideanProductSet n n E F) -
          (n : ℝ≥0∞) ∧
      metricPackingDimension (E ∩ euclideanTranslatedSet n F z) ≤
        metricPackingDimension (euclideanProductSet n n E F) -
          (n : ℝ≥0∞) := by
  obtain ⟨A, _, hA⟩ :=
    classicalPointToSet_attained
      (euclideanPresentation (n + n))
      (euclideanProductSet n n E F) (∅ : Set ℕ)
  have hHausdorff :
      dimH (euclideanProductSet n n E F) =
        ⨆ w ∈ euclideanProductSet n n E F,
          (staticPointDimensions (euclideanPresentation (n + n))
            A w).1 :=
    (hA A (le_refl (charOracle A))).1
  have hPacking :
      metricPackingDimension (euclideanProductSet n n E F) =
        ⨆ w ∈ euclideanProductSet n n E F,
          (staticPointDimensions (euclideanPresentation (n + n))
            A w).2 :=
    (hA A (le_refl (charOracle A))).2
  filter_upwards [euclidean_ae_full_relative_dimension n A] with z hz
  constructor
  · have hSup :
        (⨆ x ∈ E ∩ euclideanTranslatedSet n F z,
          (staticPointDimensions (euclideanPresentation n)
            (oracleJoin A (euclideanPointOracle n z)) x).1) ≤
          dimH (euclideanProductSet n n E F) -
            (n : ℝ≥0∞) := by
      apply iSup_le
      intro x
      apply iSup_le
      intro hx
      have hPoint :=
        euclideanIntersection_pointwise_dimH_le_productSup
          n hn A E F x z hx
      rw [← hHausdorff, hz] at hPoint
      exact euclideanIntersection_sub_of_add_le n _ _ hPoint
    exact
      (hausdorffLeSupPointDimension
        (euclideanPresentation n)
        (E ∩ euclideanTranslatedSet n F z)
        (oracleJoin A (euclideanPointOracle n z))).trans hSup
  · have hSup :
        (⨆ x ∈ E ∩ euclideanTranslatedSet n F z,
          (staticPointDimensions (euclideanPresentation n)
            (oracleJoin A (euclideanPointOracle n z)) x).2) ≤
          metricPackingDimension (euclideanProductSet n n E F) -
            (n : ℝ≥0∞) := by
      apply iSup_le
      intro x
      apply iSup_le
      intro hx
      have hPoint :=
        euclideanIntersection_pointwise_packing_le_productSup
          n hn A E F x z hx
      rw [← hPacking, hz] at hPoint
      exact euclideanIntersection_sub_of_add_le n _ _ hPoint
    exact
      (packingLeSupPointDimension
        (euclideanPresentation n)
        (E ∩ euclideanTranslatedSet n F z)
        (oracleJoin A (euclideanPointOracle n z))).trans hSup

/-- For arbitrary Euclidean sets, almost every translated
intersection has Hausdorff dimension at most the product
Hausdorff dimension minus the ambient dimension, with
truncated subtraction.
Lutz (2017), Theorem 1. -/
theorem euclideanIntersection_dimH_ae
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      dimH (E ∩ euclideanTranslatedSet n F z) ≤
        dimH (euclideanProductSet n n E F) -
          (n : ℝ≥0∞) := by
  filter_upwards [euclideanIntersection_dimensions_ae n hn E F]
    with z hz
  exact hz.1

/-- For arbitrary Euclidean sets, almost every translated
intersection has packing dimension at most the product
packing dimension minus the ambient dimension, with
truncated subtraction.
Lutz (2017), Theorem 8. -/
theorem euclideanIntersection_metricPacking_ae
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      metricPackingDimension (E ∩ euclideanTranslatedSet n F z) ≤
        metricPackingDimension (euclideanProductSet n n E F) -
          (n : ℝ≥0∞) := by
  filter_upwards [euclideanIntersection_dimensions_ae n hn E F]
    with z hz
  exact hz.2

/-- The Hausdorff bound for translated intersections in the
real-valued form with the maximum of zero and the product
dimension minus the ambient dimension.
Lutz (2017), Theorem 1, equation (1). -/
theorem euclideanIntersection_dimH_ae_real
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (dimH (E ∩ euclideanTranslatedSet n F z)).toReal ≤
        max (0 : ℝ)
          ((dimH (euclideanProductSet n n E F)).toReal -
            (n : ℝ)) := by
  have hFinite :
      dimH (euclideanProductSet n n E F) ≠ ⊤ :=
    Real.dimH_ne_top (euclideanProductSet n n E F)
  have hDifference :
      dimH (euclideanProductSet n n E F) -
          (n : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite tsub_le_self
  filter_upwards [euclideanIntersection_dimH_ae n hn E F]
    with z hz
  calc
    (dimH (E ∩ euclideanTranslatedSet n F z)).toReal ≤
        (dimH (euclideanProductSet n n E F) -
          (n : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono hDifference hz
    _ = max (0 : ℝ)
          ((dimH (euclideanProductSet n n E F)).toReal -
            (n : ℝ)) :=
      euclideanIntersection_toReal_sub_nat n
        (dimH (euclideanProductSet n n E F)) hFinite

/-- The packing bound for translated intersections in the
real-valued form with the maximum of zero and the product
packing dimension minus the ambient dimension.
Lutz (2017), Theorem 8. -/
theorem euclideanIntersection_metricPacking_ae_real
    (n : ℕ) (hn : 0 < n)
    (E F : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (metricPackingDimension
        (E ∩ euclideanTranslatedSet n F z)).toReal ≤
        max (0 : ℝ)
          ((metricPackingDimension
            (euclideanProductSet n n E F)).toReal -
            (n : ℝ)) := by
  have hFinite :
      metricPackingDimension (euclideanProductSet n n E F) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (by simp : ((n + n : ℕ) : ℝ≥0∞) ≠ ⊤)
      (euclideanPackingDimension_le_ambient
        (n + n) (euclideanProductSet n n E F))
  have hDifference :
      metricPackingDimension (euclideanProductSet n n E F) -
          (n : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite tsub_le_self
  filter_upwards [euclideanIntersection_metricPacking_ae n hn E F]
    with z hz
  calc
    (metricPackingDimension
      (E ∩ euclideanTranslatedSet n F z)).toReal ≤
        (metricPackingDimension (euclideanProductSet n n E F) -
          (n : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono hDifference hz
    _ = max (0 : ℝ)
          ((metricPackingDimension
            (euclideanProductSet n n E F)).toReal -
            (n : ℝ)) :=
      euclideanIntersection_toReal_sub_nat n
        (metricPackingDimension (euclideanProductSet n n E F))
        hFinite

end Kolmogorov.PointToSet
