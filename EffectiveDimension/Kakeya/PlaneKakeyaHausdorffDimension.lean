/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Kakeya.IncidenceDimension
import EffectiveDimension.Kakeya.SegmentGeometry
import EffectiveDimension.Euclidean.RationalTranslation
import EffectiveDimension.Kakeya.PlaneKakeya
import EffectiveDimension.Euclidean.AlmostEveryRealFullDimension
import EffectiveDimension.Euclidean.OneDimensionalPresentation

/-!
# Plane Kakeya sets have Hausdorff dimension two

Lutz–Lutz (2018), Theorem 5: every set in the Euclidean plane that contains a unit line segment
in every direction has Hausdorff dimension two. For every oracle `A` we choose a slope `m ∈ [0,1]`
of full dimension relative to `A`, normalize the Kakeya segment of slope `m` by a rational
translation, find on the normalized line a point of lower dimension at least two (the incidence
argument), and translate it back; the point-to-set principle then gives the lower bound, and the
ambient bound gives the upper bound.

Reference: J. H. Lutz and N. Lutz, *Algorithmic information, plane Kakeya sets, and conditional
dimension*, ACM Transactions on Computation Theory 10(2), 2018, Theorem 5.
-/


namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Every plane Kakeya set contains, for each oracle, a point whose lower
static dimension is at least two. This is the point-selection assertion in
Lutz–Lutz 2018, Theorem 5. -/
theorem exists_highPoint_of_isPlaneKakeya
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hE : IsPlaneKakeya E)
    (A : Set ℕ) :
    ∃ z ∈ E,
      (2 : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) A z).1 := by
  have hunitPositive :
      (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_Icc]
    norm_num
  obtain ⟨m, hm, hmRealDim⟩ :=
    exists_real_full_dimension_of_positive_volume A
      (Set.Icc (0 : ℝ) 1) (by
        intro x hx
        exact hx) hunitPositive
  have hmDim :
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne m)).1 = (1 : ℝ≥0∞) := by
    calc
      (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne m)).1 =
          (staticPointDimensions realPresentation A m).1 :=
        congrArg Prod.fst (staticPointDimensions_real_euclideanOne A m)
      _ = (1 : ℝ≥0∞) := hmRealDim
  obtain ⟨q, k, b, hb, hsegment⟩ :=
    exists_normalized_kakeya_segment E hE m hm
  obtain ⟨x, hx, hxhigh⟩ :=
    exists_highPoint_on_normalized_line A m b hm hb hmDim
  refine ⟨kakeyaPlanePoint x (m * x + b) +
    rationalTranslationVector (planeRationalShift q k), ?_, ?_⟩
  · exact hsegment x hx
  · rw [staticPointDimensions_rationalTranslation 2 A (planeRationalShift q k)]
    exact hxhigh

/-- Every oracle admits a point of lower static dimension at least two in
every plane Kakeya set. This is the high-point conclusion of
Lutz–Lutz 2018, Theorem 5. -/
theorem planeKakeya_highPoints
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hE : IsPlaneKakeya E) :
    ∀ A : Set ℕ,
      ∃ z ∈ E,
        (2 : ℝ≥0∞) ≤
          (staticPointDimensions (euclideanPresentation 2) A z).1 := by
  intro A
  exact exists_highPoint_of_isPlaneKakeya E hE A

/-- Every plane Kakeya set in the Euclidean plane has Hausdorff dimension
two, as asserted by Lutz–Lutz 2018, Theorem 5. -/
theorem planeKakeya_dimH_eq_two
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hE : IsPlaneKakeya E) :
    dimH E = (2 : ℝ≥0∞) := by
  exact dimH_eq_two_of_highPoints E (planeKakeya_highPoints E hE)

end Kolmogorov.PointToSet
