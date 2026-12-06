/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullPinStrata
import EffectiveDimension.Distance.FiedlerStullTheorem7

/-!
# Fiedler–Stull, arXiv:2408.00889, Theorem 40: the cases with one universal pin

Theorem 40 is printed with the word "universal", which by the paper's
display (4) asks for one pin `x ∈ X` with `dim_H Δ_x Y = min(dim_H Y, 1)`.
The printed proof ends at the supremum over pins. This file records the
ranges in which one pin is obtained and the exact shape of the remaining
case:

* `dim_H Y = 0`: every pin attains the value;
* `dim_H Y > 1`: a pin exists by Fiedler–Stull, arXiv:2309.11701, Theorem 7;
* the pin set contains a weakly regular Borel piece of positive Hausdorff
  measure in its own dimension, at least `min(dim_H Y, 1)`;
* otherwise `0 < dim_H Y ≤ 1` and either a pin exists or the pin set is a
  countable union of Borel subsets of strictly smaller dimension.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

/-- **Theorem 40, targets of dimension zero.** Every pin attains
`min(dim_H Y, 1)` when `dim_H Y = 0`. -/
theorem dimH_pinnedDistanceSet_eq_of_dimH_eq_zero (x : PlanePoint) {Y : Set PlanePoint}
    (hY : dimH Y = 0) : dimH (pinnedDistanceSet x Y) = min (dimH Y) 1 :=
  le_antisymm (dimH_pinnedDistanceSet_le x Y) ((min_le_left _ _).trans (hY.le.trans zero_le))

/-- **Theorem 40 with one pin, targets of dimension above one.** For an
analytic target with `dim_H Y > 1` and a pin set with
`dim_P X = dim_H X > 1`, some pin has a pinned distance set of dimension
`min(dim_H Y, 1) = 1`. No comparison of `dim_H Y` with `dim_H X` and no
measurability of `X` is used. -/
theorem fiedlerStull2408_commonPin_of_one_lt {X Y : Set PlanePoint} (hY : AnalyticSet Y)
    (hY1 : 1 < dimH Y) (hreg : metricPackingDimension X = dimH X) (hX1 : 1 < dimH X) :
    ∃ x ∈ X, dimH (pinnedDistanceSet x Y) = min (dimH Y) 1 := by
  obtain ⟨F, hFX, hF, hdrop⟩ := fiedlerStullTheorem7 X Y hY hY1 hreg hX1
  have hne : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sdiff_empty] at hdrop
    exact lt_irrefl _ hdrop
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hFX hx, by rw [hF x hx, min_eq_right hY1.le]⟩

/-- **Theorem 40 with one pin from a regular piece.** The pin set `X` is
arbitrary; it suffices that it contain a Borel set `Z` with
`dim_P Z ≤ dim_H Z = d`, `min(dim_H Y, 1) ≤ d` and `H^d(Z) > 0`. -/
theorem fiedlerStull2408_commonPin_of_subset_hausdorffPos {X Z Y : Set PlanePoint}
    (hZX : Z ⊆ X) (hZ : MeasurableSet Z) (hY : AnalyticSet Y)
    (hreg : metricPackingDimension Z ≤ dimH Z) {d : ℝ≥0} (hd : 0 < d)
    (hZd : dimH Z = (d : ℝ≥0∞)) (hYZ : min (dimH Y) 1 ≤ dimH Z)
    (hpos : 0 < Measure.hausdorffMeasure (d : ℝ) Z) :
    ∃ x ∈ X, dimH (pinnedDistanceSet x Y) = min (dimH Y) 1 := by
  obtain ⟨x, hx, h⟩ := fiedlerStull2408_commonPin_of_hausdorffPos hZ hY hreg hd hZd hYZ hpos
  exact ⟨x, hZX hx, h⟩

/-- **Theorem 40, one pin or a countable cover.** Let `X` be Borel with
`dim_P X = dim_H X` and `Y` analytic with `dim_H Y < dim_H X`. Either one
pin `x ∈ X` has `dim_H Δ_x Y = min(dim_H Y, 1)`, as printed, or
`0 < dim_H Y ≤ 1` and `X` is covered by countably many Borel subsets of
dimension strictly below `dim_H X`. -/
theorem fiedlerStull2408Theorem40_commonPin_or_cover {X Y : Set PlanePoint}
    (hX : MeasurableSet X) (hY : AnalyticSet Y) (hreg : metricPackingDimension X = dimH X)
    (hYX : dimH Y < dimH X) :
    (∃ x ∈ X, dimH (pinnedDistanceSet x Y) = min (dimH Y) 1) ∨
      (0 < dimH Y ∧ dimH Y ≤ 1 ∧ ∃ B : ℕ → Set PlanePoint,
        (∀ n, B n ⊆ X ∧ MeasurableSet (B n) ∧ dimH (B n) < dimH X) ∧ X ⊆ ⋃ n, B n) := by
  have hd : 0 < dimH X := (zero_le : (0 : ℝ≥0∞) ≤ dimH Y).trans_lt hYX
  have hne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, dimH_empty] at hd
    exact lt_irrefl _ hd
  by_cases h0 : dimH Y = 0
  · obtain ⟨x, hx⟩ := hne
    exact Or.inl ⟨x, hx, dimH_pinnedDistanceSet_eq_of_dimH_eq_zero x h0⟩
  by_cases h1 : 1 < dimH Y
  · exact Or.inl (fiedlerStull2408_commonPin_of_one_lt hY h1 hreg (h1.trans hYX))
  by_cases hcov : ∃ B : ℕ → Set PlanePoint,
      (∀ n, B n ⊆ X ∧ MeasurableSet (B n) ∧ dimH (B n) < dimH X) ∧ X ⊆ ⋃ n, B n
  · exact Or.inr ⟨pos_iff_ne_zero.mpr h0, not_lt.mp h1, hcov⟩
  · exact Or.inl (fiedlerStull2408_commonPin_of_noCover hX hY hreg.le hd
      ((min_le_left _ _).trans hYX.le) fun B hB hsub => hcov ⟨B, hB, hsub⟩)

end Kolmogorov.PointToSet
