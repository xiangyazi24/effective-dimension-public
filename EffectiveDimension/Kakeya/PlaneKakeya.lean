/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of plane Kakeya sets

A plane Kakeya set contains a unit line segment in every unit
direction.  Its Hausdorff dimension is at most two because it
lies in the Euclidean plane.

The point-to-set principle gives the opposite inequality from
the hypothesis that each oracle admits a point of the set with
relative lower point dimension at least two.  The construction
of such points from the Kakeya segment condition is kept as
a separate hypothesis.

Reference: J. H. Lutz and N. Lutz (2018), Section 5, Theorem 5.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- A plane Kakeya set contains a unit-length line segment in
every unit direction.  See Lutz–Lutz (2018), Section 5
(Besicovitch and Kakeya sets). -/
def IsPlaneKakeya
    (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
    ∃ p : EuclideanSpace ℝ (Fin 2),
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        p + t • e ∈ E

/-- Every subset of the Euclidean plane has Hausdorff
dimension at most two.  See Lutz–Lutz (2018), Theorem 5,
and the ambient-dimension bound for Hausdorff dimension. -/
theorem dimH_le_two
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH E ≤ (2 : ℝ≥0∞) := by
  calc
    dimH E ≤ dimH (Set.univ :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      dimH_mono (Set.subset_univ E)
    _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞) :=
      Real.dimH_univ_eq_finrank _
    _ = (2 : ℝ≥0∞) := by
      rw [finrank_euclideanSpace_fin]
      norm_num

/-- If every oracle has a point of a plane set with relative
lower point dimension at least two, the set has Hausdorff
dimension exactly two.  This is the point-to-set step in
Lutz–Lutz (2018), Theorem 5. -/
theorem dimH_eq_two_of_highPoints
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (h : ∀ A : Set ℕ,
      ∃ z ∈ E,
        (2 : ℝ≥0∞) ≤
          (staticPointDimensions (euclideanPresentation 2) A z).1) :
    dimH E = (2 : ℝ≥0∞) := by
  apply le_antisymm (dimH_le_two E)
  rw [classicalPointToSet (euclideanPresentation 2) E]
  refine le_iInf fun A => ?_
  obtain ⟨z, hzE, hzdim⟩ := h A
  exact le_iSup_of_le z (le_iSup_of_le hzE hzdim)

/-- The plane Kakeya dimension conclusion follows from
the oracle-wise high-point assertion.  The implication
from the Kakeya segment condition to those high points
remains an explicit hypothesis, as in the last step of
Lutz–Lutz (2018), Theorem 5. -/
theorem dimH_eq_two_of_isPlaneKakeya_of_highPoints
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hE : IsPlaneKakeya E)
    (hHigh : IsPlaneKakeya E →
      ∀ A : Set ℕ,
        ∃ z ∈ E,
          (2 : ℝ≥0∞) ≤
            (staticPointDimensions (euclideanPresentation 2) A z).1) :
    dimH E = (2 : ℝ≥0∞) :=
  dimH_eq_two_of_highPoints E (hHigh hE)

end Kolmogorov.PointToSet
