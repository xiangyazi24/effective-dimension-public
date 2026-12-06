/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.FurstenbergSets
import EffectiveDimension.Line.PointsOnLines
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Point-to-set witnesses and the spectrum of points on a line

For a fixed oracle, a set with positive Hausdorff dimension
contains a point whose lower oracle dimension exceeds any
strictly smaller positive bound. The fixed-line spectrum
inequality follows from the lower point-dimension theorem
and a supremum identity in the extended nonnegative reals.

Reference: N. Lutz and D. M. Stull, *Bounding the dimension
of points on a line*, Information and Computation 275 (2020),
Section 4, Theorem 4.3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- A set of directions of Hausdorff dimension at least β has,
relative to any fixed oracle, a direction of lower effective
dimension greater than β-ε for every 0<ε<β.
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
theorem exists_direction_of_dimH
    (A : Set ℕ) (J : Set PlanePoint) (β ε : ℝ)
    (hJ : ENNReal.ofReal β ≤ dimH J)
    (hε : 0 < ε ∧ ε < β) :
    ∃ e ∈ J,
      ENNReal.ofReal (β - ε) <
        (staticPointDimensions (euclideanPresentation 2) A e).1 := by
  have hnonneg : 0 ≤ β - ε := by
    linarith only [hε.2]
  have hstrict :
      ENNReal.ofReal (β - ε) < ENNReal.ofReal β :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).2
      (by linarith only [hε.1])
  have hbound :=
    hausdorffLeSupPointDimension
      (euclideanPresentation 2) J A
  have hsup :
      ENNReal.ofReal (β - ε) <
        ⨆ e ∈ J,
          (staticPointDimensions (euclideanPresentation 2) A e).1 :=
    hstrict.trans_le (hJ.trans hbound)
  exact lt_biSup_iff.mp hsup

/-- A set of abscissas of Hausdorff dimension at least α
contains an abscissa of lower effective dimension greater
than α-ε relative to any fixed oracle, whenever 0<ε<α.
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
theorem exists_abscissa_of_dimH
    (B : Set ℕ) (S : Set RealPoint) (α ε : ℝ)
    (hS : ENNReal.ofReal α ≤ dimH S)
    (hε : 0 < ε ∧ ε < α) :
    ∃ x ∈ S,
      ENNReal.ofReal (α - ε) <
        (staticPointDimensions (euclideanPresentation 1) B x).1 := by
  have hnonneg : 0 ≤ α - ε := by
    linarith only [hε.2]
  have hstrict :
      ENNReal.ofReal (α - ε) < ENNReal.ofReal α :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).2
      (by linarith only [hε.1])
  have hbound :=
    hausdorffLeSupPointDimension
      (euclideanPresentation 1) S B
  have hsup :
      ENNReal.ofReal (α - ε) <
        ⨆ x ∈ S,
          (staticPointDimensions (euclideanPresentation 1) B x).1 :=
    hstrict.trans_le (hS.trans hbound)
  exact lt_biSup_iff.mp hsup

private theorem euclideanOne_single_coordinate
    (x : RealPoint) : euclideanOne (x 0) = x := by
  apply PiLp.ext
  intro j
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  rfl

/-- The map sending a dimension t to t+min(d,t) preserves
arbitrary indexed suprema of extended nonnegative reals,
including the supremum over an empty index type.
Lutz–Stull (2020), Theorem 1.1, and Section 4. -/
private theorem pointSpectrum_sup_add_min
    (d : ℝ≥0∞) {ι : Type*} (f : ι → ℝ≥0∞) :
    (⨆ i, f i) + min d (⨆ i, f i) =
      ⨆ i, f i + min d (f i) := by
  have hmin :
      min d (⨆ i, f i) = ⨆ i, min d (f i) := by
    exact inf_iSup_eq d f
  rw [hmin]
  apply ENNReal.iSup_add_iSup
  intro i j
  rcases le_total (f i) (f j) with hij | hji
  · exact ⟨j, add_le_add hij le_rfl⟩
  · exact ⟨i, add_le_add le_rfl
      (min_le_min_left d hji)⟩

/-- On one fixed line, the supremum of lower effective
dimensions of points above a set of abscissas is at least
the Hausdorff dimension of that set plus the minimum of
the parameter-point dimension and that Hausdorff dimension.
The oracle is fixed throughout the line.
Lutz–Stull (2020), Theorem 1.1 and Section 4, Theorem 4.3. -/
theorem lineSection_pointSpectrum_lower
    (A : Set ℕ) (a b : ℝ) (S : Set RealPoint) :
    dimH S +
        min (staticPointDimensions
          (euclideanPresentation 2) A
          (lineParameters a b)).1 (dimH S) ≤
      ⨆ x ∈ S,
        (staticPointDimensions
          (euclideanPresentation 2) A
          (linePoint a b (x 0))).1 := by
  let B : Set ℕ := lineParameterOracle A a b
  let d : ℝ≥0∞ :=
    (staticPointDimensions (euclideanPresentation 2)
      A (lineParameters a b)).1
  let g : RealPoint → ℝ≥0∞ := fun x =>
    (staticPointDimensions (euclideanPresentation 1) B x).1
  have hS :
      dimH S ≤ ⨆ x ∈ S, g x := by
    simpa only [g] using
      (hausdorffLeSupPointDimension
        (euclideanPresentation 1) S B)
  have hPoint (x : RealPoint) (_hx : x ∈ S) :
      g x + min d (g x) ≤
        (staticPointDimensions (euclideanPresentation 2)
          A (linePoint a b (x 0))).1 := by
    have h := linePoint_dimension_lower A a b (x 0)
    rw [euclideanOne_single_coordinate x] at h
    simpa only [g, d, B] using h
  have hSup :
      (⨆ x ∈ S, g x) + min d (⨆ x ∈ S, g x) =
        ⨆ x ∈ S, g x + min d (g x) := by
    simpa only [iSup_subtype] using
      (pointSpectrum_sup_add_min
        d (fun x : S => g x.1))
  calc
    dimH S + min d (dimH S) ≤
        (⨆ x ∈ S, g x) + min d (⨆ x ∈ S, g x) :=
      add_le_add hS (min_le_min_left d hS)
    _ = ⨆ x ∈ S, g x + min d (g x) := hSup
    _ ≤ ⨆ x ∈ S,
          (staticPointDimensions (euclideanPresentation 2)
            A (linePoint a b (x 0))).1 :=
      iSup₂_mono (fun x hx => hPoint x hx)

end Kolmogorov.PointToSet
