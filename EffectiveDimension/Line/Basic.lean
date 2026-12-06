/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.PointChainRule
import Mathlib.Analysis.InnerProductSpace.PiL2


/-!
# Points on a line: coordinates and conditional dimension

Coordinates for Lutz–Stull (2020): the line parameters `(a, b)` (slope, intercept) as a plane
point, the point `(x, a x + b)` on the line, the triple `(x, a, b)`, the oracle `A` joined with
the point oracle of `(a, b)`, and the lower conditional dimension `dim^A(x | a, b)` as the
liminf of the diagonal conditional precision complexity over `n + 1`.

Reference: N. Lutz and D. M. Stull, Bounding the dimension of points on a line, Inform. and
Comput. 275 (2020) 104601, Section 2.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- A real coordinate regarded as a one-dimensional Euclidean point.
See Lutz–Stull (2020), Section 2, coordinate conventions. -/
abbrev RealPoint := EuclideanSpace ℝ (Fin 1)

/-- A pair of real coordinates regarded as a planar Euclidean point.
See Lutz–Stull (2020), Section 2, coordinate conventions. -/
abbrev PlanePoint := EuclideanSpace ℝ (Fin 2)

/-- The line parameters in slope/intercept order (a,b).
See Lutz–Stull (2020), Section 2. -/
noncomputable def lineParameters (a b : ℝ) : PlanePoint :=
  euclideanAppend (euclideanOne a) (euclideanOne b)

/-- The point with abscissa x and ordinate a*x+b on the line
of slope a and intercept b. See Lutz–Stull (2020), Section 2. -/
noncomputable def linePoint (a b x : ℝ) : PlanePoint :=
  kakeyaPlanePoint x (a * x + b)

/-- The line incidence triple in the order (x,a,b).
See Lutz–Stull (2020), Section 3, point-chain coordinates. -/
noncomputable def lineTriplePoint (a b x : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  euclideanAppend (euclideanOne x) (lineParameters a b)

/-- The oracle-relative conditional point dimension of x given
the line-parameter point (a,b), using matching positive dyadic
precisions. See Lutz–Stull (2020), Section 3. -/
noncomputable def conditionalPointDimension
    (A : Set ℕ) (x : RealPoint) (p : PlanePoint) : ℝ≥0∞ :=
  Filter.liminf
    (fun n : ℕ =>
      ((conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) A x p (n + 1) (n + 1) : ℕ) : ℝ≥0∞) /
        (n + 1 : ℝ≥0∞))
    Filter.atTop

/-- The first coordinate of the line-parameter point is its slope.
See Lutz–Stull (2020), Section 2. -/
@[simp] theorem lineParameters_zero (a b : ℝ) :
    lineParameters a b (0 : Fin 2) = a := by
  simp [lineParameters, euclideanAppend, euclideanOne]; rfl

/-- The second coordinate of the line-parameter point is its intercept.
See Lutz–Stull (2020), Section 2. -/
@[simp] theorem lineParameters_one (a b : ℝ) :
    lineParameters a b (1 : Fin 2) = b := by
  simp [lineParameters, euclideanAppend, euclideanOne]; rfl

/-- The first coordinate of a line point is its abscissa.
See Lutz–Stull (2020), Section 2. -/
@[simp] theorem linePoint_zero (a b x : ℝ) :
    linePoint a b x (0 : Fin 2) = x := by
  simp [linePoint, kakeyaPlanePoint, euclideanAppend, euclideanOne]; rfl

/-- The second coordinate of a line point is its ordinate.
See Lutz–Stull (2020), Section 2. -/
@[simp] theorem linePoint_one (a b x : ℝ) :
    linePoint a b x (1 : Fin 2) = a * x + b := by
  simp [linePoint, kakeyaPlanePoint, euclideanAppend, euclideanOne]; rfl

/-- The first coordinate of the incidence triple is the abscissa.
See Lutz–Stull (2020), Section 3. -/
@[simp] theorem lineTriplePoint_zero (a b x : ℝ) :
    lineTriplePoint a b x (0 : Fin 3) = x := by
  simp [lineTriplePoint, euclideanAppend, euclideanOne, lineParameters]; rfl

/-- The second coordinate of the incidence triple is the slope.
See Lutz–Stull (2020), Section 3. -/
@[simp] theorem lineTriplePoint_one (a b x : ℝ) :
    lineTriplePoint a b x (1 : Fin 3) = a := by
  simp [lineTriplePoint, euclideanAppend, euclideanOne, lineParameters]; rfl

/-- The third coordinate of the incidence triple is the intercept.
See Lutz–Stull (2020), Section 3. -/
@[simp] theorem lineTriplePoint_two (a b x : ℝ) :
    lineTriplePoint a b x (2 : Fin 3) = b := by
  simp [lineTriplePoint, euclideanAppend, euclideanOne, lineParameters]; rfl

/-- The parameter oracle joins the ambient oracle with the point
oracle for the slope/intercept vector. See Lutz–Stull (2020), Section 3. -/
noncomputable def lineParameterOracle (A : Set ℕ) (a b : ℝ) : Set ℕ :=
  oracleJoin A (pointOracle (lineParameters a b))

end Kolmogorov.PointToSet
