/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.FurstenbergSets
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Geometry of nonvertical line sections

A nonvertical affine line is the graph of a function of its abscissa.
For a graph of slope \`a\`, the Euclidean distance between two points
is the distance between their abscissas multiplied by \`sqrt (1 + a^2)\`.
Consequently a line section and its abscissa set have the same
Hausdorff dimension.

Reference: N. Lutz and D. M. Stull, *Bounding the dimension of points
on a line*, Information and Computation 275 (2020), Section 4,
proof of Theorem 4.3.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal NNReal

/-- The first coordinate of a point on the line with slope \`a\`
and intercept \`b\` is its abscissa.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem linePoint_abscissa (a b x : ℝ) :
    linePoint a b x (0 : Fin 2) = x :=
  linePoint_zero a b x

/-- The second coordinate of a point on the line with slope \`a\`
and intercept \`b\` is \`a*x+b\`.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem linePoint_ordinate (a b x : ℝ) :
    linePoint a b x (1 : Fin 2) = a * x + b :=
  linePoint_one a b x

/-- A line with nonzero horizontal direction component is exactly
the graph with slope \`e 1 / e 0\` and intercept
\`p 1 - (e 1 / e 0) * p 0\`.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem lineCarrier_eq_graph_of_nonvertical (p e : PlanePoint) (he : e 0 ≠ 0) :
    lineCarrier p e =
      {z : PlanePoint | z 1 = (e 1 / e 0) * z 0 + (p 1 - (e 1 / e 0) * p 0)} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    change p 1 + t * e 1 =
      (e 1 / e 0) * (p 0 + t * e 0) +
        (p 1 - (e 1 / e 0) * p 0)
    field_simp [he]
    ring
  · intro hz
    change z 1 = (e 1 / e 0) * z 0 +
      (p 1 - (e 1 / e 0) * p 0) at hz
    refine ⟨(z 0 - p 0) / e 0, ?_⟩
    apply PiLp.ext
    intro j
    fin_cases j
    · change z 0 = p 0 + ((z 0 - p 0) / e 0) * e 0
      field_simp [he]
      ring
    · change z 1 = p 1 + ((z 0 - p 0) / e 0) * e 1
      calc
        z 1 = (e 1 / e 0) * z 0 +
          (p 1 - (e 1 / e 0) * p 0) := hz
        _ = p 1 + ((z 0 - p 0) / e 0) * e 1 := by
          field_simp [he]
          ring

/-- The Euclidean distance between one-coordinate real points is
the distance between their unique coordinates.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem realPoint_dist_coordinate (x y : RealPoint) :
    dist x y = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
  exact Real.sqrt_sq dist_nonneg

/-- The graph map \`x ↦ (x, a*x+b)\` multiplies Euclidean distances
by \`sqrt (1+a^2)\`; in particular, its scale is strictly positive.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem linePoint_graph_dist (a b : ℝ) (x y : RealPoint) :
    dist (linePoint a b (x 0)) (linePoint a b (y 0)) =
      Real.sqrt (1 + a ^ 2) * dist x y := by
  have hordinate :
      dist (a * x 0 + b) (a * y 0 + b) ^ 2 =
        a ^ 2 * dist (x 0) (y 0) ^ 2 := by
    simp only [Real.dist_eq]
    have hsub :
        a * x 0 + b - (a * y 0 + b) =
          a * (x 0 - y 0) := by
      ring
    rw [hsub, abs_mul, mul_pow]
    simp only [sq_abs]
  have hdistSq :
      dist (linePoint a b (x 0)) (linePoint a b (y 0)) ^ 2 =
        (1 + a ^ 2) * dist x y ^ 2 := by
    calc
      dist (linePoint a b (x 0)) (linePoint a b (y 0)) ^ 2 =
          dist (x 0) (y 0) ^ 2 +
            dist (a * x 0 + b) (a * y 0 + b) ^ 2 := by
            rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
            simp only [linePoint_zero, linePoint_one]
      _ = (1 + a ^ 2) * dist (x 0) (y 0) ^ 2 := by
        rw [hordinate]
        ring
      _ = (1 + a ^ 2) * dist x y ^ 2 := by
        rw [realPoint_dist_coordinate]
  have hscaleSq :
      (Real.sqrt (1 + a ^ 2) * dist x y) ^ 2 =
        (1 + a ^ 2) * dist x y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + a ^ 2)]
  have hsquared :
      dist (linePoint a b (x 0)) (linePoint a b (y 0)) ^ 2 =
        (Real.sqrt (1 + a ^ 2) * dist x y) ^ 2 :=
    hdistSq.trans hscaleSq.symm
  have hnonneg :
      0 ≤ Real.sqrt (1 + a ^ 2) * dist x y :=
    mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  apply le_antisymm
  · exact (sq_le_sq₀ dist_nonneg hnonneg).mp (le_of_eq hsquared)
  · exact (sq_le_sq₀ hnonneg dist_nonneg).mp (le_of_eq hsquared.symm)

/-- The Hausdorff dimension of the abscissas of a section of a
nonvertical line equals the Hausdorff dimension of that section.
The two sets are related by the affine graph map, which is Lipschitz,
and its first-coordinate inverse, which is also Lipschitz.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem lineAbscissas_dimH (E : Set PlanePoint) (a b : ℝ) :
    dimH (lineAbscissas E a b) =
      dimH (E ∩ {z : PlanePoint | z 1 = a * z 0 + b}) := by
  let f : RealPoint → PlanePoint := fun x => linePoint a b (x 0)
  let first : PlanePoint → RealPoint := fun z => euclideanOne (z 0)
  let K : ℝ≥0 :=
    ⟨Real.sqrt (1 + a ^ 2), Real.sqrt_nonneg _⟩
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (linePoint a b (x 0)) (linePoint a b (y 0)) ≤
      Real.sqrt (1 + a ^ 2) * dist x y
    exact (linePoint_graph_dist a b x y).le
  have hfirst : LipschitzWith 1 first := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (euclideanOne (z 0)) (euclideanOne (w 0)) ≤
      (1 : ℝ) * dist z w
    rw [one_mul, realPoint_dist_coordinate]
    exact euclidean_coordinate_dist_le z w (0 : Fin 2)
  have hleft : first ∘ f = (id : RealPoint → RealPoint) := by
    funext x
    apply PiLp.ext
    intro j
    fin_cases j
    simp [first, f, euclideanOne]
  have himage :
      f '' lineAbscissas E a b =
        E ∩ {z : PlanePoint | z 1 = a * z 0 + b} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      constructor
      · exact hx
      · change linePoint a b (x 0) 1 =
          a * linePoint a b (x 0) 0 + b
        simp only [linePoint_zero, linePoint_one]
    · rintro ⟨hzE, hzGraph⟩
      have hzPoint : linePoint a b (z 0) = z := by
        apply PiLp.ext
        intro j
        fin_cases j
        · exact linePoint_zero a b (z 0)
        · exact (linePoint_one a b (z 0)).trans hzGraph.symm
      refine ⟨euclideanOne (z 0), ?_, ?_⟩
      · change linePoint a b (z 0) ∈ E
        rw [hzPoint]
        exact hzE
      · change linePoint a b (z 0) = z
        exact hzPoint
  have hprojection :
      first '' (f '' lineAbscissas E a b) =
        lineAbscissas E a b := by
    rw [← Set.image_comp, hleft, Set.image_id]
  have hforward :
      dimH (f '' lineAbscissas E a b) ≤
        dimH (lineAbscissas E a b) :=
    hf.dimH_image_le _
  have hbackward :
      dimH (lineAbscissas E a b) ≤
        dimH (f '' lineAbscissas E a b) := by
    calc
      dimH (lineAbscissas E a b) =
          dimH (first '' (f '' lineAbscissas E a b)) := by
          rw [hprojection]
      _ ≤ dimH (f '' lineAbscissas E a b) :=
        hfirst.dimH_image_le _
  calc
    dimH (lineAbscissas E a b) =
        dimH (f '' lineAbscissas E a b) :=
      le_antisymm hbackward hforward
    _ = dimH (E ∩ {z : PlanePoint | z 1 = a * z 0 + b}) := by
      rw [himage]

end Kolmogorov.PointToSet
