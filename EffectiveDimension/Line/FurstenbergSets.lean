/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generalized Furstenberg sets

Definitions for Section 4 of N. Lutz and D. M. Stull, *Bounding the
dimension of points on a line*, Information and Computation 275 (2020).
A set `E` in the plane is an `(α, β)`-generalized Furstenberg set when a
set `J` of unit directions of Hausdorff dimension at least `β` carries,
for every `e ∈ J`, an affine line in direction `e` whose intersection
with `E` has Hausdorff dimension at least `α`.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The affine line through `p` with direction `e`. -/
def lineCarrier (p e : PlanePoint) : Set PlanePoint :=
  {z | ∃ t : ℝ, z = p + t • e}

/-- `E` is an `(α, β)`-generalized Furstenberg set: some set `J` of unit
directions with `dimH J ≥ β` has, for every `e ∈ J`, a line in
direction `e` meeting `E` in a set of Hausdorff dimension at least `α`.
Lutz–Stull (2020), Section 4, the class `F_{αβ}`. -/
def IsGeneralizedFurstenberg (α β : ℝ) (E : Set PlanePoint) : Prop :=
  ∃ J : Set PlanePoint,
    (∀ e ∈ J, ‖e‖ = 1) ∧
    ENNReal.ofReal β ≤ dimH J ∧
    ∀ e ∈ J, ∃ p : PlanePoint,
      ENNReal.ofReal α ≤ dimH (E ∩ lineCarrier p e)

/-- The abscissas `x` for which the point `(x, a x + b)` lies in `E`. -/
def lineAbscissas (E : Set PlanePoint) (a b : ℝ) : Set RealPoint :=
  {x | linePoint a b (x 0) ∈ E}

end Kolmogorov.PointToSet
