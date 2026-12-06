/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullRadialBounds

/-!
# Csörnyei–Stull, Theorems 1.1 and 1.2 (Orponen–Shmerkin–Wang)

Source: M. Csörnyei, D. M. Stull, arXiv:2508.18228v4, Theorems 1.1 and 1.2, due to
T. Orponen, P. Shmerkin, H. Wang. As in their Remark 1.5, both follow from Theorem 1.3
(`csornyeiStull_theorem13_noncollinear`, `csornyeiStull_theorem13_collinear`); the reductions are
in `csornyeiStull_radial_noncollinear_lower_bound` and
`csornyeiStull_radial_high_dimensional_target`, restated here under the printed theorem numbers.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- **Csörnyei–Stull, Theorem 1.1** (Orponen–Shmerkin–Wang): if `X` is a Borel set not contained
in any line, then for every Borel set `Y`,
`sup_{x ∈ X} dim_H π_x(Y \ {x}) ≥ min{dim_H X, dim_H Y, 1}`. -/
theorem csornyeiStull_theorem11
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXL : ∀ L, IsPlaneAffineLine L → ¬ X ⊆ L) :
    min (min (dimH X) (dimH Y)) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  csornyeiStull_radial_noncollinear_lower_bound hX hY hXL

/-- **Csörnyei–Stull, Theorem 1.2** (Orponen–Shmerkin–Wang): if `X` is a nonempty Borel set and
`Y` is a Borel set with `dim_H Y > 1`, then
`sup_{x ∈ X} dim_H π_x(Y \ {x}) ≥ min{dim_H X + dim_H Y - 1, 1}`. -/
theorem csornyeiStull_theorem12
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXne : X.Nonempty) (hYgt : 1 < dimH Y) :
    min (dimH X + dimH Y - 1) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  csornyeiStull_radial_high_dimensional_target hX hY hXne hYgt

end

end Kolmogorov.PointToSet
