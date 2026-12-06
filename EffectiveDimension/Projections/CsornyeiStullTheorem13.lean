/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.RWThm61OS

/-!
# Csörnyei–Stull, Theorem 1.3, without hypotheses

Sources: M. Csörnyei, D. M. Stull, arXiv:2508.18228v4, Theorem 1.3; K. Ren, H. Wang,
arXiv:2308.08819v3, Theorems 4.1 and 6.1; T. Orponen, P. Shmerkin, arXiv:2301.10199, Theorem 5.2.

* `renWangIncidence`: the Ren–Wang incidence estimate (Csörnyei–Stull, Theorem 2.1), from
  Ren–Wang's Theorem 6.1 (`rw_thm_61`, proved from Orponen–Shmerkin's Theorem 5.2).
* `csornyeiStull_theorem13_noncollinear`, `csornyeiStull_theorem13_collinear`:
  Csörnyei–Stull, Theorem 1.3, (1) and (2), with no hypothesis left.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open MeasureTheory

/-- **Ren–Wang, Theorem 4.1** in the form used by Csörnyei–Stull (their Theorem 2.1). -/
theorem renWangIncidence : RenWangIncidenceEstimate :=
  renWangIncidence_of_thm61 fun _ hs0 hs1 _ hε => rw_thm_61 hs0 hs1 hε

/-- **Csörnyei–Stull, Theorem 1.3, (1)**: if `X` is not contained in a line, then
`sup_{x ∈ X} dim_H π_x(Y \ {x}) ≥ min{(dim_H X + dim_H Y)/2, dim_H Y, 1}`. -/
theorem csornyeiStull_theorem13_noncollinear
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < dimH X) (hXL : ∀ L, IsPlaneAffineLine L → ¬ X ⊆ L) :
    min (min ((dimH Y + dimH X) / 2) (dimH Y)) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  csornyeiStull_radial_noncollinear renWangIncidence hX hY hXpos hXL

/-- **Csörnyei–Stull, Theorem 1.3, (2)**: if `X ⊆ L₀` for a line `L₀`, the same bound holds with
`Y \ L₀` in place of `Y`. -/
theorem csornyeiStull_theorem13_collinear
    {X Y L₀ : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < dimH X) (hL₀ : IsPlaneAffineLine L₀) (hXL₀ : X ⊆ L₀) :
    min (min ((dimH (Y \ L₀) + dimH X) / 2) (dimH (Y \ L₀))) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  csornyeiStull_radial_collinear renWangIncidence hX hY hXpos hL₀ hXL₀

end

end Kolmogorov.PointToSet
