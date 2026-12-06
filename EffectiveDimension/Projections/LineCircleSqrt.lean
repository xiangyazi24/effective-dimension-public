/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.TransverseCoordinates

/-! Quantitative stability of the radical in the transverse line-circle inverse.
This is a real-variable estimate, not a finite-precision decoding theorem. -/

namespace Kolmogorov.PointToSet

/-- One positive square-root margin suffices. The perturbed radicand needs only
to be nonnegative; no positive lower bound for it is used. -/
theorem sqrt_difference_le_div_margin {u v m : ℝ}
    (hm : 0 < m) (hu : m^2 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ |u-v| / m := by
  have hu0 : 0 ≤ u := (sq_nonneg m).trans hu
  have hmu : m ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq hm.le]
    exact Real.sqrt_le_sqrt hu
  have hsum : m ≤ Real.sqrt u + Real.sqrt v :=
    hmu.trans (le_add_of_nonneg_right (Real.sqrt_nonneg v))
  apply (le_div_iff₀ hm).2
  calc
    |Real.sqrt u - Real.sqrt v| * m ≤
        |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |u-v| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)),
        ← abs_mul]
      congr 1
      nlinarith only [Real.sq_sqrt hu0, Real.sq_sqrt hv]

/-- Perturbation of the line-circle radical using the determinant margin of
the exact solution. The perturbed scalar discriminant remains nonnegative. -/
theorem lineCircle_radical_difference_le {a b c q x y m D : ℝ}
    (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q)
    (hm : 0 < m) (htrans : m ≤ |a*y-b*x|) (hD : 0 ≤ D) :
    |Real.sqrt (q*(a^2+b^2)-c^2) - Real.sqrt D| ≤
      |q*(a^2+b^2)-c^2-D| / m :=
  sqrt_difference_le_div_margin hm
    (lineCircle_discriminant_margin hline hsphere hm.le htrans) hD

end Kolmogorov.PointToSet
