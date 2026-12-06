/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-! # Fibre budget using a finite direction slope with loss -/

namespace Kolmogorov.PointToSet

/-- Compare the fibre upper cap with a lower estimate using a direction slope
of one minus loss. The multiplicative gap is positive after fixing eta and
then choosing the loss below one minus eta. Lutz–Stull, repaired proof of
Theorem 4.1. -/
theorem projectionFibreWidth_le
    {η loss r t K upperError lowerError : ℝ}
    (hgap : 0 < 1 - loss - η)
    (hupper : K ≤ η * r + upperError)
    (hlower : η * t + (1 - loss) * (r - t) - lowerError ≤ K) :
    r - t ≤ (upperError + lowerError) / (1 - loss - η) := by
  apply (le_div_iff₀ hgap).2
  linarith only [hupper, hlower]

/-- Charge coarse-to-fine repair using the sum of the separate upper and
lower errors. This budget accepts a direction slope below one and does not
require a logarithmic deficiency for the direction. Lutz–Stull,
repaired Lemma 3.1 and Theorem 4.1. -/
theorem projectionFineCost_le
    {η loss r t K upperError lowerError dimension overhead fineCost : ℝ}
    (hgap : 0 < 1 - loss - η) (hdim : 0 ≤ dimension)
    (hupper : K ≤ η * r + upperError)
    (hlower : η * t + (1 - loss) * (r - t) - lowerError ≤ K)
    (hcost : fineCost ≤ dimension * (r - t) + overhead) :
    fineCost ≤ dimension * ((upperError + lowerError) / (1 - loss - η)) + overhead :=
  hcost.trans (add_le_add
    (mul_le_mul_of_nonneg_left (projectionFibreWidth_le hgap hupper hlower) hdim) le_rfl)

end Kolmogorov.PointToSet
