/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedPointToSetLower

/-! # Upper gauged point dimension
Lutz–Lutz–Mayordomo (2023), Section 3 and Theorem 4.2. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- The upper gauged point dimension is the critical index for zero
limsup of the oracle-prefix information mass. Lutz–Lutz–Mayordomo,
equation (3.5), with the repository's prefix-complexity convention. -/
noncomputable def gaugedStrongPointDimension {X : Type*} [MetricSpace X]
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex,
    ⨅ (_ : limsup (gaugedPointMass P φ A x s) (𝓝[>] (0:ℝ)) = 0),
      ENNReal.ofReal s.1

/-- Vanishing point mass at all sufficiently small positive radii
bounds the upper gauged point dimension. Lutz–Lutz–Mayordomo,
equation (3.5). -/
theorem gaugedStrongPointDimension_le_of_tendsto {X : Type*} [MetricSpace X]
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ) (x : X)
    (s : PositiveGaugeIndex)
    (h : Tendsto (gaugedPointMass P φ A x s) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    gaugedStrongPointDimension P φ A x ≤ ENNReal.ofReal s.1 := by
  have hz : limsup (gaugedPointMass P φ A x s) (𝓝[>] (0:ℝ)) = 0 := h.limsup_eq
  unfold gaugedStrongPointDimension
  exact iInf_le_of_le s (iInf_le_of_le hz le_rfl)

end Kolmogorov.PointToSet
