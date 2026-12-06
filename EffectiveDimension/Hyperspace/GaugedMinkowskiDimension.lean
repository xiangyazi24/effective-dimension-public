/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.GaugedCoverLimits
import EffectiveDimension.Hyperspace.JumpGaugeDefinitions

/-! Generic open-ball Minkowski dimensions for Lutz–Lutz–Mayordomo
(2023), Theorem 5.1. This module does not involve packing measure. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Upper gauged Minkowski dimension of a set, using covers by open
balls of numerical radius. Lutz–Lutz–Mayordomo (2023), §2. -/
noncomputable def gaugedUpperMinkowskiDimension (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  gaugedCoverCriticalIndex true (fun s r =>
    openBallCoveringNumber E r * (φ.gaugeAt s).weight (ENNReal.ofReal r))

/-- Lower gauged Minkowski dimension of a set, using covers by open
balls of numerical radius. Lutz–Lutz–Mayordomo (2023), §2. -/
noncomputable def gaugedLowerMinkowskiDimension (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  gaugedCoverCriticalIndex false (fun s r =>
    openBallCoveringNumber E r * (φ.gaugeAt s).weight (ENNReal.ofReal r))

/-- Upper Minkowski dimension measured with the jump of the gauge
family. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
noncomputable def gaugedJumpUpperMinkowskiDimension (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  gaugedCoverCriticalIndex true (fun s r =>
    openBallCoveringNumber E r * coverJumpWeight ((φ.gaugeAt s).weight (ENNReal.ofReal r)))

/-- Lower Minkowski dimension measured with the jump of the gauge
family. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
noncomputable def gaugedJumpLowerMinkowskiDimension (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  gaugedCoverCriticalIndex false (fun s r =>
    openBallCoveringNumber E r * coverJumpWeight ((φ.gaugeAt s).weight (ENNReal.ofReal r)))

/-- Exponential open-ball covering inequalities imply both upper and
lower Minkowski jump identities. This is the critical-index part of
Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem gaugedMinkowskiDimensions_jump_eq_of_cover (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (E : Set X) (C : Set Y)
    (hupper : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      openBallCoveringNumber C r ≤ twoPowCover (openBallCoveringNumber E ((1/2:ℝ)*r)))
    (hlower : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      twoPowCover (openBallCoveringNumber E (4*r)) ≤ openBallCoveringNumber C r + 1) :
    gaugedJumpUpperMinkowskiDimension φ C = gaugedUpperMinkowskiDimension φ E ∧
      gaugedJumpLowerMinkowskiDimension φ C = gaugedLowerMinkowskiDimension φ E :=
  ⟨gaugedCoverCriticalIndex_jump_eq φ hφ true _ _ hupper hlower,
    gaugedCoverCriticalIndex_jump_eq φ hφ false _ _ hupper hlower⟩

end Kolmogorov.PointToSet
