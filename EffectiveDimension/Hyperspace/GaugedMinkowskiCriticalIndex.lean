/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.GaugedMinkowskiDimension

/-!
# Access lemmas for the upper gauged Minkowski critical index

The upper gauged Minkowski dimension is the infimum of the indices `s` at which
`N(Z, r) * φ_s(r)` has vanishing limsup as `r → 0⁺`. This module restates its two defining
inequalities in terms of `limsup`, which is the form used by the specified-radius packing
arguments for Lutz, Lutz and Mayordomo (2023), Theorem 5.2.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

variable {Y : Type*} [MetricSpace Y]

/-- Below a bound on the upper gauged Minkowski dimension there is an index with
vanishing covering mass. Lutz–Lutz–Mayordomo (2023), §2. -/
theorem exists_limsup_zero_of_gaugedUpperMinkowskiDimension_lt (Ψ : GaugeFamily) (Z : Set Y)
    {u : ℝ≥0∞} (h : gaugedUpperMinkowskiDimension Ψ Z < u) :
    ∃ s : PositiveGaugeIndex, ENNReal.ofReal s.1 < u ∧
      limsup (fun r : ℝ =>
        openBallCoveringNumber Z r * (Ψ.gaugeAt s).weight (ENNReal.ofReal r))
        (𝓝[>] (0 : ℝ)) = 0 := by
  unfold gaugedUpperMinkowskiDimension gaugedCoverCriticalIndex at h
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp h
  obtain ⟨hz, hlt⟩ := iInf_lt_iff.mp hs
  exact ⟨s, hlt, hz⟩

/-- Vanishing covering mass at an index bounds the upper gauged Minkowski dimension.
Lutz–Lutz–Mayordomo (2023), §2. -/
theorem gaugedUpperMinkowskiDimension_le_of_limsup_eq_zero (Ψ : GaugeFamily) (Z : Set Y)
    (s : PositiveGaugeIndex)
    (h : limsup (fun r : ℝ =>
        openBallCoveringNumber Z r * (Ψ.gaugeAt s).weight (ENNReal.ofReal r))
        (𝓝[>] (0 : ℝ)) = 0) :
    gaugedUpperMinkowskiDimension Ψ Z ≤ ENNReal.ofReal s.1 :=
  gaugedCoverCriticalIndex_true_le _ s h

/-- Below the upper gauged Minkowski dimension the covering mass has no vanishing limsup.
Lutz–Lutz–Mayordomo (2023), §2. -/
theorem limsup_ne_zero_of_lt_gaugedUpperMinkowskiDimension (Ψ : GaugeFamily) (Z : Set Y)
    {t : ℝ} (h : ENNReal.ofReal t < gaugedUpperMinkowskiDimension Ψ Z)
    (u : PositiveGaugeIndex) (hu : u.1 ≤ t) :
    limsup (fun r : ℝ =>
        openBallCoveringNumber Z r * (Ψ.gaugeAt u).weight (ENNReal.ofReal r))
        (𝓝[>] (0 : ℝ)) ≠ 0 := by
  intro hz
  have h1 := gaugedUpperMinkowskiDimension_le_of_limsup_eq_zero Ψ Z u hz
  exact absurd (h.trans_le h1) (not_lt.mpr (ENNReal.ofReal_le_ofReal hu))

/-- The upper gauged Minkowski dimension is at least `t` when no index at most `t` has
vanishing covering mass. Lutz–Lutz–Mayordomo (2023), §2. -/
theorem le_gaugedUpperMinkowskiDimension_of_limsup_ne_zero (Ψ : GaugeFamily) (Z : Set Y)
    (t : ℝ)
    (h : ∀ u : PositiveGaugeIndex, u.1 ≤ t →
      limsup (fun r : ℝ =>
        openBallCoveringNumber Z r * (Ψ.gaugeAt u).weight (ENNReal.ofReal r))
        (𝓝[>] (0 : ℝ)) ≠ 0) :
    ENNReal.ofReal t ≤ gaugedUpperMinkowskiDimension Ψ Z :=
  le_gaugedCoverCriticalIndex_true _ t h

end Kolmogorov.PointToSet
