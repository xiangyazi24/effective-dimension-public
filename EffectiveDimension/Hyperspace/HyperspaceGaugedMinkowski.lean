/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.HyperspaceFiniteCovers
import EffectiveDimension.Hyperspace.GaugedMinkowskiDimension

/-! # Gauged Minkowski dimensions of the Hausdorff hyperspace -/

namespace Kolmogorov.PointToSet

open Metric Filter TopologicalSpace
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- The open hyperspace covering number is at most the exponential
of the base covering number at half the radius, including infinite
covering numbers. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspace_coveringNumber_upper (E : Set X) {r : ℝ} (hr : 0 < r) :
    openBallCoveringNumber (hyperspaceOver E) r ≤
      twoPowCover (openBallCoveringNumber E ((1/2:ℝ)*r)) := by
  have heq : (1/2:ℝ)*r = r/2 := by ring
  rw [heq]
  by_cases h : openBallCoveringNumber E (r/2) = ⊤
  · simp [h]
  obtain ⟨F,hF,hN⟩ := openBallCoveringNumber_finset_attained E (r/2) h
  rw [hN, twoPowCover_natCast]
  refine (hyperspace_openCover_le_of_baseCover E F hr hF).trans ?_
  exact_mod_cast Nat.sub_le (2 ^ F.card) 1

/-- A hyperspace r-cover bounds the exponential of the base open
covering number at radius 4r. The extra one is the empty subset
omitted by the Hausdorff hyperspace.
Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspace_coveringNumber_lower (E : Set X) {r : ℝ} (hr : 0 < r) :
    twoPowCover (openBallCoveringNumber E (4*r)) ≤
      openBallCoveringNumber (hyperspaceOver E) r + 1 := by
  by_cases h : openBallCoveringNumber (hyperspaceOver E) r = ⊤
  · simp [h]
  obtain ⟨C,hC,hH⟩ := openBallCoveringNumber_finset_attained (hyperspaceOver E) r h
  obtain ⟨F,hF,hcount⟩ := hyperspace_baseCover_of_openCover E C hr hC
  have hN := openBallCoveringNumber_le_finset_card E (4*r) F hF
  have hm := twoPowCover_mono hN
  rw [twoPowCover_natCast] at hm
  rw [hH]
  exact hm.trans (by exact_mod_cast hcount)

/-- The upper and lower jump-gauged Minkowski dimensions of the
Hausdorff hyperspace equal the corresponding base gauged dimensions
under cross-parameter scale comparison. No compactness assumption
on E is needed. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem gaugedHyperspaceMinkowskiDimensions (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (E : Set X) :
    gaugedJumpUpperMinkowskiDimension φ (hyperspaceOver E) =
        gaugedUpperMinkowskiDimension φ E ∧
    gaugedJumpLowerMinkowskiDimension φ (hyperspaceOver E) =
        gaugedLowerMinkowskiDimension φ E := by
  apply gaugedMinkowskiDimensions_jump_eq_of_cover φ hφ
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hyperspace_coveringNumber_upper E hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hyperspace_coveringNumber_lower E hr

end Kolmogorov.PointToSet
