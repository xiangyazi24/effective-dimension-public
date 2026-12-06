/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullExceptional
import EffectiveDimension.Projections.UniversalDirectionCover

/-! # Universal direction sets from the planar exceptional set estimate -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Fiedler–Stull, Corollary 28(1): an essentially one-dimensional set of
unit directions attains the maximal scalar projection dimension for every
planar set with an optimal Hausdorff oracle. -/
theorem fiedlerStullCorollary28_one
    (D : Set Plane)
    (hD : EssentiallySDimensionalDirections D 1) (hunit : D ⊆ Metric.sphere 0 1)
    (E : Set Plane) (hE : ∃ B, OptimalHausdorffOracle (euclideanPresentation 2) E B) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  obtain ⟨B, hB⟩ := hE
  exact fiedlerStullCorollary28_one_of_bound fiedlerStullTheorem27 D hD hunit E B hB

/-- Fiedler–Stull, Corollary 28(2): an essentially s-dimensional set of
unit directions attains the maximal scalar projection dimension for every
planar set of dimension at most s with an optimal Hausdorff oracle. The cover proof uses only the upper bound on the source set;
in particular it applies in the stated range s ≤ 1. -/
theorem fiedlerStullCorollary28_two
    (D : Set Plane) (s : ℝ≥0∞)
    (hD : EssentiallySDimensionalDirections D s) (hunit : D ⊆ Metric.sphere 0 1)
    (E : Set Plane) (hE : ∃ B, OptimalHausdorffOracle (euclideanPresentation 2) E B)
    (hEs : dimH E ≤ s) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  obtain ⟨B, hB⟩ := hE
  exact fiedlerStullCorollary28_two_of_bound fiedlerStullTheorem27 D s hD hunit E B hB hEs

end Kolmogorov.PointToSet
