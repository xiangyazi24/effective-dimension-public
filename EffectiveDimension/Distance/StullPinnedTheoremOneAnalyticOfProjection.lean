/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheoremOneFrostman
import EffectiveDimension.Distance.PinnedFrostmanRetention
import EffectiveDimension.Distance.PinnedMeasureGridOracle

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Stull's Theorem 1 for analytic planar sets. Compact Frostman
pieces suffice for the sharp output; the only separate theorem
premise is the uniform projection estimate. Both lower bounds use
the same exceptional set of Hausdorff dimension at most one. -/
theorem stullTheoremOne_of_projection
    (E : Set PlanePoint) (s : ℝ) (hE : AnalyticSet E) (hs : 1 < s)
    (hdim : dimH E = ENNReal.ofReal s)
    (hproj : ∀ A x, StullProjectionUniform A x) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (s / 4 + 1 / 2) ≤ dimH (pinnedDistanceSet x E) ∧
        ENNReal.ofReal (3 / 4 : ℝ) ≤ dimH (pinnedDistanceSet x E) :=
  pinnedTheoremOne_of_frostmanRetention E s hE hs hdim
    (pinnedFrostmanRetention_of_finiteMeasure
      (pinnedFiniteMeasureRetention_of_probabilityMeasure pinnedProbabilityMeasureRetention)) hproj

end Kolmogorov.PointToSet
