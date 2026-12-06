/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformProjectionIntegerDichotomy
import EffectiveDimension.Distance.PinnedTheorem28Projection
import EffectiveDimension.Distance.StullPinnedTheoremOneAnalyticOfProjection

/-!
# Pinned distance sets: Stull's Theorems 1 and 28

The main results of D. M. Stull, "Pinned distance sets using effective
dimension" (arXiv:2207.12501), with the direction-uniform
projection theorem (Theorem 13, `stullProjectionUniform_allPoints`) supplied, so that
neither statement carries a premise beyond the paper's hypotheses.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Stull, Theorem 28: if 1 < d and the pin x and the point y satisfy
the conditions C1–C5 at exponent d relative to the oracle A, then the
distance |x − y| has effective dimension at least d/4 + 1/2 relative
to A joined with x. -/
theorem stullTheorem28 (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) :
    ENNReal.ofReal (d / 4 + 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).1 :=
  stullTheorem28_of_projection d A x y hd h (stullProjectionUniform_allPoints A x)

/-- Stull, Theorem 1: for an analytic planar set E of Hausdorff
dimension s > 1 there is an exceptional set of Hausdorff dimension at
most one outside which every pinned distance set of E has Hausdorff
dimension at least s/4 + 1/2, in particular at least 3/4. -/
theorem stullTheoremOne (E : Set PlanePoint) (s : ℝ) (hE : AnalyticSet E) (hs : 1 < s)
    (hdim : dimH E = ENNReal.ofReal s) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (s / 4 + 1 / 2) ≤ dimH (pinnedDistanceSet x E) ∧
        ENNReal.ofReal (3 / 4 : ℝ) ≤ dimH (pinnedDistanceSet x E) :=
  stullTheoremOne_of_projection E s hE hs hdim stullProjectionUniform_allPoints

end Kolmogorov.PointToSet
