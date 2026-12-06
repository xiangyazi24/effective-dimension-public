/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenFrostmanBadCentre
import EffectiveDimension.Distance.FrostmanExistence

/-! Use the planar compact Frostman lemma to discharge the compact
measure-existence premise of the exceptional-centre theorem. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

theorem exists_radial_exceptional_of_frostman_of_compact_approx
    (hApprox : BorelDimCompactApproximation)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support) {t : ℝ≥0} {C : ℝ}
    (hμ : FrostmanBallBound μ t C) (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - (t : ℝ)) ∧
      ∀ x ∉ B ∪ μ.support, radialPushforward μ x ≪ planarArcLength :=
  exists_radial_exceptional_of_frostman hApprox frostmanLemma μ hcompact hμ ht₁ ht₂

end Kolmogorov.PointToSet

