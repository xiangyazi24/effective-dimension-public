/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.BorelDimCompactApproximation
import EffectiveDimension.Distance.OrponenFrostmanExceptional

/-!
# Orponen radial projection theorem

For a finite compactly supported t-Frostman measure in the plane with
1 < t <= 2 there is a Borel set of Hausdorff dimension at most 2 - t
outside which (and outside the support) every radial projection is
absolutely continuous with respect to arc length.

T. Orponen, *On the dimension and smoothness of radial projections*,
Anal. PDE 12 (2019); the form used by Stull, *Pinned Distance Sets Using
Effective Dimension*.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

theorem orponen_radial_exceptional_frostman
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support) {t : ℝ≥0} {C : ℝ}
    (hμ : FrostmanBallBound μ t C) (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - (t : ℝ)) ∧
      ∀ x ∉ B ∪ μ.support, radialPushforward μ x ≪ planarArcLength :=
  exists_radial_exceptional_of_frostman_of_compact_approx
    borelDimCompactApproximation μ hcompact hμ ht₁ ht₂

end Kolmogorov.PointToSet

