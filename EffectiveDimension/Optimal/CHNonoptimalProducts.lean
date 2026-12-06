/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetNonoptimal
import EffectiveDimension.Projections.OptimalHausdorffProduct

/-!
# Nonoptimal Hausdorff oracles for Euclidean products

The product theorem transfers nonexistence of an optimal Hausdorff oracle
from the second factor to the product when the first factor is nonempty
and has equal Hausdorff and packing dimensions. This is the product
reduction used in Stull's higher-dimensional construction.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 21 and Theorem 22.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- A regular nonempty first factor cannot remove the failure of
Hausdorff optimality of the second factor. This is the contrapositive
direction of Stull's product lemma, with the nonempty-factor hypothesis
required by the project's witness-based definition.
Stull, Lemma 21. -/
theorem euclideanProduct_not_optimal_of_not_optimal_right
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (F : Set (EuclideanSpace ℝ (Fin m)))
    (G : Set (EuclideanSpace ℝ (Fin n)))
    (hF : F.Nonempty)
    (hregular : dimH F = metricPackingDimension F)
    (hG : ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation n) G A) :
    ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation (m + n))
        (euclideanProductSet m n F G) A := by
  intro hProduct
  apply hG
  exact (exists_optimalHausdorffOracle_euclideanProduct_iff_of_pos
    m n hm hn F G hF hregular).mp hProduct

/-- The critical two-dimensional, unit-slope case reduces to a
one-dimensional regular factor of dimension one half and a
one-dimensional Stull set of dimension one half. The regular factor
must be supplied with its Hausdorff/packing equality; its explicit
Cantor construction is the remaining geometric obligation.
Stull, Theorem 22, critical case. -/
theorem stullCriticalProduct_nonoptimal
    (F G : Set (EuclideanSpace ℝ (Fin 1)))
    (hF : F.Nonempty)
    (hregular : dimH F = metricPackingDimension F)
    (hG : ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation 1) G A) :
    ¬ ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation 2)
        (euclideanProductSet 1 1 F G) A :=
  euclideanProduct_not_optimal_of_not_optimal_right
    1 1 (by decide) (by decide) F G hF hregular hG

end Kolmogorov.PointToSet
