/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.Geometry
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.Oracle.Joins

/-!
# Euclidean point oracle and joins

The canonical point oracle is the graph of the least-index Cauchy
name from the existing Euclidean rational presentation. No competing
encoding is introduced. It is available after the first factor
point is selected in the product dimension argument.

Lutz (2017), Section 3, oracle-relative point information.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- The dyadic rational-grid oracle of a Euclidean point, using
the project's canonical least-index Cauchy name.
Lutz (2017), Section 3, point-relative dimensions. -/
noncomputable def euclideanPointOracle (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) : Set ℕ :=
  pointOracle x

/-- The graph of the canonical Euclidean point oracle encodes its
unique precision-indexed rational approximation.
Lutz (2017), Section 3. -/
theorem euclideanPointOracle_graph (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (r i : ℕ) :
    Nat.pair r i ∈ euclideanPointOracle m x ↔
      i = euclideanPointIndex x r := by
  exact pointOracle_graph x r i

/-- The dyadic Cauchy name of a point is computable from its
canonical point oracle. Lutz (2017), Section 3. -/
theorem euclideanPointIndex_computable_relative (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ComputableIn {charOracle (euclideanPointOracle m x)}
      (euclideanPointIndex x) := by
  exact euclideanPointIndex_computableIn x

/-- The point oracle describes its own point with logarithmic
precision cost. Lutz (2017), Section 3, self-information. -/
theorem euclideanPointOracle_precision_log (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation m)
        (euclideanPointOracle m x) x (dyadicRadius r) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  exact pointOracle_precision_log x

/-- The upper effective dimension of a point relative to its own
oracle is zero. Lutz (2017), Section 3. -/
theorem euclideanPointOracle_upperDimension_zero (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (staticPointDimensions (euclideanPresentation m)
      (euclideanPointOracle m x) x).2 = 0 := by
  exact pointOracle_staticPointDimensions_upper_zero x

/-- Joining a base oracle to a point oracle gives access to both
the base oracle and the precision-indexed Cauchy name.
Lutz (2017), Section 3, relative oracle choice. -/
theorem euclideanPointOracle_join_base
    (A : Set ℕ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    charOracle A ≤ᵀ
      charOracle (oracleJoin A (euclideanPointOracle m x)) := by
  exact oracle_joins A (euclideanPointOracle m x)

/-- The joined oracle computes the selected point's oracle.
Lutz (2017), Section 3, information conditioning. -/
theorem euclideanPointOracle_join_point
    (A : Set ℕ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    charOracle (euclideanPointOracle m x) ≤ᵀ
      charOracle (oracleJoin A (euclideanPointOracle m x)) := by
  exact oracle_joins_right A (euclideanPointOracle m x)

/-- Joining any second oracle does not increase Euclidean
precision complexity beyond a fixed additive machine constant.
Lutz (2017), Section 3, oracle monotonicity. -/
theorem euclideanPointOracle_join_precision
    (m : ℕ) (A B : Set ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (δ : ℝ),
      precisionComplexity (euclideanPresentation m)
        (oracleJoin A B) x δ ≤
      precisionComplexity (euclideanPresentation m) A x δ +
        (c : ENat) := by
  exact precisionComplexity_oracleJoin_le
    (euclideanPresentation m) A B

end Kolmogorov.PointToSet
