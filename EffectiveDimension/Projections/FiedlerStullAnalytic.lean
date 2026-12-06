/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.AnalyticOptimalHausdorffOracle
import EffectiveDimension.Projections.FiedlerStullUniversal

/-!
# Universal direction sets for nonempty analytic planar sets

Every nonempty analytic planar set has an optimal Hausdorff oracle, so the oracle hypothesis of the
Fiedler–Stull exceptional-direction estimate (Theorems 1 and 27) and of the universality corollary
(Corollary 28) is satisfied for all of them. These are the unconditional forms for analytic sets.

Reference: Fiedler–Stull, *Universal sets for projections*, Theorem 27 and Corollary 28; Stull,
*Optimal oracles for point-to-set principles*, Lemma 15.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Fiedler–Stull, Theorem 1 for a nonempty analytic planar set: for `0 < s ≤ min(dimH E, 1)` the unit
directions whose projection has Hausdorff dimension below `s` form a set of Hausdorff dimension at
most `s`. -/
theorem fiedlerStullTheorem1_of_analytic (E : Set Plane) (hE : AnalyticSet E) (hne : E.Nonempty)
    (s : ℝ≥0∞) (hs : 0 < s) (hsE : s ≤ dimH E) (hs1 : s ≤ 1) :
    dimH {e : Plane | e ∈ Metric.sphere 0 1 ∧
      dimH ((fun z => inner ℝ e z) '' E) < s} ≤ s :=
  fiedlerStullTheorem1 E (exists_optimalHausdorffOracle_of_analytic_planar E hE hne) s hs hsE hs1

/-- Fiedler–Stull, Corollary 28(1) for a nonempty analytic planar set: an essentially one-dimensional
set of unit directions contains a direction attaining the maximal projection dimension. -/
theorem fiedlerStullCorollary28_one_of_analytic
    (D : Set Plane) (hD : EssentiallySDimensionalDirections D 1) (hunit : D ⊆ Metric.sphere 0 1)
    (E : Set Plane) (hE : AnalyticSet E) (hne : E.Nonempty) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 :=
  fiedlerStullCorollary28_one D hD hunit E (exists_optimalHausdorffOracle_of_analytic_planar E hE hne)

/-- Fiedler–Stull, Corollary 28(2) for a nonempty analytic planar set of Hausdorff dimension at most
`s`: an essentially `s`-dimensional set of unit directions contains a direction attaining the maximal
projection dimension. -/
theorem fiedlerStullCorollary28_two_of_analytic
    (D : Set Plane) (s : ℝ≥0∞) (hD : EssentiallySDimensionalDirections D s)
    (hunit : D ⊆ Metric.sphere 0 1) (E : Set Plane) (hE : AnalyticSet E) (hne : E.Nonempty)
    (hEs : dimH E ≤ s) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 :=
  fiedlerStullCorollary28_two D s hD hunit E (exists_optimalHausdorffOracle_of_analytic_planar E hE hne)
    hEs

end Kolmogorov.PointToSet
