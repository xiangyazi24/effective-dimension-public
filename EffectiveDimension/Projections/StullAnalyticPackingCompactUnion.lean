/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.AnalyticPackingCompact
import EffectiveDimension.Projections.OptimalPackingOracle
import EffectiveDimension.Euclidean.Presentation

/-! # Countable compact cores of analytic sets for packing dimension

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2),
Theorem 1(4): every analytic set `E` contains an `F_σ` subset with the same
packing dimension. The `F_σ` set is a countable union of compact subsets of `E`.

The proof uses the compact inner regularity of packing dimension for analytic
sets, `exists_isCompact_subset_lt_packing_of_analyticSet` (the dimension form of
Joyce–Preiss, which Stull cites as Theorem 1(3)), once for every rational level
below `dimP E`. The Hausdorff counterpart, Theorem 1(2), is
`stull_analytic_compactUnion_dimH`.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

/-- **Stull, Theorem 1(4).** An analytic subset of a separable metric space with
a presentation contains a countable union of compact subsets (an `F_σ` subset)
with the same packing dimension. -/
theorem stull_analytic_compactUnion_packing (P : Presentation X) {E : Set X}
    (hE : AnalyticSet E) :
    ∃ K : ℚ → Set X,
      (∀ q, K q ⊆ E ∧ IsCompact (K q)) ∧
      (⋃ q, K q) ⊆ E ∧
      metricPackingDimension (⋃ q, K q) = metricPackingDimension E := by
  classical
  have hchoose : ∀ q : ℚ, ∃ K : Set X, K ⊆ E ∧ IsCompact K ∧
      (ENNReal.ofReal (q : ℝ) < metricPackingDimension E →
        ENNReal.ofReal (q : ℝ) < metricPackingDimension K) := by
    intro q
    by_cases hq : ENNReal.ofReal (q : ℝ) < metricPackingDimension E
    · obtain ⟨K, hKE, hK, hKq⟩ :=
        exists_isCompact_subset_lt_packing_of_analyticSet P hE hq
      exact ⟨K, hKE, hK, fun _ => hKq⟩
    · exact ⟨∅, empty_subset E, isCompact_empty, fun h => (hq h).elim⟩
  choose K hKE hK hKdim using hchoose
  have hsub : (⋃ q, K q) ⊆ E := iUnion_subset hKE
  refine ⟨K, fun q => ⟨hKE q, hK q⟩, hsub,
    le_antisymm (packingRet_set_mono P hsub) ?_⟩
  by_contra! hlt
  obtain ⟨q, hq0, hqL, hqU⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
  have hqL' : metricPackingDimension (⋃ q, K q) < ENNReal.ofReal (q : ℝ) := hqL
  have hqU' : ENNReal.ofReal (q : ℝ) < metricPackingDimension E := hqU
  exact (not_lt_of_ge (packingRet_set_mono P (subset_iUnion K q)))
    (hqL'.trans (hKdim q hqU'))

/-- **Stull, Theorem 1(4), Euclidean form.** -/
theorem stull_analytic_compactUnion_packing_euclidean (n : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : AnalyticSet E) :
    ∃ K : ℚ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ q, K q ⊆ E ∧ IsCompact (K q)) ∧
      (⋃ q, K q) ⊆ E ∧
      metricPackingDimension (⋃ q, K q) = metricPackingDimension E :=
  stull_analytic_compactUnion_packing (euclideanPresentation n) hE

/-- The `F_σ` form of Stull, Theorem 1(4): `E` contains a countable union of
closed subsets with the same packing dimension. -/
theorem stull_analytic_exists_closedUnion_packing (P : Presentation X) {E : Set X}
    (hE : AnalyticSet E) :
    ∃ C : ℚ → Set X, (∀ q, IsClosed (C q)) ∧ (⋃ q, C q) ⊆ E ∧
      metricPackingDimension (⋃ q, C q) = metricPackingDimension E := by
  obtain ⟨K, hK, hsub, hdim⟩ := stull_analytic_compactUnion_packing P hE
  exact ⟨K, fun q => (hK q).2.isClosed, hsub, hdim⟩

end Kolmogorov.PointToSet
