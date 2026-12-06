/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.EuclideanAnalyticCofinal

/-! # Countable compact cores of analytic sets

Stull, Optimal Oracles for Point-to-Set Principles, Theorem 1(2).
A countable union of compact subsets is an F-sigma subset. The
construction works even when the Hausdorff measure at the
critical exponent vanishes.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Analytic subsets of positive-dimensional Euclidean space
contain a countable union of compact subsets with the same
Hausdorff dimension. Stull, Theorem 1(2). -/
theorem stull_analytic_compactUnion_dimH
    (n : ℕ) (hn : 0 < n) (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : AnalyticSet E) :
    ∃ K : ℚ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ q, K q ⊆ E ∧ IsCompact (K q)) ∧
      (⋃ q, K q) ⊆ E ∧ dimH (⋃ q, K q) = dimH E := by
  classical
  have hdim : dimH E ≤ (n : ℝ≥0∞) := by
    have h := dimH_mono (subset_univ E)
    simpa [Real.dimH_univ_eq_finrank] using h
  have hfin : dimH E ≠ ⊤ := ne_of_lt (hdim.trans_lt (by simp))
  have hchoose : ∀ q : ℚ, ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ E ∧ IsCompact K ∧
        (ENNReal.ofReal (q : ℝ) < dimH E →
          ENNReal.ofReal (q : ℝ) < dimH K) := by
    intro q
    by_cases hq : ENNReal.ofReal (q : ℝ) < dimH E
    · let t : ℝ≥0 := Real.toNNReal (q : ℝ)
      have ht : (t : ℝ≥0∞) < dimH E := hq
      obtain ⟨K,hKE,hK,hKt⟩ :=
        euclidean_exists_compact_dimH_gt_of_analytic hn hE ht
      exact ⟨K,hKE,hK,fun _ => hKt⟩
    · exact ⟨∅,empty_subset E,isCompact_empty,fun h => (hq h).elim⟩
  choose K hKE hK hKdim using hchoose
  have hsub : (⋃ q, K q) ⊆ E := iUnion_subset hKE
  refine ⟨K,fun q => ⟨hKE q,hK q⟩,hsub,
    le_antisymm (dimH_mono hsub) ?_⟩
  by_contra! hlt
  have hfinU : dimH (⋃ q, K q) ≠ ⊤ := ne_of_lt (hlt.trans_le le_top)
  have hreal := (ENNReal.toReal_lt_toReal hfinU hfin).2 hlt
  obtain ⟨q,hqL,hqU⟩ := exists_rat_btwn hreal
  have hqpos : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hqL
  have hqelow : dimH (⋃ q, K q) < ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_toReal hfinU]
    exact (ENNReal.ofReal_lt_ofReal_iff hqpos).2 hqL
  have hqehi : ENNReal.ofReal (q : ℝ) < dimH E := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (hqpos.trans hqU)).2 hqU
  exact (not_lt_of_ge (dimH_mono (subset_iUnion K q)))
    (hqelow.trans (hKdim q hqehi))

end Kolmogorov.PointToSet
