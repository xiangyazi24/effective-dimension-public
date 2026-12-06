/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.EuclideanAnalyticCofinal
import EffectiveDimension.Projections.FiedlerStullLemma15Printed
import EffectiveDimension.Projections.PackingUniformCore

/-!
# Stull, *Optimal oracles for point-to-set principles*, Lemmas 15 and 17

Statements of arXiv:2101.11152v2:

* Lemma 15. "Every analytic set E has optimal Hausdorff oracles."
* Lemma 17. "Suppose that E ⊆ ℝⁿ satisfies dim_H(E) = dim_P(E). Then E has an optimal
  Hausdorff oracle. Moreover, the join (A, B) is an optimal Hausdorff oracle, where A and B
  are the Hausdorff and packing oracles, respectively, of E."

Definition 3 asks, for every auxiliary oracle and every ε > 0, for a point of E. So the empty
set, which is analytic and has dim_H ∅ = dim_P ∅ = 0, has no optimal Hausdorff oracle, and both
printed statements are false for E = ∅ (`stull_lemma15_printed_false`,
`stull_lemma17_printed_false`). Corollary 16 ("assuming AD, every set E ⊆ ℝⁿ has optimal
Hausdorff oracles") fails for the same reason; AD plays no role.

The repaired statements add `E.Nonempty` and hold in every ambient dimension, including
`n = 0` (`stull_lemma15`, `stull_lemma17`, `stull_lemma17_join`).
-/

namespace Kolmogorov.PointToSet

open Filter Set MeasureTheory
open scoped ENNReal

/-- In `ℝ⁰` every point is presented exactly, so its precision complexity is bounded by the
complexity of index `0` at every positive radius. -/
theorem precisionComplexityNat_fin_zero_le (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 0))
    {δ : ℝ} (hδ : 0 < δ) :
    precisionComplexityNat (euclideanPresentation 0) A x δ ≤ oracleNatComplexity A 0 := by
  have hdist : dist ((euclideanPresentation 0).ι 0) x < δ := by
    rw [Subsingleton.elim ((euclideanPresentation 0).ι 0) x, dist_self]
    exact hδ
  have h : precisionComplexity (euclideanPresentation 0) A x δ ≤
      (oracleNatComplexity A 0 : ENat) :=
    iInf_le_of_le 0 (iInf_le_of_le hdist le_rfl)
  have h' := ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h'
  exact h'

/-- Both effective dimensions of the point of `ℝ⁰` vanish relative to every oracle. -/
theorem staticPointDimensions_fin_zero (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 0)) :
    (staticPointDimensions (euclideanPresentation 0) A x).1 = 0 ∧
      (staticPointDimensions (euclideanPresentation 0) A x).2 = 0 := by
  have hup : (staticPointDimensions (euclideanPresentation 0) A x).2 = 0 := by
    refine staticPointDimensions_upper_eq_zero_of_log_bound A x 0
      (oracleNatComplexity A 0) (Eventually.of_forall fun r => ?_)
    have h := precisionComplexityNat_fin_zero_le A x (δ := dyadicRadius r)
      (by unfold dyadicRadius; positivity)
    simp only [zero_mul, zero_add]
    exact_mod_cast h
  refine ⟨le_antisymm ?_ bot_le, hup⟩
  rw [← hup]
  exact liminf_le_limsup

/-- Every nonempty subset of `ℝ⁰` has an optimal Hausdorff oracle (any oracle will do). -/
theorem optimalHausdorffOracle_fin_zero (E : Set (EuclideanSpace ℝ (Fin 0)))
    (hne : E.Nonempty) (A : Set ℕ) :
    OptimalHausdorffOracle (euclideanPresentation 0) E A := by
  have hdim : dimH E = 0 := dimH_subsingleton (Set.subsingleton_of_subsingleton)
  refine ⟨?_, ?_⟩
  · rw [hdim]
    refine le_antisymm (iSup₂_le fun x _ => ?_) bot_le
    exact (staticPointDimensions_fin_zero A x).1.le
  · intro B ε hε
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, by rw [hdim]; exact zero_le, ?_⟩
    filter_upwards [eventually_ge_atTop ⌈(oracleNatComplexity A 0 : ℝ) / ε⌉₊] with r hr
    have h1 : (precisionComplexityNat (euclideanPresentation 0) A x (dyadicRadius r) : ℝ) ≤
        oracleNatComplexity A 0 := by
      exact_mod_cast precisionComplexityNat_fin_zero_le A x
        (by unfold dyadicRadius; positivity)
    have h2 : (oracleNatComplexity A 0 : ℝ) ≤ ε * r := by
      have h3 : (oracleNatComplexity A 0 : ℝ) / ε ≤ r :=
        (Nat.le_ceil _).trans (by exact_mod_cast hr)
      rwa [div_le_iff₀ hε, mul_comm] at h3
    have h4 : (0 : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 0) (oracleJoin A B) x
          (dyadicRadius r) := Nat.cast_nonneg _
    linarith

/-- **Stull, Lemma 15 (repaired).** Every nonempty analytic set in `ℝⁿ`, for every `n`
including `n = 0`, has an optimal Hausdorff oracle. -/
theorem stull_lemma15 {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : AnalyticSet E) (hne : E.Nonempty) :
    ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, optimalHausdorffOracle_fin_zero E hne ∅⟩
  · exact exists_optimalHausdorffOracle_of_analytic_euclidean hn E hE hne

/-- **Stull, Lemma 15 as printed is false**: the empty set is analytic and has no optimal
Hausdorff oracle, in every ambient dimension. -/
theorem stull_lemma15_printed_false (n : ℕ) :
    ¬ ∀ E : Set (EuclideanSpace ℝ (Fin n)), AnalyticSet E →
      ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  intro h
  obtain ⟨A, hA⟩ := h ∅ MeasureTheory.analyticSet_empty
  exact not_optimalHausdorffOracle_empty _ A hA

/-- **Stull, Lemma 17, first clause (repaired).** A nonempty set in `ℝⁿ` with equal Hausdorff
and packing dimensions has an optimal Hausdorff oracle. -/
theorem stull_lemma17 {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (heq : dimH E = metricPackingDimension E) :
    ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A :=
  exists_optimalHausdorffOracle_euclidean_of_dimH_eq_packing n E hne heq

/-- **Stull, Lemma 17, join clause (repaired).** For a nonempty set in `ℝⁿ` with equal
Hausdorff and packing dimensions, the join of a Hausdorff oracle `A` and a packing oracle `B`
of `E` is an optimal Hausdorff oracle. -/
theorem stull_lemma17_join {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (heq : dimH E = metricPackingDimension E) (A B : Set ℕ)
    (hA : (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation n) A x).1) = dimH E)
    (hB : (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation n) B x).2) =
      metricPackingDimension E) :
    OptimalHausdorffOracle (euclideanPresentation n) E (oracleJoin A B) := by
  have hdim : dimH E ≤ (n : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    simpa only [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] using h
  exact optimalHausdorffOracle_join_of_dimH_eq_packing (euclideanPresentation n) E hne
    (ne_top_of_le_ne_top (by simp) hdim) heq A B hA.le hB.le

/-- **Stull, Lemma 17 as printed is false**: the empty set satisfies
`dim_H ∅ = dim_P ∅` and has no optimal Hausdorff oracle. -/
theorem stull_lemma17_printed_false (n : ℕ) :
    ¬ ∀ E : Set (EuclideanSpace ℝ (Fin n)), dimH E = metricPackingDimension E →
      ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  intro h
  have heq : dimH (∅ : Set (EuclideanSpace ℝ (Fin n))) =
      metricPackingDimension (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [dimH_empty, metricPackingDimension_empty_eq_zero]
  obtain ⟨A, hA⟩ := h ∅ heq
  exact not_optimalHausdorffOracle_empty _ A hA

end Kolmogorov.PointToSet
