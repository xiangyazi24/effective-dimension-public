/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DeterminedCoverGame
import EffectiveDimension.Optimal.DeterminacyConsequence
import EffectiveDimension.Projections.StullOptimalHausdorffOracleLemmas15And17

/-! # Stull, *Optimal oracles for point-to-set principles*, Corollary 16

The hypothesis is determinacy of games on the integers, not the existence of
a dimension core. The latter follows by playing a cover game in one dyadic
address space at a time. The literal optimal-oracle definition excludes the
empty set, independently of determinacy.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory EuclideanDyadic
open scoped ENNReal NNReal

private theorem translated_null_iff {d : ℕ} (z : Fin d → ℤ) {q : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hqd : q ≤ d) (A : Set (Address d)) :
    dyadicWordCapacity q A = 0 ↔ Measure.hausdorffMeasure q (translated z '' A) = 0 := by
  let c := WithLp.toLp 2 (fun i : Fin d => (z i : ℝ))
  have hi : Isometry (fun x : EuclideanSpace ℝ (Fin d) => x + c) :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have he := hi.hausdorffMeasure_image (Or.inl hq.le) (coded '' A)
  rw [image_image] at he
  exact (dyadicWordCapacity_zero_iff hd hq hqd).trans (by rw [← he]; rfl)

/-- From integer-game determinacy, every strict subcritical dimension of an
arbitrary Euclidean set is exceeded on a compact subset (Stull, Corollary 16).
We use positive measure only at an intermediate, strictly subcritical exponent. -/
theorem exists_compact_dimH_gt_of_determinacy (hAD : IntegerGameDeterminacy)
    {d : ℕ} (hd : 0 < d) {E : Set (EuclideanSpace ℝ (Fin d))}
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < dimH E) :
    ∃ K ⊆ E, IsCompact K ∧ (t : ℝ≥0∞) < dimH K := by
  obtain ⟨q, htq, hqE⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have hq : 0 < (q : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp (bot_le.trans_lt htq)
  have hdim : dimH E ≤ (d : ℝ≥0∞) := by
    simpa [Real.dimH_univ_eq_finrank] using dimH_mono (subset_univ E)
  have hqd : (q : ℝ) ≤ d := by exact_mod_cast (hqE.trans_le hdim).le
  let P (z : Fin d → ℤ) := translated z ⁻¹' E
  have hPu : E = ⋃ z, translated z '' P z := by
    simp_rw [P, image_preimage_eq_inter_range]
    rw [← inter_iUnion, iUnion_range_translated, inter_univ]
  obtain ⟨z,hz⟩ : ∃ z : Fin d → ℤ, 0 < Measure.hausdorffMeasure (q : ℝ) (translated z '' P z) := by
    apply exists_measure_pos_of_not_measure_iUnion_null
    rw [← hPu, hausdorffMeasure_of_lt_dimH hqE]
    exact ENNReal.top_ne_zero
  have hp : 0 < dyadicWordCapacity (q : ℝ) (P z) :=
    pos_iff_ne_zero.mpr (fun h => hz.ne' ((translated_null_iff z hd hq hqd _).mp h))
  obtain ⟨g, hg, hsub, hpos⟩ := exists_positive_range_of_determinacy hAD hd hq.le hqd hp
  let F := translated z '' range g
  have hFE : F ⊆ E := image_subset_iff.mpr hsub
  have hF : AnalyticSet F := by
    rw [show F = range (translated z ∘ g) from (range_comp _ _).symm]
    exact analyticSet_range_of_polishSpace ((continuous_translated z).comp hg)
  have hFq : Measure.hausdorffMeasure (q : ℝ) F ≠ 0 :=
    fun h => hpos.ne' ((translated_null_iff z hd hq hqd _).mpr h)
  obtain ⟨K, hKF, hK, hKt⟩ := euclidean_exists_compact_dimH_gt_of_analytic hd hF
    (htq.trans_le (le_dimH_of_hausdorffMeasure_ne_zero hFq))
  exact ⟨K, hKF.trans hFE, hK, hKt⟩

/-- The Borel-core implication used in Stull's Corollary 16, proved *from*
determinacy. The core can be taken to be a countable union of compact sets. -/
theorem exists_borel_subset_dimH_eq_of_determinacy (hAD : IntegerGameDeterminacy)
    {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ F ⊆ E, MeasurableSet F ∧ dimH F = dimH E := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨E, Subset.rfl, (Set.toFinite E).isClosed.measurableSet, rfl⟩
  let I := {q : ℚ // ENNReal.ofReal (q : ℝ) < dimH E}
  have hex (i : I) : ∃ K ⊆ E, IsCompact K ∧ ENNReal.ofReal (i.val : ℝ) < dimH K :=
    exists_compact_dimH_gt_of_determinacy hAD hd (t := Real.toNNReal (i.val : ℝ)) i.property
  choose K hKE hK hdim using hex
  let F := ⋃ i, K i
  have hFE : F ⊆ E := iUnion_subset hKE
  refine ⟨F, hFE, MeasurableSet.iUnion (fun i => (hK i).isClosed.measurableSet),
    le_antisymm (dimH_mono hFE) ?_⟩
  by_contra! hlt
  have hreal := (ENNReal.toReal_lt_toReal (Real.dimH_ne_top F) (Real.dimH_ne_top E)).mpr hlt
  obtain ⟨q, hqF, hqE⟩ := exists_rat_btwn hreal
  have hq : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hqF
  have h₁ : dimH F < ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_toReal (Real.dimH_ne_top F)]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr hqF
  have h₂ : ENNReal.ofReal (q : ℝ) < dimH E :=
    (ENNReal.ofReal_lt_iff_lt_toReal hq.le (Real.dimH_ne_top E)).mpr hqE
  let i : I := ⟨q, h₂⟩
  exact (not_lt_of_ge (dimH_mono (subset_iUnion K i))) (h₁.trans (hdim i))

/-- Stull, Corollary 16 with its necessary nonempty-set convention, under
exactly the printed game-theoretic hypothesis, in every ambient dimension. -/
theorem stull_corollary16 (hAD : IntegerGameDeterminacy) {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty) :
    ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, optimalHausdorffOracle_fin_zero E hne ∅⟩
  obtain ⟨F, hFE, hF, heq⟩ := exists_borel_subset_dimH_eq_of_determinacy hAD E
  exact exists_optimalHausdorffOracle_of_analytic_subset_sameDimension n hn E hne
    ⟨F, hFE, hF.analyticSet, heq⟩

/-- Stull, Corollary 16, literal “every set” conclusion: even with AD among
the hypotheses it fails at the empty set, by the point-witness clause. -/
theorem stull_corollary16_empty_obstruction (_hAD : IntegerGameDeterminacy) (n : ℕ) :
    ¬ ∀ E : Set (EuclideanSpace ℝ (Fin n)),
      ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  intro h
  obtain ⟨A,hA⟩ := h ∅
  exact no_optimalHausdorffOracle_empty_euclidean n A hA

end Kolmogorov.PointToSet
