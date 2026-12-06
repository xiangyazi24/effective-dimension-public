/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanDyadicHausdorffNull
import EffectiveDimension.Distance.EuclideanFrostmanExistence
import EffectiveDimension.Projections.CofinalHausdorffMeasures
import EffectiveDimension.Projections.AnalyticProjectionCofinalPieces
import EffectiveDimension.Projections.OptimalOracleCofinalMeasures

/-! # Generic analytic compact extraction and Marstrand–Mattila -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

private theorem dyadicAddress_polish (d : ℕ) : PolishSpace (EuclideanDyadic.Address d) := by
  let f : EuclideanDyadic.Address d → (ℕ → ℕ) := fun x j => Encodable.encode (x j)
  have hc : Continuous f := by
    apply continuous_pi
    intro j
    have hdig : Continuous (Encodable.encode : (Fin d → Fin 2) → ℕ) :=
      continuous_of_discreteTopology
    exact hdig.comp (continuous_apply j)
  have hi : Function.Injective f := by
    intro x y h
    funext j
    exact Encodable.encode_injective (congrFun h j)
  exact (hc.isClosedEmbedding hi).polishSpace

private theorem dyadicTranslated_hausdorff {d : ℕ}
    (z : Fin d → ℤ) (t : ℝ) (ht : 0 ≤ t) (A : Set (EuclideanDyadic.Address d)) :
    Measure.hausdorffMeasure t (EuclideanDyadic.translated z '' A) =
        Measure.hausdorffMeasure t (EuclideanDyadic.coded '' A) := by
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (z i : ℝ))
  have hi : Isometry (fun x : EuclideanSpace ℝ (Fin d) => x + c) :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have h := hi.hausdorffMeasure_image (Or.inl ht) (EuclideanDyadic.coded '' A)
  rwa [image_image] at h

/-- An analytic Euclidean set with positive Hausdorff measure at a positive
exponent contains a compact subset with positive measure at that exponent.
The dyadic Choquet argument works in every finite positive dimension. -/
theorem euclidean_exists_compact_hausdorff_pos_of_analytic
    {d : ℕ} (hd : 0 < d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : AnalyticSet E) {t : ℝ} (ht : 0 < t) (htd : t ≤ (d : ℝ))
    (hpos : 0 < Measure.hausdorffMeasure t E) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), K ⊆ E ∧ IsCompact K ∧
      0 < Measure.hausdorffMeasure t K := by
  let _ : PolishSpace (EuclideanDyadic.Address d) := dyadicAddress_polish d
  let P (z : Fin d → ℤ) := EuclideanDyadic.translated z ⁻¹' E
  have hPu : E = ⋃ z, EuclideanDyadic.translated z '' P z := by
    simp_rw [P, image_preimage_eq_inter_range]
    rw [← inter_iUnion, EuclideanDyadic.iUnion_range_translated, inter_univ]
  have hpos' : ∃ z : Fin d → ℤ, 0 < Measure.hausdorffMeasure t (EuclideanDyadic.translated z '' P z) := by
    apply exists_measure_pos_of_not_measure_iUnion_null
    rw [← hPu]
    exact hpos.ne'
  obtain ⟨z,hz⟩ := hpos'
  have hA : AnalyticSet (P z) := hE.preimage (EuclideanDyadic.continuous_translated z)
  let c := EuclideanDyadic.dyadicWordCapacity (d := d) t
  have hc : IsChoquetCapacity c := EuclideanDyadic.dyadicWordCapacity_isChoquet hd ht.le htd
  have hzero (A : Set (EuclideanDyadic.Address d)) :
      c A = 0 ↔ Measure.hausdorffMeasure t (EuclideanDyadic.translated z '' A) = 0 := by
    rw [dyadicTranslated_hausdorff z t ht.le A]
    exact EuclideanDyadic.dyadicWordCapacity_zero_iff hd ht htd
  have hcp : 0 < c (P z) := pos_iff_ne_zero.mpr (fun h => hz.ne' ((hzero _).mp h))
  rw [hA.cap_eq_iSup_isCompact hc] at hcp
  simp only [lt_iSup_iff, exists_prop] at hcp
  obtain ⟨L,hL,hLP,hLc⟩ := hcp
  exact ⟨EuclideanDyadic.translated z '' L, image_subset_iff.mpr hLP,
    hL.image (EuclideanDyadic.continuous_translated z),
    pos_iff_ne_zero.mpr (fun h => hLc.ne' ((hzero _).mpr h))⟩

/-- Each strict subcritical Hausdorff dimension threshold of an analytic
Euclidean set is exceeded by a compact subset. -/
theorem euclidean_exists_compact_dimH_gt_of_analytic
    {d : ℕ} (hd : 0 < d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : AnalyticSet E) {t : ℝ≥0} (htE : (t : ℝ≥0∞) < dimH E) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), K ⊆ E ∧ IsCompact K ∧ (t : ℝ≥0∞) < dimH K := by
  obtain ⟨v, htv, hvE⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp htE
  have hv₀ : 0 < (v : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp (bot_le.trans_lt htv)
  have hdim : dimH E ≤ (d : ℝ≥0∞) := by
    have hm := dimH_mono (subset_univ E)
    simpa [Real.dimH_univ_eq_finrank] using hm
  have hv₂ : (v : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hvE.trans_le hdim).le
  obtain ⟨K,hKE,hK,hKv⟩ :=
    euclidean_exists_compact_hausdorff_pos_of_analytic hd hE hv₀ hv₂
      (by rw [hausdorffMeasure_of_lt_dimH hvE]; exact ENNReal.zero_lt_top)
  exact ⟨K,hKE,hK,htv.trans_le (le_dimH_of_hausdorffMeasure_ne_zero hKv.ne')⟩

/-- Every analytic set in a finite positive Euclidean dimension has
cofinal point-dimension measures. The measures are assembled from compact
Frostman cores and are chosen independently of each oracle. -/
theorem euclideanAnalytic_hasCofinalPointDimensionMeasures
    {d : ℕ} (hd : 0 < d) (E : Set (EuclideanSpace ℝ (Fin d))) (hE : AnalyticSet E) :
    HasCofinalPointDimensionMeasures (euclideanPresentation d) E := by
  intro q hq hqE
  let t : ℝ≥0 := Real.toNNReal (q : ℝ)
  have htr : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.le
  have ht : 0 < t := by exact_mod_cast (htr.symm ▸ hq)
  have htE : (t : ℝ≥0∞) < dimH E := hqE
  obtain ⟨K,hKE,hK,hKt⟩ := euclidean_exists_compact_dimH_gt_of_analytic hd hE htE
  obtain ⟨μ,hμ,hμK,C,hF⟩ := euclideanFrostmanLemma hK ht hKt
  let : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  have hμnz : μ ≠ 0 := by intro hz; simp [hz] at hμ
  refine ⟨μ,inferInstance,hμnz,measure_mono_null (compl_subset_compl.mpr hKE) hμK,?_⟩
  intro J
  change ∀ᵐ y ∂μ, (t : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation d) J y).1
  refine ae_pointDimension_ge_of_hausdorffNull (euclideanPresentation d) μ t ?_ J
  intro Z hZ
  exact hF.measure_zero_of_dimH_lt hZ

/-- Lutz–Stull, Theorem 1.1: the scalar Marstrand–Mattila projection theorem
for analytic sets, in all finite Euclidean dimensions. -/
theorem lutzStullTheorem11 (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) (hE : AnalyticSet E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (Metric.sphere 0 1), dimH (lutzStullProjection e '' E) = min (dimH E) 1 := by
  rcases d with _ | d
  · exact lutzStull_projection_dimH_ae_of_ambient_le_one 0 (by decide) E
  rcases d with _ | d
  · exact lutzStull_projection_dimH_ae_of_ambient_le_one 1 (by decide) E
  revert E
  rw [show d + 1 + 1 = 2 + d by omega]
  intro E hE
  rw [show 2 + d - 1 = d + 1 by omega]
  exact
    projectionDimH_ae_of_cofinalMeasures d E
      (euclideanAnalytic_hasCofinalPointDimensionMeasures (by omega) E hE)

/-- Every nonempty analytic subset of a positive-dimensional finite
Euclidean space has an optimal Hausdorff oracle. Compact Frostman cores
supply the cofinal point-dimension measures and one oracle serves every
auxiliary oracle. Stull (2021), Lemma 15 and Corollary 14. -/
theorem exists_optimalHausdorffOracle_of_analytic_euclidean
    {n : ℕ} (hn : 0 < n) (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : AnalyticSet E) (hne : E.Nonempty) :
    ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A :=
  exists_optimalHausdorffOracle_euclidean_of_cofinalMeasures n E hne
    (euclideanAnalytic_hasCofinalPointDimensionMeasures hn E hE)

end Kolmogorov.PointToSet
