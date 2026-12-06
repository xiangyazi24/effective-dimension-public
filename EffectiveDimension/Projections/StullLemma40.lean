/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CofinalPackingMeasures
import EffectiveDimension.Projections.FrequentSmallCells
import EffectiveDimension.Projections.PackingUniformCore
import EffectiveDimension.Projections.PackingTreeMeasure
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Projections.AnalyticPackingCompact

/-!
# Stull, Lemma 40: optimal packing oracles for compact, σ-compact and analytic sets

Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2), §5.1, Lemma 40:
every analytic set `E ⊆ ℝⁿ` has an optimal packing oracle (nonempty `E`, Definition 32).

* Compact sets: unconditional (`exists_optimalPackingOracle_of_isCompact`). For each
  `q < dimP K` a uniform compact core (`exists_uniform_packing_core_euclidean`), many separated
  points in every relative ball (`exists_separated_finset_of_lt_upperBoxDimension`), a tree
  measure with frequently small balls (`exists_treeMeasure_of_packingSplit`), and the
  Kraft/Borel–Cantelli bound (`ae_upperPointDimension_ge_of_frequently_smallCell`) give a
  measure carried by `K` whose typical points have upper point dimension above `q` relative
  to every oracle; the countable mixture then gives the optimal oracle.
* σ-compact sets (in particular closed sets and `F_σ` sets): unconditional.
* Analytic sets: unconditional (`exists_optimalPackingOracle_of_analyticSet`), hence also all
  Borel sets (`exists_optimalPackingOracle_of_measurableSet`). The printed proof uses the
  Joyce–Preiss theorem (analytic sets of positive packing measure contain compact sets of
  positive finite packing measure). Only its dimension form is needed, the inner-approximation
  property `PackingInnerCompact E` (compact subsets of packing dimension arbitrarily close to
  that of `E`); it is proved for analytic sets by a Suslin tree argument in
  `EffectiveDimension.Projections.AnalyticPackingCompact`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric Set EuclideanFrostmanDyadic
open scoped ENNReal NNReal Topology

noncomputable section

variable {n : ℕ}

/-- A finite measure on Euclidean space: the mass of the level-`r` dyadic cell of a point
is a measurable function of the point. -/
theorem measurable_cellMass (ν : Measure (EuclideanSpace ℝ (Fin n))) (r : ℕ) :
    Measurable fun y : EuclideanSpace ℝ (Fin n) => ν (cell r (label r y)) := by
  have hl : Measurable (label (d := n) r) :=
    measurable_to_countable' fun a => measurableSet_cell r a
  exact (measurable_of_countable (fun a : Index n => ν (cell r a))).comp hl

/-- Points of a level-`r` cell are within `(n+1)·side r` of each other. -/
theorem dist_le_of_mem_cell_label {r : ℕ} {y z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ cell r (label r y)) : dist y z ≤ ((n : ℝ) + 1) * side r := by
  have hy : y ∈ cell r (label r y) := rfl
  have h := (Metric.edist_le_ediam_of_mem hy hz).trans (ediam_cell_le r (label r y))
  rw [edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [side_pos r])).mp h

/-- A small ball bound at radius `R` gives a small cell bound at the first level whose cells
fit in the ball. -/
theorem exists_cell_of_ball_bound (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R) (hR1 : R ≤ 1)
    (hball : ν (ball y R) ≤ ENNReal.ofReal ((2 : ℝ) ^ s * R ^ s)) :
    ∃ r : ℕ, ((n : ℝ) + 1) * side r < R ∧
      ν (cell r (label r y)) ≤
        ENNReal.ofReal ((4 * ((n : ℝ) + 1)) ^ s * side r ^ s) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hex : ∃ r : ℕ, ((n : ℝ) + 1) * side r < R := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos hR hn) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨r, ?_⟩
    have : side r < R / ((n : ℝ) + 1) := hr
    rwa [lt_div_iff₀ hn, mul_comm] at this
  classical
  let r := Nat.find hex
  have hr : ((n : ℝ) + 1) * side r < R := Nat.find_spec hex
  refine ⟨r, hr, ?_⟩
  -- the previous level does not fit, so `R ≤ 2 (n+1) side r`
  have hRle : R ≤ 2 * ((n : ℝ) + 1) * side r := by
    by_cases h0 : r = 0
    · have : side r = 1 := by rw [h0]; simp [side]
      rw [this]; nlinarith
    · have hmin := Nat.find_min hex (show r - 1 < r by omega)
      push Not at hmin
      have hs : side r = side (r - 1) / 2 := by
        conv_lhs => rw [show r = r - 1 + 1 by omega]
        exact side_succ (r - 1)
      rw [hs]; linarith
  have hsub : cell r (label r y) ⊆ ball y R := by
    intro z hz
    rw [mem_ball, dist_comm]
    exact (dist_le_of_mem_cell_label hz).trans_lt hr
  refine (measure_mono hsub).trans (hball.trans (ENNReal.ofReal_le_ofReal ?_))
  have hsr := side_pos r
  calc (2 : ℝ) ^ s * R ^ s ≤ 2 ^ s * (2 * ((n : ℝ) + 1) * side r) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRle hs) (by positivity)
    _ = (4 * ((n : ℝ) + 1)) ^ s * side r ^ s := by
        rw [Real.mul_rpow (by positivity) hsr.le, ← mul_assoc,
          ← Real.mul_rpow (by norm_num) (by positivity)]
        ring_nf

/-- A compact set of packing dimension above a positive real `t` carries a probability measure
whose typical points have upper point dimension at least `t` relative to every oracle. -/
theorem exists_measure_upperPointDimension_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {t : ℝ} (ht : 0 < t)
    (htK : ENNReal.ofReal t < metricPackingDimension K) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂ν,
        ENNReal.ofReal t ≤ (staticPointDimensions (euclideanPresentation n) J y).2 := by
  obtain ⟨K', hK'K, hK'c, hK'ne, -, -, hcore⟩ := exists_uniform_packing_core_euclidean hK htK
  -- the splitting property of the core at exponent `t`
  have hsplit : PackingSplit K' t := by
    intro x hx ρ hρ
    have hbox := (hcore x hx (ρ / 2) (by positivity)).2
    have hbox' : ((Real.toNNReal t : ℝ≥0) : ℝ≥0∞) < upperBoxDimension (K' ∩ ball x (ρ / 2)) := by
      simpa [ENNReal.ofReal] using hbox
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨k, hk, F, hFZ, hcard, hsep⟩ :=
      exists_separated_finset_of_lt_upperBoxDimension hbox' k₀
    have hdk : dyadicRadius k ≤ dyadicRadius k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hdpos : 0 < dyadicRadius k := by unfold dyadicRadius; positivity
    have hFne : F.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < F.card := lt_of_le_of_lt (by positivity) hcard
      exact_mod_cast this
    refine ⟨dyadicRadius k / 4, F, by positivity, ?_, hFne, ?_, ?_, ?_⟩
    · have : dyadicRadius k₀ < ρ := hk₀
      linarith
    · intro f hf
      obtain ⟨h1, h2⟩ := hFZ hf
      exact ⟨h1, h2⟩
    · intro f hf g hg hfg
      have := hsep f hf g hg hfg
      linarith
    · have htr : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
      rw [htr] at hcard
      have h4 : 4 * (dyadicRadius k / 4) = (2 : ℝ) ^ (-(k : ℝ)) := by
        unfold dyadicRadius
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
        ring
      rw [h4, ← Real.rpow_mul (by norm_num)]
      have hp : 0 < (2 : ℝ) ^ (-(k : ℝ) * t) := by positivity
      have : (2 : ℝ) ^ (t * k) * (2 : ℝ) ^ (-(k : ℝ) * t) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; ring_nf; simp
      nlinarith
  obtain ⟨φ, hφm, hφK, hφball⟩ :=
    exists_treeMeasure_of_packingSplit hK'c.isClosed hK'ne hsplit
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := μ.map φ
  have hμ1 : μ univ = 1 := by simp [μ]
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.map_apply hφm MeasurableSet.univ, preimage_univ, hμ1]
  refine ⟨ν, inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hφm hK.isClosed.measurableSet.compl]
    have : φ ⁻¹' Kᶜ = ∅ := by
      ext u; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact hK'K (hφK u)
    rw [this, measure_empty]
  · -- frequently small cells, for every point of the image of `[0,1)`
    let C : ℝ := (4 * ((n : ℝ) + 1)) ^ t
    let G : Set (EuclideanSpace ℝ (Fin n)) := {y | ∃ᶠ r : ℕ in atTop,
      ν (cell r (label r y)) ≤ ENNReal.ofReal (C * side r ^ t)}
    have hGm : MeasurableSet G := by
      have hG : G = ⋂ N : ℕ, ⋃ r : ℕ, ⋃ (_ : N ≤ r),
          {y | ν (cell r (label r y)) ≤ ENNReal.ofReal (C * side r ^ t)} := by
        ext y; simp only [G, mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion,
          exists_prop]
      rw [hG]
      exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun r =>
        MeasurableSet.iUnion fun _ =>
          measurableSet_le (measurable_cellMass ν r) measurable_const
    have hgood : ∀ u ∈ Ico (0 : ℝ) 1, φ u ∈ G := by
      intro u hu
      rw [mem_ofPred_eq, frequently_atTop]
      intro N
      obtain ⟨R, hR, hRN, hmass⟩ := hφball u hu (side N) (side_pos N)
      have hR1 : R ≤ 1 := hRN.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hball : ν (ball (φ u) R) ≤ ENNReal.ofReal ((2 : ℝ) ^ t * R ^ t) := by
        rw [Measure.map_apply hφm measurableSet_ball]; exact hmass
      obtain ⟨r, hrR, hcell⟩ := exists_cell_of_ball_bound ν (φ u) ht.le hR hR1 hball
      refine ⟨r, ?_, hcell⟩
      by_contra hlt
      push Not at hlt
      have h1 : side N ≤ side r := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith [side_pos r]
    have hae : ∀ᵐ y ∂ν, y ∈ G := by
      rw [ae_iff]
      change ν Gᶜ = 0
      rw [Measure.map_apply hφm hGm.compl, Measure.restrict_apply (hφm hGm.compl)]
      have : φ ⁻¹' Gᶜ ∩ Ico (0 : ℝ) 1 = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and]
        exact fun hG hu => hG (hgood u hu)
      rw [this, measure_empty]
    intro J
    have := ae_upperPointDimension_ge_of_frequently_smallCell ν (Real.toNNReal t) C
      (by
        filter_upwards [hae] with y hy
        have htr : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
        have hy' : ∃ᶠ r : ℕ in atTop,
            ν (cell r (label r y)) ≤ ENNReal.ofReal (C * side r ^ t) := hy
        simpa only [htr] using hy') J
    filter_upwards [this] with y hy
    simpa [ENNReal.ofReal] using hy

/-- Inner approximation of packing dimension by compact subsets. Holds for analytic sets
(`packingInnerCompact_of_analyticSet`); the dimension form of the Joyce–Preiss theorem, which
Stull cites for Lemma 40. -/
def PackingInnerCompact (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ t : ℝ, 0 < t → ENNReal.ofReal t < metricPackingDimension E →
    ∃ K ⊆ E, IsCompact K ∧ ENNReal.ofReal t < metricPackingDimension K

/-- Inner compact approximation gives cofinal upper point-dimension measures. -/
theorem hasCofinalUpperPointDimensionMeasures_of_innerCompact
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : PackingInnerCompact E) :
    HasCofinalUpperPointDimensionMeasures (euclideanPresentation n) E := by
  intro q hq hqE
  obtain ⟨K, hKE, hKc, hqK⟩ := hE q hq hqE
  obtain ⟨ν, hν, hνK, hdim⟩ := exists_measure_upperPointDimension_of_isCompact hKc hq hqK
  refine ⟨ν, inferInstance, IsProbabilityMeasure.ne_zero ν, ?_, hdim⟩
  exact measure_mono_null (compl_subset_compl.mpr hKE) hνK

/-- Euclidean packing dimension is finite: it is at most the ambient dimension. -/
theorem metricPackingDimension_ne_top_euclidean (E : Set (EuclideanSpace ℝ (Fin n))) :
    metricPackingDimension E ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ?_
  calc metricPackingDimension E ≤
        ⨆ z ∈ E, (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) z).2 :=
      packingLeSupPointDimension (euclideanPresentation n) E ∅
    _ ≤ (n : ℝ≥0∞) := iSup₂_le fun z _ => euclidean_upper_relative_dimension_le_ambient n ∅ z

/-- Stull, Lemma 40, conditional form: a nonempty Euclidean set of finite packing dimension
with compact inner approximations of its packing dimension has an optimal packing oracle. -/
theorem exists_optimalPackingOracle_of_innerCompact
    {E : Set (EuclideanSpace ℝ (Fin n))} (hne : E.Nonempty) (hE : PackingInnerCompact E) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A :=
  exists_optimalPackingOracle_euclidean_of_cofinalMeasures n E hne
    (metricPackingDimension_ne_top_euclidean E)
    (hasCofinalUpperPointDimensionMeasures_of_innerCompact hE)

/-- σ-compact sets have compact inner approximations of their packing dimension. -/
theorem packingInnerCompact_of_sigmaCompact {E : Set (EuclideanSpace ℝ (Fin n))}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hK : ∀ i, IsCompact (K i))
    (hE : E = ⋃ i, K i) : PackingInnerCompact E := by
  intro t _ htE
  rw [hE, packingDimension_iUnion_eq_iSup (euclideanPresentation n)] at htE
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp htE
  exact ⟨K i, hE ▸ subset_iUnion K i, hK i, hi⟩

/-- A set containing a σ-compact subset of the same packing dimension has compact inner
approximations. This is the form of Stull's Theorem 1(4) (an analytic set contains an `F_σ`
set of equal packing dimension; in `ℝⁿ` closed sets are σ-compact). -/
theorem packingInnerCompact_of_sigmaCompact_core {E : Set (EuclideanSpace ℝ (Fin n))}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hK : ∀ i, IsCompact (K i))
    (hKE : (⋃ i, K i) ⊆ E) (hdim : metricPackingDimension (⋃ i, K i) = metricPackingDimension E) :
    PackingInnerCompact E := by
  intro t ht htE
  obtain ⟨L, hLsub, hLc, hL⟩ :=
    packingInnerCompact_of_sigmaCompact K hK rfl t ht (hdim ▸ htE)
  exact ⟨L, hLsub.trans hKE, hLc, hL⟩

/-- Stull, Lemma 40, from a full-dimensional σ-compact core (Stull's Theorem 1(4) supplies
one for every analytic set). -/
theorem exists_optimalPackingOracle_of_sigmaCompact_core
    {E : Set (EuclideanSpace ℝ (Fin n))} (hne : E.Nonempty)
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hK : ∀ i, IsCompact (K i))
    (hKE : (⋃ i, K i) ⊆ E) (hdim : metricPackingDimension (⋃ i, K i) = metricPackingDimension E) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A :=
  exists_optimalPackingOracle_of_innerCompact hne
    (packingInnerCompact_of_sigmaCompact_core K hK hKE hdim)

/-- Stull, Lemma 40, for compact sets (unconditional). -/
theorem exists_optimalPackingOracle_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) K A :=
  exists_optimalPackingOracle_of_innerCompact hne fun _ _ ht => ⟨K, le_rfl, hK, ht⟩

/-- Stull, Lemma 40, for σ-compact sets (unconditional): countable unions of compact sets,
in particular closed sets and `F_σ` sets. -/
theorem exists_optimalPackingOracle_of_sigmaCompact
    {E : Set (EuclideanSpace ℝ (Fin n))} (K : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ i, IsCompact (K i)) (hE : E = ⋃ i, K i) (hne : E.Nonempty) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A :=
  exists_optimalPackingOracle_of_innerCompact hne
    (packingInnerCompact_of_sigmaCompact K hK hE)

/-- Analytic sets have the inner compact approximation property (dimension form of
Joyce–Preiss). -/
theorem packingInnerCompact_of_analyticSet {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : MeasureTheory.AnalyticSet E) : PackingInnerCompact E := fun _ _ ht =>
  exists_isCompact_subset_lt_packing_of_analyticSet (euclideanPresentation n) hE ht

/-- **Stull, Lemma 40** (unconditional): every nonempty analytic set in `ℝⁿ` has an optimal
packing oracle. -/
theorem exists_optimalPackingOracle_of_analyticSet {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : MeasureTheory.AnalyticSet E) (hne : E.Nonempty) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A :=
  exists_optimalPackingOracle_of_innerCompact hne (packingInnerCompact_of_analyticSet hE)

/-- Stull, Lemma 40, for Borel sets. -/
theorem exists_optimalPackingOracle_of_measurableSet {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : MeasurableSet E) (hne : E.Nonempty) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A :=
  exists_optimalPackingOracle_of_analyticSet hE.analyticSet hne

end

end Kolmogorov.PointToSet
