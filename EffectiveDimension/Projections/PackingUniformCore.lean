/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalPackingOracle
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingPointDimension
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Separated points and a uniform packing core

Two classical ingredients of the proof of Lemma 40 of D. M. Stull,
*Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2, §5.1).

* `exists_separated_finset_of_lt_upperBoxDimension`: if `s` is below the upper box
  dimension of `Z`, then at infinitely many dyadic scales `2⁻ᵏ` the set `Z` contains more
  than `2 ^ (s k)` points that are pairwise more than `2⁻ᵏ` apart. Upper box dimension is
  read through Mathlib's closed-ball external covering numbers
  (`packingEqModifiedUpperBox_coveringNumber`), and the points come from the comparison
  `coveringNumber ≤ packingNumber` (a maximal separated subset is a cover).
* `exists_uniform_packing_core`: a compact set `K` of packing dimension above `t` has a
  compact core `K'`, obtained by deleting the union of all rational balls `B` with
  `dimP (K ∩ B) ≤ t`, such that `dimP (K \ K') ≤ t`, `dimP K' = dimP K`, and every
  relative ball of `K'` has packing dimension, hence upper box dimension, above `t`.
-/

namespace Kolmogorov.PointToSet

open Filter Set
open scoped ENNReal NNReal Topology

section Separated

variable {X : Type*} [MetricSpace X]

/-- A covering-number bound `q k ≤ 2 ^ (t k)` bounds the projected logarithmic rate at
order `k` by `t`. -/
theorem toENNReal_pressureRate_le_of_le_two_rpow {q : ℕ → ℝ≥0∞} {t : ℝ≥0} {k : ℕ}
    (hk : k ≠ 0) (hq : q k ≤ ENNReal.ofReal (2 ^ ((t : ℝ) * k))) :
    (pressureRate q k).toENNReal ≤ t := by
  have hlog : ENNReal.log (q k) ≤ (((t : ℝ) * k * Real.log 2 : ℝ) : EReal) := by
    refine (ENNReal.log_le_log hq).trans_eq ?_
    rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos two_pos _), Real.log_rpow two_pos]
  have hrate : pressureRate q k ≤ ((t : ℝ) : EReal) := by
    rw [pressureRate, ite_eq_right hk, pressureLog]
    calc ENNReal.log (q k) * (((Real.log 2)⁻¹ : ℝ) : EReal) * (((k : ℝ)⁻¹ : ℝ) : EReal)
        ≤ (((t : ℝ) * k * Real.log 2 : ℝ) : EReal) * (((Real.log 2)⁻¹ : ℝ) : EReal) *
            (((k : ℝ)⁻¹ : ℝ) : EReal) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog ?_) ?_
          · exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
          · exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = ((t : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul]
          congr 1
          have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          have hn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          field_simp
  calc (pressureRate q k).toENNReal ≤ (((t : ℝ) : EReal)).toENNReal :=
        EReal.toENNReal_le_toENNReal hrate
    _ = t := by simp

/-- **Separated points below the upper box dimension.**
If `s < dim_B⁺ Z`, then for every `k₀` there is a scale `k ≥ k₀` and a finite set
`F ⊆ Z` of more than `2 ^ (s k)` points which are pairwise at distance more than
`dyadicRadius k = 2⁻ᵏ`. This is the counting step behind Stull, *Optimal Oracles for
Point-to-Set Principles*, arXiv:2101.11152v2, Lemma 40 (§5.1).

Upper box dimension is used in the form `packingEqModifiedUpperBox_coveringNumber`
(Mathlib's closed-ball external covering numbers at radii `2⁻ᵏ`); a covering number above
`2 ^ (s k)` forces a `2⁻ᵏ`-separated subset of the same size, because a maximal separated
subset is a cover (`Metric.coveringNumber_le_packingNumber`). -/
theorem exists_separated_finset_of_lt_upperBoxDimension {Z : Set X} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < upperBoxDimension Z) (k₀ : ℕ) :
    ∃ k ≥ k₀, ∃ F : Finset X, (F : Set X) ⊆ Z ∧ (2 : ℝ) ^ ((s : ℝ) * k) < F.card ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dyadicRadius k < dist x y := by
  rw [packingEqModifiedUpperBox_coveringNumber] at hs
  have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hs
  obtain ⟨k, hk, hlt⟩ := frequently_atTop.mp hfreq (max k₀ 1)
  have hk0 : k ≠ 0 := by omega
  set ε : ℝ≥0 := (dyadicRadius k).toNNReal with hε
  set a : ℝ := (2 : ℝ) ^ ((s : ℝ) * k)
  have ha0 : 0 ≤ a := Real.rpow_nonneg two_pos.le _
  have hcov : ENNReal.ofReal a < (Metric.externalCoveringNumber ε Z : ℝ≥0∞) := by
    by_contra h
    exact (not_le.mpr hlt) (toENNReal_pressureRate_le_of_le_two_rpow
      (q := fun k => (Metric.externalCoveringNumber (dyadicRadius k).toNNReal Z : ℝ≥0∞))
      hk0 (not_lt.mp h))
  have hpack : ENNReal.ofReal a < (Metric.packingNumber ε Z : ℝ≥0∞) :=
    hcov.trans_le (ENat.toENNReal_le.mpr ((Metric.externalCoveringNumber_le_coveringNumber ε Z).trans
      (Metric.coveringNumber_le_packingNumber ε Z)))
  have hfloor : ((⌊a⌋₊ : ℕ) : ℕ∞) < Metric.packingNumber ε Z := by
    by_contra h
    refine (not_le.mpr hpack) ((ENat.toENNReal_le.mpr (not_lt.mp h)).trans ?_)
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ha0)
  simp only [Metric.packingNumber, lt_iSup_iff] at hfloor
  obtain ⟨C, hCZ, hCsep, hC⟩ := hfloor
  obtain ⟨D, hDC, hD⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hC)
  have hDfin : D.Finite := Set.finite_of_encard_eq_coe (k := ⌊a⌋₊ + 1) (by simpa using hD)
  refine ⟨k, (le_max_left _ _).trans hk, hDfin.toFinset, by simpa using hDC.trans hCZ, ?_, ?_⟩
  · have hcard : (hDfin.toFinset.card : ℕ∞) = ((⌊a⌋₊ + 1 : ℕ) : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hDfin.coe_toFinset, hD]
      simp
    have hcard' : hDfin.toFinset.card = ⌊a⌋₊ + 1 := by exact_mod_cast hcard
    rw [hcard']
    exact_mod_cast Nat.lt_floor_add_one a
  · intro x hx y hy hxy
    have hsep := (hCsep.subset hDC) (by simpa using hx) (by simpa using hy) hxy
    change ENNReal.ofReal (dyadicRadius k) < edist x y at hsep
    rw [edist_dist] at hsep
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dyadicRadius_pos k).le).mp hsep

end Separated

section Core

variable {X : Type*} [MetricSpace X]

/-- Specified-radius packing dimension is at most upper box dimension (take the trivial
one-piece cover in the modified upper box dimension). -/
theorem metricPackingDimension_le_upperBoxDimension [TopologicalSpace.SeparableSpace X]
    (Z : Set X) : metricPackingDimension Z ≤ upperBoxDimension Z := by
  rw [packingEqModifiedUpperBox]
  unfold modifiedUpperBoxDimension
  refine iInf_le_of_le (fun _ : ℕ => Z) (iInf_le_of_le (fun z hz => mem_iUnion.mpr ⟨0, hz⟩) ?_)
  simp only [iSup_const, le_refl]

/-- The empty set has upper box dimension zero. -/
theorem upperBoxDimension_empty_eq_zero : upperBoxDimension (∅ : Set X) = 0 := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  have hq : (fun k => (Metric.externalCoveringNumber (dyadicRadius k).toNNReal (∅ : Set X) :
      ℝ≥0∞)) = fun _ : ℕ => (0 : ℝ≥0∞) := by
    funext k
    simp
  rw [hq]
  simp only [pressureRate_zero, EReal.toENNReal_bot, limsup_const]

/-- The empty set has packing dimension zero. -/
theorem metricPackingDimension_empty_eq_zero [TopologicalSpace.SeparableSpace X] :
    metricPackingDimension (∅ : Set X) = 0 :=
  le_antisymm ((metricPackingDimension_le_upperBoxDimension _).trans
    upperBoxDimension_empty_eq_zero.le) bot_le

/-- Finite stability of packing dimension (from the countable stability
`packingDimension_iUnion_eq_iSup`). -/
theorem metricPackingDimension_union_le (P : Presentation X) (A B : Set X) :
    metricPackingDimension (A ∪ B) ≤
      max (metricPackingDimension A) (metricPackingDimension B) := by
  have h := packingDimension_iUnion_eq_iSup P (fun n => if n = 0 then A else B)
  have hU : (⋃ n : ℕ, if n = 0 then A else B) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn
      · exact Or.inl hn
      · exact Or.inr hn
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rw [hU] at h
  rw [h]
  refine iSup_le fun n => ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The countable family of "rational" balls: centers in the ideal sequence of the
presentation, radii `2⁻ʲ`, indexed through `Nat.unpair`. -/
noncomputable def presentationBall (P : Presentation X) (m : ℕ) : Set X :=
  Metric.ball (P.ι m.unpair.1) (dyadicRadius m.unpair.2)

/-- Every ball around `x` contains a presentation ball that contains `x`. -/
theorem exists_presentationBall_subset (P : Presentation X) (x : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m, x ∈ presentationBall P m ∧ presentationBall P m ⊆ Metric.ball x ρ := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hρ) (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨i, hi⟩ := P.dense.exists_dist_lt x (dyadicRadius_pos j)
  refine ⟨Nat.pair i j, ?_, ?_⟩
  · simp only [presentationBall, Nat.unpair_pair]
    rw [Metric.mem_ball]
    exact hi
  · intro y hy
    simp only [presentationBall, Nat.unpair_pair, Metric.mem_ball] at hy ⊢
    have hj' : dyadicRadius j < ρ / 2 := hj
    calc dist y x ≤ dist y (P.ι i) + dist (P.ι i) x := dist_triangle _ _ _
      _ < dyadicRadius j + dyadicRadius j := by
          rw [dist_comm (P.ι i) x]
          exact add_lt_add hy hi
      _ < ρ := by linarith

/-- Stull's core: delete from `K` every presentation ball `B` with `dimP (K ∩ B) ≤ t`. -/
noncomputable def packingCore (P : Presentation X) (K : Set X) (t : ℝ) : Set X :=
  K \ ⋃ (m : ℕ) (_ : metricPackingDimension (K ∩ presentationBall P m) ≤ ENNReal.ofReal t),
    presentationBall P m

theorem packingCore_subset (P : Presentation X) (K : Set X) (t : ℝ) :
    packingCore P K t ⊆ K :=
  sdiff_subset

/-- The deleted part has packing dimension at most `t` (countable stability). -/
theorem metricPackingDimension_diff_packingCore_le (P : Presentation X) (K : Set X) (t : ℝ) :
    metricPackingDimension (K \ packingCore P K t) ≤ ENNReal.ofReal t := by
  have : TopologicalSpace.SeparableSpace X := P.dense.separableSpace'
  rw [packingCore, sdiff_sdiff_right_self, inter_iUnion,
    packingDimension_iUnion_eq_iSup P]
  refine iSup_le fun m => ?_
  by_cases hm : metricPackingDimension (K ∩ presentationBall P m) ≤ ENNReal.ofReal t
  · simp [hm]
  · simp [hm, metricPackingDimension_empty_eq_zero]

/-- Inside the core, any piece `S` with `dimP (K ∩ S) > t` keeps `dimP (K' ∩ S) > t`. -/
theorem lt_metricPackingDimension_packingCore_inter (P : Presentation X) {K : Set X} {t : ℝ}
    {S : Set X} (h : ENNReal.ofReal t < metricPackingDimension (K ∩ S)) :
    ENNReal.ofReal t < metricPackingDimension (packingCore P K t ∩ S) := by
  have hsub : K ∩ S ⊆ (packingCore P K t ∩ S) ∪ (K \ packingCore P K t) := by
    intro y hy
    by_cases hyc : y ∈ packingCore P K t
    · exact Or.inl ⟨hyc, hy.2⟩
    · exact Or.inr ⟨hy.1, hyc⟩
  have h2 := (packingRet_set_mono P hsub).trans (metricPackingDimension_union_le P _ _)
  by_contra hc
  exact (not_lt.mpr (max_le (not_lt.mp hc)
    (metricPackingDimension_diff_packingCore_le P K t))) (h.trans_le h2)

/-- **Uniform packing core** (Stull, *Optimal Oracles for Point-to-Set Principles*,
arXiv:2101.11152v2, proof of Lemma 40, §5.1).
Let `K` be compact with `t < dimP K`. Deleting from `K` all presentation balls `B` with
`dimP (K ∩ B) ≤ t` leaves a nonempty compact `K' ⊆ K` with `dimP (K \ K') ≤ t` and
`dimP K' = dimP K`, such that every relative ball `K' ∩ B(x, ρ)` with `x ∈ K'` has packing
dimension, and hence upper box dimension, strictly above `t`. -/
theorem exists_uniform_packing_core (P : Presentation X) {K : Set X} (hK : IsCompact K)
    {t : ℝ} (ht : ENNReal.ofReal t < metricPackingDimension K) :
    ∃ K' ⊆ K, IsCompact K' ∧ K'.Nonempty ∧
      metricPackingDimension (K \ K') ≤ ENNReal.ofReal t ∧
      metricPackingDimension K' = metricPackingDimension K ∧
      ∀ x ∈ K', ∀ ρ > 0,
        ENNReal.ofReal t < metricPackingDimension (K' ∩ Metric.ball x ρ) ∧
        ENNReal.ofReal t < upperBoxDimension (K' ∩ Metric.ball x ρ) := by
  have : TopologicalSpace.SeparableSpace X := P.dense.separableSpace'
  set K' := packingCore P K t
  have hdimK' : ENNReal.ofReal t < metricPackingDimension K' := by
    have h := lt_metricPackingDimension_packingCore_inter P (S := univ)
      (by rwa [inter_univ] : ENNReal.ofReal t < metricPackingDimension (K ∩ univ))
    rwa [inter_univ] at h
  refine ⟨K', packingCore_subset P K t, ?_, ?_, metricPackingDimension_diff_packingCore_le P K t,
    ?_, ?_⟩
  · refine hK.diff (isOpen_iUnion fun m => isOpen_iUnion fun _ => Metric.isOpen_ball)
  · rw [nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, metricPackingDimension_empty_eq_zero] at hdimK'
    exact not_lt_zero hdimK'
  · refine le_antisymm (packingRet_set_mono P (packingCore_subset P K t)) ?_
    have hsub : K ⊆ K' ∪ (K \ K') := fun y hy => by
      by_cases hyc : y ∈ K'
      · exact Or.inl hyc
      · exact Or.inr ⟨hy, hyc⟩
    have h2 := (packingRet_set_mono P hsub).trans (metricPackingDimension_union_le P _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact h3
    · exact absurd (h3.trans (metricPackingDimension_diff_packingCore_le P K t)) (not_le.mpr ht)
  · intro x hx ρ hρ
    obtain ⟨m, hxm, hmsub⟩ := exists_presentationBall_subset P x hρ
    have hbad : ENNReal.ofReal t < metricPackingDimension (K ∩ presentationBall P m) := by
      by_contra hc
      exact hx.2 (mem_iUnion₂.mpr ⟨m, not_lt.mp hc, hxm⟩)
    have h1 := lt_metricPackingDimension_packingCore_inter P hbad
    have h2 : ENNReal.ofReal t < metricPackingDimension (K' ∩ Metric.ball x ρ) :=
      h1.trans_le (packingRet_set_mono P (inter_subset_inter_right _ hmsub))
    exact ⟨h2, h2.trans_le (metricPackingDimension_le_upperBoxDimension _)⟩

/-- Euclidean form of `exists_uniform_packing_core`, used for Stull's Lemma 40
(arXiv:2101.11152v2, §5.1). -/
theorem exists_uniform_packing_core_euclidean {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {t : ℝ} (ht : ENNReal.ofReal t < metricPackingDimension K) :
    ∃ K' ⊆ K, IsCompact K' ∧ K'.Nonempty ∧
      metricPackingDimension (K \ K') ≤ ENNReal.ofReal t ∧
      metricPackingDimension K' = metricPackingDimension K ∧
      ∀ x ∈ K', ∀ ρ > 0,
        ENNReal.ofReal t < metricPackingDimension (K' ∩ Metric.ball x ρ) ∧
        ENNReal.ofReal t < upperBoxDimension (K' ∩ Metric.ball x ρ) :=
  exists_uniform_packing_core (euclideanPresentation n) hK ht

end Core

end Kolmogorov.PointToSet
