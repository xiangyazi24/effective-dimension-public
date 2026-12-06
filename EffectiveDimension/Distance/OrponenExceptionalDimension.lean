/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialBadCentre
import EffectiveDimension.Distance.RadialArcLengthFinite
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The exceptional-set argument from a separated radial a.e. theorem.
Compact Frostman existence and Borel dimension inner approximation are stated
as separate dependencies; the former alone does not give the latter. -/

namespace Kolmogorov.PointToSet

open Set Filter MeasureTheory
open scoped ENNReal NNReal

/-- Compact inner approximation of Hausdorff dimension on Borel subsets
of the plane, in the strict form needed by the Frostman extraction. -/
def BorelDimCompactApproximation : Prop :=
  ∀ B : Set PlanePoint, MeasurableSet B →
    ∀ u : ℝ≥0, (u : ℝ≥0∞) < dimH B →
      ∃ K : Set PlanePoint, K ⊆ B ∧ IsCompact K ∧ (u : ℝ≥0∞) < dimH K

/-- The a.e. input used in dimension extraction at energy exponent s. -/
def RadialSeparatedFrostmanTest (μ : Measure PlanePoint) (s : ℝ) : Prop :=
  ∀ (ν : Measure PlanePoint) [IsFiniteMeasure ν] (u : ℝ≥0) (C : ℝ),
    2 - s < (u : ℝ) → FrostmanBallBound ν u C →
      ∀ δ : ℝ, 0 < δ →
        (∀ᵐ x ∂ν, ∀ᵐ y ∂μ, 2 * δ ≤ ‖y - x‖) →
          ∀ᵐ x ∂ν, radialPushforward μ x ≪ planarArcLength

theorem radial_separation_of_compact_subset_support_compl
    (μ ν : Measure PlanePoint) {K : Set PlanePoint}
    (hK : IsCompact K) (hKs : K ⊆ μ.supportᶜ) (hν : ν Kᶜ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ᵐ x ∂ν, ∀ᵐ y ∂μ, 2 * δ ≤ ‖y - x‖) := by
  have hdis : Disjoint K μ.support := disjoint_left.mpr fun x hx hy => hKs hx hy
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist hK μ.isClosed_support hdis
  have ha : ∀ᵐ x ∂ν, x ∈ K := by
    exact (ae_iff.mpr hν)
  have hb : ∀ᵐ y ∂μ, y ∈ μ.support := by
    exact (ae_iff.mpr Measure.measure_compl_support)
  refine ⟨(r : ℝ) / 2, by positivity, ?_⟩
  filter_upwards [ha] with x hx
  filter_upwards [hb] with y hy
  have hxy := hdist x hx y hy
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy
  have hrs : (r : ℝ) < dist x y :=
    lt_of_not_ge fun hn => (not_le_of_gt hxy) (ENNReal.ofReal_le_ofReal hn)
  rw [dist_comm, dist_eq_norm] at hrs
  linarith

theorem dimH_radialBadCentre_le_of_compact_approx
    (hApprox : BorelDimCompactApproximation) (hFrostman : FrostmanLemma)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (s : ℝ) (hCore : RadialSeparatedFrostmanTest μ s) :
    dimH (radialBadCentre μ planarArcLength) ≤ ENNReal.ofReal (2 - s) := by
  by_contra! hdim
  obtain ⟨u, hlow, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hupos : 0 < u := ENNReal.coe_pos.mp (bot_le.trans_lt hlow)
  have hlow' : 2 - s < (u : ℝ) := by
    by_contra! h
    exact (not_le_of_gt hlow) (by simpa using ENNReal.ofReal_le_ofReal h)
  obtain ⟨K, hKB, hK, hKdim⟩ := hApprox _ (measurableSet_radialBadCentre _ _) u hu
  obtain ⟨w⟩ := hFrostman K hK u hupos hKdim
  let _ : IsFiniteMeasure w.measure := w.finite
  have hKs : K ⊆ μ.supportᶜ := fun x hx => (hKB hx).1
  obtain ⟨δ, hδ, hsep⟩ := radial_separation_of_compact_subset_support_compl
    μ w.measure hK hKs w.supported
  have hgood := hCore w.measure u w.constant hlow' w.growth δ hδ hsep
  have hmem : ∀ᵐ x ∂w.measure, x ∈ K := ae_iff.mpr w.supported
  have hfalse : ∀ᵐ x ∂w.measure, False := by
    filter_upwards [hmem, hgood] with x hx hg
    exact (hKB hx).2 hg
  exact w.nonzero (Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hfalse))

theorem radialBadCentre_dimH_le_of_all_exponents
    (hApprox : BorelDimCompactApproximation) (hFrostman : FrostmanLemma)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] (t : ℝ)
    (ht₁ : 1 < t) (_ht₂ : t ≤ 2)
    (hCore : ∀ s : ℝ, 1 < s → s < t → RadialSeparatedFrostmanTest μ s) :
    dimH (radialBadCentre μ planarArcLength) ≤ ENNReal.ofReal (2 - t) := by
  by_contra! h
  obtain ⟨u, hlow, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hlow' : 2 - t < (u : ℝ) := by
    by_contra! H
    exact (not_le_of_gt hlow) (by simpa using ENNReal.ofReal_le_ofReal H)
  have hm : max 1 (2 - (u : ℝ)) < t := max_lt ht₁ (by linarith)
  let s := (max 1 (2 - (u : ℝ)) + t) / 2
  have hs₁ : 1 < s := by dsimp [s]; linarith [le_max_left (1 : ℝ) (2 - (u : ℝ))]
  have hst : s < t := by dsimp [s]; linarith
  have hsu : 2 - s ≤ (u : ℝ) := by
    dsimp [s]
    linarith [le_max_right (1 : ℝ) (2 - (u : ℝ))]
  have hs := dimH_radialBadCentre_le_of_compact_approx hApprox hFrostman μ
    s (hCore s hs₁ hst)
  exact (not_lt_of_ge (hs.trans (by simpa using ENNReal.ofReal_le_ofReal hsu))) hu

theorem exists_radial_exceptional_of_separated_tests
    (hApprox : BorelDimCompactApproximation) (hFrostman : FrostmanLemma)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] (t : ℝ)
    (ht₁ : 1 < t) (ht₂ : t ≤ 2)
    (hCore : ∀ s : ℝ, 1 < s → s < t → RadialSeparatedFrostmanTest μ s) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - t) ∧
      ∀ x ∉ B ∪ μ.support, radialPushforward μ x ≪ planarArcLength := by
  exact ⟨radialBadCentre μ planarArcLength, measurableSet_radialBadCentre _ _,
    radialBadCentre_dimH_le_of_all_exponents hApprox hFrostman μ t ht₁ ht₂ hCore,
    fun _ => radial_ac_of_not_mem_badCentre_or_support _ _⟩

end Kolmogorov.PointToSet

