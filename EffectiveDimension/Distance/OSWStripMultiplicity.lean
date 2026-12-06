/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripWeights

/-! # Charging overlap to the target section mass -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {ι α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

open Classical in
/-- For any chosen subcollection of strips, a target set covering all their
sections only pays its mass times the pointwise overlap bound. This is useful
both for an interval of slopes and for the entire strip law. -/
theorem sum_stripSectionWeight_le_of_overlap
    (ν : Measure β) (E : ι → Set (α × β)) (I : Finset ι) (x : α)
    (B : Set β) (N : ℕ) (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hB : MeasurableSet B) (hsub : ∀ i ∈ I, Prod.mk x ⁻¹' E i ⊆ B)
    (hover : ∀ y, (I.filter fun i => (x,y) ∈ E i).card ≤ N) :
    ∑ i ∈ I, stripSectionWeight ν (E i) x ≤ (N : ℝ≥0∞) * ν B := by
  classical
  let S (i : ι) := Prod.mk x ⁻¹' E i
  let f (i : ι) := (S i).indicator (fun _ : β => (1 : ℝ≥0∞))
  have hm (i : ι) (hi : i ∈ I) : MeasurableSet (S i) :=
    (measurable_const.prodMk measurable_id) (hE i hi)
  have hsum : ∑ i ∈ I, stripSectionWeight ν (E i) x =
      ∫⁻ y, ∑ i ∈ I, f i y ∂ν := by
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show (∫⁻ y, f i y ∂ν) = ν (S i) from lintegral_indicator_one (hm i hi)]
      rfl
    · exact fun i hi => (measurable_const.indicator (hm i hi))
  rw [hsum, ← lintegral_indicator_const hB]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    have hf : ∑ i ∈ I, f i y = ((I.filter fun i => (x,y) ∈ E i).card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp [f, S, Set.indicator_apply]
    change ∑ i ∈ I, f i y ≤ _
    rw [hf]
    exact_mod_cast hover y
  · rw [indicator_of_notMem hy]
    have hz : ∑ i ∈ I, f i y = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact indicator_of_notMem (fun hs => hy (hsub i hi hs)) _
    change ∑ i ∈ I, f i y ≤ 0
    rw [hz]

open Classical in
/-- With multiplicity bounded on almost every pin, the unnormalized chart law
has mass at most the overlap bound times the product of the original masses. -/
theorem stripChartLaw_mass_le_of_overlap [Fintype ι]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (E : ι → Set (α × β)) (φ : ι → α → γ) (N : ℕ)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i))
    (hover : ∀ᵐ x ∂μ, ∀ y,
      (Finset.univ.filter fun i : ι => (x,y) ∈ E i).card ≤ N) :
    stripChartLaw μ ν E φ univ ≤ (N : ℝ≥0∞) * ν univ * μ univ := by
  classical
  rw [stripChartLaw_apply_univ μ ν E φ hE hφ]
  simp_rw [Measure.prod_apply (hE _)]
  rw [← lintegral_finsetSum]
  · rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hover] with x hx
    exact sum_stripSectionWeight_le_of_overlap ν E Finset.univ x univ N
      (fun i _ => hE i) MeasurableSet.univ (fun _ _ => subset_univ _) hx
  · exact fun i _ => (measurable_stripSectionWeight ν (hE i))

end Kolmogorov.PointToSet
