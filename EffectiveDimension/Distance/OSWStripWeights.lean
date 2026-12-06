/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWWeightedPushforward

/-! # Weighted line laws from pin–target strip sections -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {ι α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Weight of the strip's target section at a given pin. -/
def stripSectionWeight (ν : Measure β) (E : Set (α × β)) (x : α) : ℝ≥0∞ :=
  ν (Prod.mk x ⁻¹' E)

/-- The section weight of a measurable strip depends measurably on the pin. -/
theorem measurable_stripSectionWeight (ν : Measure β) [SFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    Measurable (stripSectionWeight ν E) :=
  measurable_measure_prodMk_left hE

/-- The density-weighted pin law is exactly the pin marginal of the
restricted pin–target product. -/
theorem withDensity_stripSectionWeight (μ : Measure α) (ν : Measure β) [SFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    μ.withDensity (stripSectionWeight ν E) = ((μ.prod ν).restrict E).map Prod.fst := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs), Measure.prod_apply ((measurable_fst hs).inter hE),
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ E) = Prod.mk x ⁻¹' E := by
      ext y
      simp [hx]
    rw [he]
    rfl
  · rw [indicator_of_notMem hx]
    have hz : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ E) = ∅ := by
      ext y
      simp [hx]
    rw [hz, measure_empty]

/-- Charting the weighted pin is the same as charting the first coordinate
of the strip-restricted pair law. -/
theorem map_withDensity_stripSectionWeight (μ : Measure α) (ν : Measure β) [SFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E)
    (φ : α → γ) (hφ : Measurable φ) :
    (μ.withDensity (stripSectionWeight ν E)).map φ =
      ((μ.prod ν).restrict E).map (φ ∘ Prod.fst) := by
  rw [withDensity_stripSectionWeight μ ν hE, Measure.map_map hφ measurable_fst]

/-- The charted strip law has exactly the strip's product mass. -/
theorem map_withDensity_stripSectionWeight_apply_univ
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E)
    (φ : α → γ) (hφ : Measurable φ) :
    (μ.withDensity (stripSectionWeight ν E)).map φ univ = (μ.prod ν) E := by
  rw [map_withDensity_stripSectionWeight μ ν hE φ hφ,
    Measure.map_apply (hφ.comp measurable_fst) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- Finite aggregation of the chart laws using the actual strip weights. -/
noncomputable def stripChartLaw (μ : Measure α) (ν : Measure β)
    (E : ι → Set (α × β)) (φ : ι → α → γ) : Measure γ :=
  weightedChartLaw μ (fun i => stripSectionWeight ν (E i)) φ

/-- The strip chart law is the sum, over strips, of the pushforwards of the product
measure restricted to each strip. -/
theorem stripChartLaw_eq_sum (μ : Measure α) (ν : Measure β) [SFinite ν]
    (E : ι → Set (α × β)) (φ : ι → α → γ)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i)) :
    stripChartLaw μ ν E φ =
      Measure.sum (fun i => ((μ.prod ν).restrict (E i)).map (φ i ∘ Prod.fst)) := by
  unfold stripChartLaw weightedChartLaw
  congr 1
  funext i
  exact map_withDensity_stripSectionWeight μ ν (hE i) (φ i) (hφ i)

/-- Total unnormalized mass is the sum of the strip masses, including
multiplicity for overlapping strips. -/
theorem stripChartLaw_apply_univ [Fintype ι] (μ : Measure α) (ν : Measure β) [SFinite ν]
    (E : ι → Set (α × β)) (φ : ι → α → γ)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i)) :
    stripChartLaw μ ν E φ univ = ∑ i, (μ.prod ν) (E i) := by
  rw [show stripChartLaw μ ν E φ = Measure.sum
    (fun i => (μ.withDensity (stripSectionWeight ν (E i))).map (φ i)) from rfl,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ =>
    map_withDensity_stripSectionWeight_apply_univ μ ν (hE i) (φ i) (hφ i)

/-- The finite law is finite even when the strips overlap or the target
section densities are not normalized. -/
theorem isFiniteMeasure_stripChartLaw [Fintype ι]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ι → Set (α × β)) (φ : ι → α → γ)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i)) :
    IsFiniteMeasure (stripChartLaw μ ν E φ) := by
  constructor
  rw [stripChartLaw_apply_univ μ ν E φ hE hφ]
  exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _

/-- Pair expectation with the actual target-section strip weights. -/
theorem lintegral_stripChartLaw_prod [Fintype ι]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (E : ι → Set (α × β)) (φ : ι → α → γ)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i))
    (F : γ × γ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(stripChartLaw μ ν E φ).prod (stripChartLaw μ ν E φ)) =
      ∫⁻ xy, ∑ ij : ι × ι,
        (ν (Prod.mk xy.1 ⁻¹' E ij.1) * ν (Prod.mk xy.2 ⁻¹' E ij.2)) *
        F (φ ij.1 xy.1, φ ij.2 xy.2) ∂(μ.prod μ) :=
  lintegral_weightedChartLaw_prod_finset μ _ φ
    (fun i => measurable_stripSectionWeight ν (hE i)) hφ F hF

end Kolmogorov.PointToSet
