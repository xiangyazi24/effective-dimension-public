/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Weighted finite pushforward laws for line charts -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Aggregate the pushforwards of the density-weighted pin laws. The index can
be a subtype of a finite set of selected strip slopes. -/
noncomputable def weightedChartLaw (μ : Measure α) (w : ι → α → ℝ≥0∞)
    (φ : ι → α → β) : Measure β :=
  Measure.sum fun i => Measure.map (φ i) (μ.withDensity (w i))

/-- Test functions of the weighted chart law expand as weighted integrals in
the original pin coordinate. -/
theorem lintegral_weightedChartLaw (μ : Measure α) (w : ι → α → ℝ≥0∞)
    (φ : ι → α → β) (hw : ∀ i, Measurable (w i)) (hφ : ∀ i, Measurable (φ i))
    (F : β → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂weightedChartLaw μ w φ) =
      ∑' i, ∫⁻ x, w i x * F (φ i x) ∂μ := by
  rw [weightedChartLaw, lintegral_sum_measure]
  congr 1
  funext i
  rw [lintegral_map hF (hφ i)]
  exact lintegral_withDensity_eq_lintegral_mul μ (hw i) (hF.comp (hφ i))

/-- The two samples of the mixture expand into independently indexed
weighted pair laws. This equality is at the level of measures. -/
theorem weightedChartLaw_prod [Countable ι] (μ : Measure α) [SFinite μ]
    (w : ι → α → ℝ≥0∞) (φ : ι → α → β)
    (hw : ∀ i, Measurable (w i)) (hφ : ∀ i, Measurable (φ i)) :
    (weightedChartLaw μ w φ).prod (weightedChartLaw μ w φ) =
      Measure.sum fun ij : ι × ι =>
        Measure.map (Prod.map (φ ij.1) (φ ij.2))
          ((μ.prod μ).withDensity fun xy => w ij.1 xy.1 * w ij.2 xy.2) := by
  unfold weightedChartLaw
  rw [Measure.prod_sum]
  congr 1
  funext ij
  rw [Measure.map_prod_map _ _ (hφ ij.1) (hφ ij.2),
    prod_withDensity (hw ij.1) (hw ij.2)]

/-- Exact evaluation of the weighted pair law on a measurable test function. -/
theorem lintegral_weightedChartLaw_prod [Countable ι] (μ : Measure α) [SFinite μ]
    (w : ι → α → ℝ≥0∞) (φ : ι → α → β)
    (hw : ∀ i, Measurable (w i)) (hφ : ∀ i, Measurable (φ i))
    (F : β × β → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(weightedChartLaw μ w φ).prod (weightedChartLaw μ w φ)) =
      ∑' ij : ι × ι, ∫⁻ xy, (w ij.1 xy.1 * w ij.2 xy.2) *
        F (φ ij.1 xy.1, φ ij.2 xy.2) ∂(μ.prod μ) := by
  rw [weightedChartLaw_prod μ w φ hw hφ, lintegral_sum_measure]
  congr 1
  funext ij
  have hp : Measurable (Prod.map (φ ij.1) (φ ij.2)) :=
    (hφ ij.1).prodMap (hφ ij.2)
  rw [lintegral_map hF hp]
  exact lintegral_withDensity_eq_lintegral_mul _
    (((hw ij.1).comp measurable_fst).mul ((hw ij.2).comp measurable_snd)) (hF.comp hp)

/-- Pointwise normalization of the weights yields an exact finite mass law. -/
theorem weightedChartLaw_apply_univ [Fintype ι] (μ : Measure α)
    (w : ι → α → ℝ≥0∞) (φ : ι → α → β)
    (hw : ∀ i, Measurable (w i)) (hφ : ∀ i, Measurable (φ i))
    (h1 : ∀ x, ∑ i, w i x = 1) :
    weightedChartLaw μ w φ univ = μ univ := by
  calc
    _ = ∫⁻ z, (1 : ℝ≥0∞) ∂weightedChartLaw μ w φ := by simp
    _ = ∑' i, ∫⁻ x, w i x * (1 : ℝ≥0∞) ∂μ :=
      lintegral_weightedChartLaw μ w φ hw hφ 1 measurable_const
    _ = _ := by
      simp only [mul_one, tsum_fintype]
      rw [← lintegral_finsetSum _ (fun i _ => hw i)]
      simp [h1]

/-- A normalized finite mixture of a finite pin law is itself finite. -/
theorem isFiniteMeasure_weightedChartLaw [Fintype ι] (μ : Measure α) [IsFiniteMeasure μ]
    (w : ι → α → ℝ≥0∞) (φ : ι → α → β)
    (hw : ∀ i, Measurable (w i)) (hφ : ∀ i, Measurable (φ i))
    (h1 : ∀ x, ∑ i, w i x = 1) :
    IsFiniteMeasure (weightedChartLaw μ w φ) :=
  ⟨(weightedChartLaw_apply_univ μ w φ hw hφ h1).trans_lt (measure_lt_top _ _)⟩

/-- In finite families both sums can instead be taken inside a single pair
integral, in product-index form. -/
theorem lintegral_weightedChartLaw_prod_finset [Fintype ι] (μ : Measure α) [SFinite μ]
    (w : ι → α → ℝ≥0∞) (φ : ι → α → β)
    (hw : ∀ i, Measurable (w i)) (hφ : ∀ i, Measurable (φ i))
    (F : β × β → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(weightedChartLaw μ w φ).prod (weightedChartLaw μ w φ)) =
      ∫⁻ xy, ∑ ij : ι × ι, (w ij.1 xy.1 * w ij.2 xy.2) *
        F (φ ij.1 xy.1, φ ij.2 xy.2) ∂(μ.prod μ) := by
  rw [lintegral_weightedChartLaw_prod μ w φ hw hφ F hF, tsum_fintype, lintegral_finsetSum]
  intro ij _
  exact ((((hw ij.1).comp measurable_fst).mul ((hw ij.2).comp measurable_snd)).mul
    (hF.comp ((hφ ij.1).prodMap (hφ ij.2))))

end Kolmogorov.PointToSet
