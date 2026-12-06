/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripWeights

/-! # Incidence lower bound for laws supported by heavy strip sections -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {ι α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- If admitted strip sections are either empty in measure or have weight at
least (h), then incidence mass is at least (h) times the total of the strip
masses. The sum counts overlaps just as the chart law does. -/
theorem mul_sum_stripMass_le_prod_stripChartLaw [Fintype ι]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ι → Set (α × β)) (φ : ι → α → γ)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i))
    {G : Set (β × γ)} (hG : MeasurableSet G) (h : ℝ≥0∞)
    (hadmit : ∀ i x y, (x,y) ∈ E i → (y,φ i x) ∈ G)
    (hheavy : ∀ i, ∀ᵐ x ∂μ,
      stripSectionWeight ν (E i) x = 0 ∨ h ≤ stripSectionWeight ν (E i) x) :
    h * (∑ i, (μ.prod ν) (E i)) ≤ (ν.prod (stripChartLaw μ ν E φ)) G := by
  let chart := stripChartLaw μ ν E φ
  let : IsFiniteMeasure chart := isFiniteMeasure_stripChartLaw μ ν E φ hE hφ
  let F : γ → ℝ≥0∞ := fun z => ν ((fun y => (y,z)) ⁻¹' G)
  have hF : Measurable F :=
    measurable_stripSectionWeight ν (measurable_swap hG)
  have hp : (ν.prod chart) G = ∑ i, ∫⁻ x, stripSectionWeight ν (E i) x * F (φ i x) ∂μ := by
    rw [Measure.prod_apply_symm hG]
    change (∫⁻ z, F z ∂chart) = _
    rw [show chart = weightedChartLaw μ (fun i => stripSectionWeight ν (E i)) φ from rfl,
      lintegral_weightedChartLaw μ _ φ (fun i => measurable_stripSectionWeight ν (hE i))
        hφ F hF, tsum_fintype]
  change _ ≤ (ν.prod chart) G
  rw [hp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw : Measurable (stripSectionWeight ν (E i)) := measurable_stripSectionWeight ν (hE i)
  rw [Measure.prod_apply (hE i)]
  change h * (∫⁻ x, stripSectionWeight ν (E i) x ∂μ) ≤ _
  rw [← lintegral_const_mul h hw]
  apply lintegral_mono_ae
  filter_upwards [hheavy i] with x hx
  have hweight : stripSectionWeight ν (E i) x ≤ F (φ i x) :=
    measure_mono (fun y hy => hadmit i x y hy)
  rcases hx with hx | hx
  · rw [hx, zero_mul, mul_zero]
  · exact mul_le_mul' hx hweight

end Kolmogorov.PointToSet
