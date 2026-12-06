/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripWeights
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Integrate an off-diagonal strip pair envelope -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- For an atomless pin measure, its self-product is off the diagonal almost
everywhere. The proof takes vertical sections of the diagonal. -/
theorem ae_pair_ne_of_noAtoms
    {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ : Measure X) [SFinite μ] [NullSingletonClass μ] :
    ∀ᵐ xy ∂(μ.prod μ), xy.1 ≠ xy.2 := by
  have hd : MeasurableSet {xy : X × X | xy.1 = xy.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  apply ae_iff.mpr
  simp only [not_not]
  rw [Measure.prod_apply hd]
  have hsec (x : X) : Prod.mk x ⁻¹' {xy : X × X | xy.1 = xy.2} = {x} := by
    ext y
    simp
  simp_rw [hsec, measure_singleton, lintegral_zero]

/-- A finite weighted strip law inherits any measurable integrable envelope of
the off-diagonal pair integrand. Here W can be a Riesz energy kernel. -/
theorem prod_stripChartLaw_le_of_pair_envelope
    {ι X Y Z : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [NullSingletonClass μ]
    (E : ι → Set (X × Y)) (φ : ι → X → Z)
    (hE : ∀ i, MeasurableSet (E i)) (hφ : ∀ i, Measurable (φ i))
    (V : Set (Z × Z)) (hV : MeasurableSet V)
    (W : X × X → ℝ≥0∞) (hW : Measurable W) (C : ℝ≥0∞)
    (hpair : ∀ xy : X × X, xy.1 ≠ xy.2 →
      (∑ ij : ι × ι,
        (ν (Prod.mk xy.1 ⁻¹' E ij.1) * ν (Prod.mk xy.2 ⁻¹' E ij.2)) *
        V.indicator (fun _ => 1) (φ ij.1 xy.1, φ ij.2 xy.2)) ≤ C * W xy) :
    ((stripChartLaw μ ν E φ).prod (stripChartLaw μ ν E φ)) V ≤
      C * ∫⁻ xy, W xy ∂(μ.prod μ) := by
  have hI : Measurable (V.indicator (1 : Z × Z → ℝ≥0∞)) :=
    measurable_const.indicator hV
  rw [← lintegral_indicator_one hV,
    lintegral_stripChartLaw_prod μ ν E φ hE hφ _ hI,
    ← lintegral_const_mul C hW]
  apply lintegral_mono_ae
  filter_upwards [ae_pair_ne_of_noAtoms μ] with xy hxy
  exact hpair xy hxy

end Kolmogorov.PointToSet
