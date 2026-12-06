/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction
/-- The convolution of any finite measure and a nonnegative bounded continuous
Lebesgue density has the expected bounded continuous density. -/
theorem exists_measure_conv_continuous_density
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (f : PlanePoint →ᵇ ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∃ h : PlanePoint →ᵇ ℝ, (∀ z, 0 ≤ h z) ∧
      (∀ z, h z = ∫ y, f (z-y) ∂μ) ∧
      μ ∗ (volume : Measure PlanePoint).withDensity (fun y => ENNReal.ofReal (f y)) =
        (volume : Measure PlanePoint).withDensity (fun z => ENNReal.ofReal (h z)) := by
  let H (z : PlanePoint) : ℝ := ∫ y, f (z-y) ∂μ
  have hHi (z : PlanePoint) : Integrable (fun y => f (z-y)) μ :=
    Integrable.of_bound (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      ‖f‖ (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm (z-y))
  have hHC : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro z
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun z' => (hHi z').aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z' =>
        Filter.Eventually.of_forall fun y => f.norm_coe_le_norm (z'-y)
    · exact Filter.Eventually.of_forall fun y =>
        (f.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  have hHb (z : PlanePoint) : ‖H z‖ ≤ μ.real univ * ‖f‖ := by
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y =>
      f.norm_coe_le_norm (z-y))).trans_eq ?_
    exact mul_comm _ _
  let h := BoundedContinuousFunction.ofNormedAddCommGroup H hHC _ hHb
  refine ⟨h, fun z => integral_nonneg (fun y => hf _), fun z => rfl, ?_⟩
  apply Measure.ext_of_lintegral
  intro g hg
  have hfM : Measurable (fun y => ENNReal.ofReal (f y)) :=
    ENNReal.measurable_ofReal.comp f.continuous.measurable
  have hM : Measurable (fun z => ENNReal.ofReal (h z)) := ENNReal.measurable_ofReal.comp h.continuous.measurable
  rw [Measure.lintegral_conv hg, lintegral_withDensity_eq_lintegral_mul _ hM hg]
  have hp (x : PlanePoint) : Measurable (fun y => g (x+y)) :=
    hg.comp (continuous_const.add continuous_id).measurable
  have hc (x : PlanePoint) :
      (∫⁻ y, g (x+y) ∂(volume : Measure PlanePoint).withDensity (fun y => ENNReal.ofReal (f y))) =
      ∫⁻ z, ENNReal.ofReal (f (z-x)) * g z := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hfM (hp x)]
    have hmeas : Measurable (fun z => ENNReal.ofReal (f (z-x)) * g z) :=
      (hfM.comp (continuous_id.sub continuous_const).measurable).mul hg
    rw [← (measurePreserving_add_left (volume : Measure PlanePoint) x).lintegral_comp hmeas]
    exact lintegral_congr fun y => by simp [add_sub_cancel_left]
  simp_rw [hc]
  have hJK : Measurable (fun z : PlanePoint × PlanePoint => ENNReal.ofReal (f (z.2-z.1)) * g z.2) :=
    (hfM.comp (continuous_snd.sub continuous_fst).measurable).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hJK.aemeasurable]
  apply lintegral_congr
  intro z
  have hh : Measurable (fun x => ENNReal.ofReal (f (z-x))) :=
    hfM.comp (continuous_const.sub continuous_id).measurable
  simp_rw [Pi.mul_def]
  rw [lintegral_mul_const _ hh]
  rw [← ofReal_integral_eq_lintegral_ofReal (hHi z) (Filter.Eventually.of_forall fun x => hf _)]
  rfl
end Kolmogorov.PointToSet
