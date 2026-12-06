/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Weak convergence of the actual weighted radial projections when the pin
is separated from all supports. The cutoff is a proof device only. -/
namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- A bounded continuous cutoff for the reciprocal distance, which agrees
with it wherever the distance is at least `δ`. -/
noncomputable def radialCutoffWeight (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ) :
    PlanePoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (max δ ‖y-x‖)⁻¹)
    ((continuous_const.max ((continuous_id.sub continuous_const).norm)).inv₀
      (fun _ => (hδ.trans_le (le_max_left _ _)).ne'))
    δ⁻¹
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ.trans_le (le_max_left _ _)))]
      exact inv_anti₀ hδ (le_max_left _ _))

/-- The regularized radial map, continuous even at the pin. -/
noncomputable def radialCutoffDirection (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ) :
    C(PlanePoint, PlanePoint) :=
  ⟨fun y => radialCutoffWeight x δ hδ y • (y-x),
    (radialCutoffWeight x δ hδ).continuous.smul (continuous_id.sub continuous_const)⟩

private theorem radialCutoffWeight_nonneg (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ) (y : PlanePoint) :
    0 ≤ radialCutoffWeight x δ hδ y :=
  inv_nonneg.mpr (hδ.le.trans (le_max_left _ _))

private theorem finite_cutoff_weighted
    (μ : FiniteMeasure PlanePoint) (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ) :
    IsFiniteMeasure ((μ : Measure PlanePoint).withDensity (fun y =>
      ENNReal.ofReal (radialCutoffWeight x δ hδ y))) := by
  apply isFiniteMeasure_withDensity
  refine ((lintegral_mono (g := fun _ => ENNReal.ofReal δ⁻¹) fun y =>
    ENNReal.ofReal_le_ofReal ?_).trans_lt ?_).ne
  · exact inv_anti₀ hδ (le_max_left _ _)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The regularized weighted radial pushforward as a finite measure. -/
noncomputable def radialCutoffPushforward (μ : FiniteMeasure PlanePoint)
    (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ) : FiniteMeasure PlanePoint :=
  letI := finite_cutoff_weighted μ x δ hδ
  ⟨((μ : Measure PlanePoint).withDensity (fun y => ENNReal.ofReal (radialCutoffWeight x δ hδ y))).map
     (radialCutoffDirection x δ hδ), Measure.isFiniteMeasure_map _ _⟩

theorem tendsto_radialCutoffPushforward_of_tendsto
    {ι : Type*} {l : Filter ι} {μn : ι → FiniteMeasure PlanePoint} {μ : FiniteMeasure PlanePoint}
    (hμ : Tendsto μn l (𝓝 μ)) (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => radialCutoffPushforward (μn n) x δ hδ) l
      (𝓝 (radialCutoffPushforward μ x δ hδ)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at hμ ⊢
  intro f
  let w := radialCutoffWeight x δ hδ
  let r := radialCutoffDirection x δ hδ
  let g := w * f.compContinuous r
  have he (m : FiniteMeasure PlanePoint) :
      (∫ y, f y ∂(radialCutoffPushforward m x δ hδ : Measure PlanePoint)) =
        ∫ y, g y ∂(m : Measure PlanePoint) := by
    change (∫ y, f y ∂(((m : Measure PlanePoint).withDensity (fun y => ENNReal.ofReal (w y))).map r)) = _
    rw [integral_map r.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    have hw : Measurable (fun y => Real.toNNReal (w y)) := w.continuous.measurable.real_toNNReal
    change (∫ y, f (r y) ∂(m : Measure PlanePoint).withDensity
      (fun y => ↑(Real.toNNReal (w y)))) = _
    rw [integral_withDensity_eq_integral_smul hw]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (↑(Real.toNNReal (w y)) : ℝ) * f (r y) = w y * f (r y)
    rw [Real.toNNReal_of_nonneg (radialCutoffWeight_nonneg x δ hδ y)]
    rfl
  simp_rw [he]
  exact hμ g

/-- All weights and directions in the cutoff construction are the true ones
as soon as the pin is separated by `δ` almost everywhere. -/
theorem radialCutoffPushforward_eq_weighted
    (μ : FiniteMeasure PlanePoint) (x : PlanePoint) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ᵐ y ∂(μ : Measure PlanePoint), δ ≤ ‖y-x‖) :
    (radialCutoffPushforward μ x δ hδ : Measure PlanePoint) =
      radialPushforward ((μ : Measure PlanePoint).withDensity (radialDistanceWeight x)) x := by
  have hweight :
      (fun y => ENNReal.ofReal (radialCutoffWeight x δ hδ y)) =ᵐ[(μ : Measure PlanePoint)]
        radialDistanceWeight x := by
    filter_upwards [hsep] with y hy
    change ENNReal.ofReal ((max δ ‖y-x‖)⁻¹) = _
    rw [max_eq_right hy]
    rfl
  change (((μ : Measure PlanePoint).withDensity _).map (radialCutoffDirection x δ hδ)) = _
  rw [withDensity_congr_ae hweight]
  apply Measure.map_congr
  have hsep' := (withDensity_absolutelyContinuous (μ : Measure PlanePoint)
    (radialDistanceWeight x)).ae_le hsep
  filter_upwards [hsep'] with y hy
  change (max δ ‖y-x‖)⁻¹ • (y-x) = _
  rw [max_eq_right hy]
  rfl

end Kolmogorov.PointToSet

