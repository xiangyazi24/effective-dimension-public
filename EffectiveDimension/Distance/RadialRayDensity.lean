/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar

/-! Exact Radon–Nikodym density of a weighted radial projection in the
angular reference convention, with joint measurability in pin and direction. -/
namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

/-- Nonnegative density contributed by a single oriented ray. -/
noncomputable def radialRayDensity (f : PlanePoint → ℝ≥0∞) (x e : PlanePoint) :
    ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), f (x + r • e)

theorem measurable_radialRayDensity (f : PlanePoint → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : PlanePoint × PlanePoint => radialRayDensity f z.1 z.2) := by
  exact (hf.comp ((measurable_fst.comp measurable_fst).add
    (measurable_snd.smul (measurable_snd.comp measurable_fst)))).lintegral_prod_right'

/-- Exact density on the ambient unit circle, not just a test-function bound. -/
theorem weightedRadialPushforward_eq_withDensity_angular
    (x : PlanePoint) (f : PlanePoint → ℝ≥0∞) (hf : Measurable f) :
    radialPushforward ((volume : Measure PlanePoint).withDensity f
        |>.withDensity (radialDistanceWeight x)) x =
      radialAngularMeasure.withDensity (radialRayDensity f x) := by
  classical
  ext S hS
  let g : PlanePoint → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hF : Measurable (radialRayDensity f x) := (measurable_radialRayDensity f hf).comp
    (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ e, g e ∂_) = ∫⁻ e, g e ∂_
  rw [lintegral_weightedRadialPushforward_eq_angular x f hf g hg,
      lintegral_withDensity_eq_lintegral_mul _ hF hg, radialAngularMeasure]
  have hgF : Measurable (radialRayDensity f x * g) := hF.mul hg
  rw [lintegral_map hgF continuous_angularDirection.measurable]
  apply lintegral_congr
  intro θ
  have hfx : Measurable (fun r : ℝ => f (x + r • angularDirection θ)) :=
    hf.comp (measurable_const.add (measurable_id.smul measurable_const))
  rw [lintegral_const_mul _ hfx]
  change g (angularDirection θ) * radialRayDensity f x (angularDirection θ) = _
  exact mul_comm _ _

end Kolmogorov.PointToSet

