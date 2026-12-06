/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialMollifierWeak
import EffectiveDimension.Distance.RieszMollification
import EffectiveDimension.Distance.RadialRayDensity
import EffectiveDimension.Distance.RadialAngularDual
import EffectiveDimension.Distance.RadialDensityControls

/-! Separated smooth-to-singular radial projection limit. -/
namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The separated-support passage to a singular planar measure. The input
bound is precisely the uniform integrated smooth radial Lᵖ estimate;
neither pointwise convergence of densities nor weak convergence of the
radial pushforwards is assumed. -/
theorem ae_radial_ac_of_mollified_integrated_bound
    (μ : FiniteMeasure PlanePoint) (ν : Measure PlanePoint) [IsFiniteMeasure ν]
    (κ : ℕ → ProbabilityMeasure PlanePoint) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (hrδ : ∀ n, r n ≤ δ)
    (hκ : ∀ n, ∀ᵐ y ∂(κ n : Measure PlanePoint), ‖y‖ ≤ r n)
    (hsep : ∀ᵐ x ∂ν, ∀ᵐ y ∂(μ : Measure PlanePoint), 2*δ ≤ ‖y-x‖)
    (f : ℕ → PlanePoint → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hdens : ∀ n, (μ : Measure PlanePoint) ∗ (κ n : Measure PlanePoint) =
      (volume : Measure PlanePoint).withDensity (f n))
    {p q : ℝ} (hpq : p.HolderConjugate q) {B : ℝ≥0∞} (hB : B < ⊤)
    (hBnd : ∀ n, (∫⁻ x, ∫⁻ e, (radialRayDensity (f n) x e) ^ p ∂radialAngularMeasure ∂ν) ≤ B) :
    ∀ᵐ x ∂ν, radialPushforward (μ : Measure PlanePoint) x ≪ planarArcLength := by
  let m (x : PlanePoint) := radialCutoffPushforward μ x δ hδ
  let mSeq (n : ℕ) (x : PlanePoint) :=
    radialCutoffPushforward (finiteConvProbability μ (κ n)) x δ hδ
  have hpre := tendsto_finiteConvProbability_of_shrinking_support μ κ r hr hκ
  have hlim (x : PlanePoint) : Tendsto (fun n => mSeq n x) atTop (𝓝 (m x)) :=
    tendsto_radialCutoffPushforward_of_tendsto hpre x δ hδ
  have hseq :
      ∀ᵐ x ∂ν, ∀ n, (mSeq n x : Measure PlanePoint) =
        radialAngularMeasure.withDensity (radialRayDensity (f n) x) := by
    filter_upwards [hsep] with x hx n
    have hs : ∀ᵐ y ∂(κ n : Measure PlanePoint), ‖y‖ ≤ δ :=
      (hκ n).mono fun _ h => h.trans (hrδ n)
    have he := radialCutoffPushforward_eq_weighted (finiteConvProbability μ (κ n)) x δ hδ
      (ae_separated_conv (μ : Measure PlanePoint) (κ n : Measure PlanePoint) x δ hx hs)
    change (mSeq n x : Measure PlanePoint) = _
    rw [he]
    change radialPushforward
      (((μ : Measure PlanePoint) ∗ (κ n : Measure PlanePoint)).withDensity (radialDistanceWeight x)) x = _
    rw [hdens n]
    exact weightedRadialPushforward_eq_withDensity_angular x (f n) (hf n)
  have hAC :
      ∀ᵐ x ∂ν, (m x : Measure PlanePoint) ≪ radialAngularMeasure :=
    ae_absolutelyContinuous_of_integrated_lp_density ν radialAngularMeasure m mSeq
      (fun n => radialRayDensity (f n)) (fun n => measurable_radialRayDensity (f n) (hf n))
      hpq hB hBnd (ae_of_all _ hlim) hseq
  filter_upwards [hsep, hAC] with x hx ha
  have hx' : ∀ᵐ y ∂(μ : Measure PlanePoint), δ ≤ ‖y-x‖ :=
    hx.mono fun _ h => le_trans (by linarith) h
  have hnx : ∀ᵐ y ∂(μ : Measure PlanePoint), y ≠ x := by
    filter_upwards [hx'] with y hy
    intro h
    subst y
    simpa using (lt_of_lt_of_le hδ hy)
  have hz : (μ : Measure PlanePoint) {x} = 0 := by
    rw [ae_iff] at hnx
    simpa using hnx
  change (radialCutoffPushforward μ x δ hδ : Measure PlanePoint) ≪ radialAngularMeasure at ha
  rw [radialCutoffPushforward_eq_weighted μ x δ hδ hx'] at ha
  exact ((radialPushforward_withDensity_ac_iff hz).mp ha).trans radialAngularMeasure_ac_arcLength

end Kolmogorov.PointToSet

