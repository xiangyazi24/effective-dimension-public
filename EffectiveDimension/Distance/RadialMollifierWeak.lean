/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialWeakLimit
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Probability mollifiers supported in shrinking balls approximate the
original finite measure weakly. -/
namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Convolution by a probability measure preserves finite total mass. -/
noncomputable def finiteConvProbability (μ : FiniteMeasure PlanePoint)
    (κ : ProbabilityMeasure PlanePoint) : FiniteMeasure PlanePoint :=
  ⟨(μ : Measure PlanePoint) ∗ (κ : Measure PlanePoint), inferInstance⟩

/-- Bounded continuous tests converge under normalized mollification as
soon as the mollifiers are supported in balls with radii tending to zero. -/
theorem tendsto_finiteConvProbability_of_shrinking_support
    (μ : FiniteMeasure PlanePoint) (κ : ℕ → ProbabilityMeasure PlanePoint)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hsupp : ∀ n, ∀ᵐ y ∂(κ n : Measure PlanePoint), ‖y‖ ≤ δ n) :
    Tendsto (fun n => finiteConvProbability μ (κ n)) atTop (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F (n : ℕ) (x : PlanePoint) := ∫ y, f (x+y) ∂(κ n : Measure PlanePoint)
  have hF_m (n : ℕ) : AEStronglyMeasurable (F n) (μ : Measure PlanePoint) := by
    have hm : StronglyMeasurable (fun z : PlanePoint × PlanePoint => f (z.1+z.2)) :=
      (f.continuous.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
    exact hm.integral_prod_right.aestronglyMeasurable
  have hF_b (n : ℕ) : ∀ᵐ x ∂(μ : Measure PlanePoint), ‖F n x‖ ≤ ‖f‖ :=
    ae_of_all _ fun x => by
      simpa [F] using (norm_integral_le_of_norm_le_const (μ := (κ n : Measure PlanePoint))
        (ae_of_all _ fun y => f.norm_coe_le_norm (x+y)))
  have hF_i (n : ℕ) (x : PlanePoint) :
      Integrable (fun y => f (x+y)) (κ n : Measure PlanePoint) :=
    Integrable.of_bound (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun y => f.norm_coe_le_norm _)
  have hF_l (x : PlanePoint) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hc : ContinuousAt (fun y : PlanePoint => f (x+y)) 0 :=
      (f.continuous.comp (continuous_const.add continuous_id)).continuousAt
    have hh := (Metric.continuousAt_iff.mp hc) (ε/2) (half_pos hε)
    obtain ⟨r, hr, hf⟩ := hh
    filter_upwards [hδ.eventually_lt_const hr] with n hn
    have hb : ∀ᵐ y ∂(κ n : Measure PlanePoint), ‖f (x+y) - f x‖ ≤ ε/2 := by
      filter_upwards [hsupp n] with y hy
      have hny : dist y 0 < r := by rw [dist_zero_right]; exact hy.trans_lt hn
      have h := hf hny
      rw [add_zero, dist_eq_norm] at h
      exact h.le
    have h := norm_integral_le_of_norm_le_const hb
    rw [integral_sub (hF_i n x) (integrable_const _), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] at h
    rw [dist_eq_norm]
    exact h.trans_lt (by linarith)
  have he (n : ℕ) :
      (∫ x, f x ∂(finiteConvProbability μ (κ n) : Measure PlanePoint)) =
      ∫ x, F n x ∂(μ : Measure PlanePoint) := by
    change (∫ x, f x ∂((μ : Measure PlanePoint) ∗ (κ n : Measure PlanePoint))) = _
    exact integral_conv (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => f.norm_coe_le_norm _))
  simpa only [he] using (tendsto_integral_of_dominated_convergence
    (fun _ : PlanePoint => ‖f‖) hF_m (integrable_const _) hF_b (ae_of_all _ hF_l))

end Kolmogorov.PointToSet

