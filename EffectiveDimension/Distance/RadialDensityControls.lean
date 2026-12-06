/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialLimitAC
import EffectiveDimension.Distance.RadialFinitePortmanteau
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Uniform integrated Lᵖ density controls suffice for the weak-limit step. -/
namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

omit [TopologicalSpace Y] [OpensMeasurableSpace Y] in
/-- Holder gives a power control on every measurable set from a single
nonnegative Lᵖ density. -/
theorem withDensity_apply_le_lp_control (σ : Measure Y) (f : Y → ℝ≥0∞) (hf : Measurable f)
    {p q : ℝ} (hpq : p.HolderConjugate q) {U : Set Y} (hU : MeasurableSet U) :
    σ.withDensity f U ≤ (∫⁻ y, f y ^ p ∂σ) ^ (1/p) * (σ U) ^ (1/q) := by
  classical
  let g : Y → ℝ≥0∞ := U.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hU
  have hq : (∫⁻ y, g y ^ q ∂σ) = σ U := by
    rw [← lintegral_indicator_one hU]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ U
    · simp [g,hy]
    · simp [g,hy, ENNReal.zero_rpow_of_pos hpq.symm.pos]
  have he : σ.withDensity f U = ∫⁻ y, (f * g) y ∂σ := by
    rw [withDensity_apply f hU, ← lintegral_indicator hU]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ U <;> simp [g,hy]
  rw [he, ← hq]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq σ hpq hf.aemeasurable hg.aemeasurable

/-- Strong form of the weak-limit interface: the inputs are the joint
densities and their uniform integrated Lᵖ bounds, not ad hoc control
constants. The weak limits may be singular a priori. -/
theorem ae_absolutelyContinuous_of_integrated_lp_density
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (σ : Measure Y) [SFinite σ] [Measure.OuterRegular σ] [HasOuterApproxClosed Y]
    (mLim : X → FiniteMeasure Y) (mSeq : ℕ → X → FiniteMeasure Y)
    (f : ℕ → X → Y → ℝ≥0∞) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {B : ℝ≥0∞} (hB : B < ⊤) (hCB : ∀ n, (∫⁻ x, ∫⁻ y, f n x y ^ p ∂σ ∂ν) ≤ B)
    (hweak : ∀ᵐ x ∂ν, Tendsto (fun n => mSeq n x) atTop (𝓝 (mLim x)))
    (hdens : ∀ᵐ x ∂ν, ∀ n, (mSeq n x : Measure Y) = σ.withDensity (f n x)) :
    ∀ᵐ x ∂ν, (mLim x : Measure Y) ≪ σ := by
  let D (n : ℕ) (x : X) := ∫⁻ y, f n x y ^ p ∂σ
  let C (n : ℕ) (x : X) := D n x ^ (1/p)
  have hDm (n : ℕ) : Measurable (D n) := by
    exact (ENNReal.continuous_rpow_const.measurable.comp (hf n)).lintegral_prod_right'
  have hCm (n : ℕ) : Measurable (C n) := ENNReal.continuous_rpow_const.measurable.comp (hDm n)
  let M : ℝ≥0∞ := B ^ (1/p) * (ν univ) ^ (1/q)
  have hMt : M < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg) hB.ne)
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) (measure_lt_top _ _).ne)
  refine ae_absolutelyContinuous_of_integrated_open_controls ν σ (fun x => (mLim x : Measure Y))
    (fun n x => (mSeq n x : Measure Y)) C hCm hMt ?_ (one_div_pos.mpr hpq.symm.pos) ?_ ?_
  · intro n
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hCm n).aemeasurable
      (measurable_const.aemeasurable : AEMeasurable (fun _ : X => (1 : ℝ≥0∞)) ν)
    have hpback : (1/p) * p = 1 := one_div_mul_cancel hpq.pos.ne'
    simp only [Pi.mul_def, mul_one, C, ← ENNReal.rpow_mul, hpback, ENNReal.rpow_one,
      ENNReal.one_rpow, lintegral_one] at hh
    exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hCB n) (one_div_nonneg.mpr hpq.nonneg)) le_rfl)
  · filter_upwards [hweak] with x hx U hU
    exact finiteMeasure_le_liminf_open_of_tendsto hx hU
  · filter_upwards [hdens] with x hx n U hU
    have hm : Measurable (f n x) := (hf n).comp (measurable_const.prodMk measurable_id)
    rw [hx n]
    exact withDensity_apply_le_lp_control σ (f n x) hm hpq hU.measurableSet

end Kolmogorov.PointToSet

