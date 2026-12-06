/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.DyadicTailIntegral

namespace Kolmogorov.PointToSet

open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- A finite dyadic power-tail bound at a positive exponent implies that
the score is positive almost everywhere; no atomlessness premise is needed. -/
theorem ae_pos_of_dyadicPowerSublevels
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    {α : ℝ} (hα : 0 < α) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hsmall : ∀ n : ℕ, μ {x | f x < (1/2 : ℝ)^n} ≤
      D * ENNReal.ofReal (((1/2 : ℝ)^n)^α)) :
    ∀ᵐ x ∂μ, 0 < f x := by
  have hPow (n : ℕ) : ((1/2 : ℝ)^n)^α = ((1/2 : ℝ)^α)^n := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1/2), mul_comm]
  have hlim : Tendsto (fun n : ℕ => ((1/2 : ℝ)^n)^α) atTop (𝓝 0) := by
    simp_rw [hPow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
       (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hlim' : Tendsto (fun n : ℕ => D * ENNReal.ofReal (((1/2 : ℝ)^n)^α)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hlim) (Or.inr hD)
  rw [ae_iff]
  apply le_antisymm _ bot_le
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim' (Eventually.of_forall fun n => ?_)
  refine (measure_mono (fun x hx => ?_)).trans (hsmall n)
  exact (le_of_not_gt hx).trans_lt (by positivity : 0 < (1/2 : ℝ)^n)

end Kolmogorov.PointToSet
