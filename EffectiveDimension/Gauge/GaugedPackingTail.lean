/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreePacking

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Packings with a positive cutoff at each scale have zero premeasure when
the scale bounds tend to zero. No monotonicity of the cutoffs is required. -/
theorem actualGaugePackingPremeasure_zero_of_content_bounds
    (g : Gauge) (E : Set X) (d b : ℕ → ℝ≥0∞)
    (hd : ∀ n, 0 < d n)
    (hbound : ∀ᶠ n in atTop, actualGaugePackingContent g E (d n) ≤ b n)
    (hzero : Tendsto b atTop (𝓝 0)) :
    actualGaugePackingPremeasure g E = 0 := by
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hzero
  filter_upwards [hbound] with n hn
  exact (iInf_le_of_le (d n) (iInf_le_of_le (hd n) le_rfl)).trans hn

/-- A cover by countably many zero-premeasure pieces has zero actual-diameter
packing outer measure. No measurability of the pieces is required. -/
theorem actualGaugePackingOuterMeasure_zero_of_cover
    (g : Gauge) (E : Set X) (U : ℕ → Set X) (hU : E ⊆ ⋃ n, U n)
    (hz : ∀ n, actualGaugePackingPremeasure g (U n) = 0) :
    actualGaugePackingOuterMeasure g E = 0 := by
  apply le_antisymm _ bot_le
  exact iInf_le_of_le U (iInf_le_of_le hU (by simp [hz]))

/-- The doubled-radius ratio forms a finite sum in the nonnegative extended
reals whenever the precision family is radius-compatible. -/
theorem gaugedPackingRadiusRatio_tsum_ne_top (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (hα : RadiusCompatible φ α)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1) :
    (∑' k, (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
      (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))) ≠ ⊤ := by
  have hs := hα s t hst
  have hEq (k : ℕ) :
      ENNReal.ofReal (((φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ)))).toReal /
          ((φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))).toReal) =
        (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
          (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ)) := by
    rw [← ENNReal.toReal_div]
    apply ENNReal.ofReal_toReal
    have hpos : 0 < (α.alpha s k : ℝ) := by exact_mod_cast α.alpha_pos s k
    have h₁ := (φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_lt_top
    have h₂ := (φ.gaugeAt t).pos_finite _
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*(α.alpha s k : ℝ))) ENNReal.ofReal_lt_top
    exact ENNReal.div_ne_top h₂.2.ne h₁.1.ne'
  exact (tsum_congr hEq) ▸ hs.tsum_ofReal_ne_top

/-- Uniform packing-content bounds by tails of the doubled-radius ratio imply
zero packing premeasure. The finite multiplier accounts for adjacent samples. -/
theorem actualGaugePackingPremeasure_zero_of_radius_ratio_tails
    (φ : GaugeFamily) (α : PaperPrecisionFamily φ) (hα : RadiusCompatible φ α)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1) (E : Set X)
    (d : ℕ → ℝ≥0∞) (hd : ∀ n, 0 < d n)
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hb : ∀ᶠ n in atTop, actualGaugePackingContent (φ.gaugeAt t) E (d n) ≤
      M * ∑' k : ℕ, (φ.gaugeAt t).weight
          (ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))) /
        (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s (k+n) : ℝ))) :
    actualGaugePackingPremeasure (φ.gaugeAt t) E = 0 := by
  apply actualGaugePackingPremeasure_zero_of_content_bounds _ _ _ _ hd hb
  let w (k : ℕ) := (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
    (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))
  have h := ENNReal.tendsto_sum_nat_add w (gaugedPackingRadiusRatio_tsum_ne_top φ α hα hst)
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hM)

end Kolmogorov.PointToSet
