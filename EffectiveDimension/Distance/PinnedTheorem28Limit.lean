/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

noncomputable section

/-- If for every ε > 0 the complexity K^A_r(x) at dyadic precision r is
eventually at least (b - ε) r, then the lower dimension of x relative to
A is at least b. -/
theorem pinnedDyadicLowerDimension_of_eventual
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ)
    (x : X) (b : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      (b - ε) * (r : ℝ) ≤
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal b ≤ (staticPointDimensions P A x).1 := by
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [dimension_along_scales P A x dyadicRadius dyadicRadius_pos hz
    tendsto_log_dyadicRadius_succ_div]
  let S : ℝ≥0∞ := liminf
    (fun r : ℕ => normalizedPrecisionComplexity P A x (dyadicRadius r)) atTop
  have hsub (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (b - ε) ≤ S := by
    obtain ⟨N, hN⟩ := h ε hε
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with r hr hr1
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr1]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (by exact_mod_cast hr1 : (0 : ℝ) < r)).mpr (hN r hr)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have ht : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (b - δ n))
      atTop (𝓝 (ENNReal.ofReal b)) := by
    exact ENNReal.continuous_ofReal.tendsto b |>.comp (by simpa using ht.const_sub b)
  exact le_of_tendsto' hb (fun n => hsub (δ n) (hδ n))

/-- If b lies strictly below the lower dimension of x relative to A,
then K^A_r(x) ≥ b r for all sufficiently large dyadic precisions r. -/
theorem pinnedDyadicEventually_of_dimension_gt
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    {b : ℝ}
    (h : ENNReal.ofReal b < (staticPointDimensions P A x).1) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → b * (r : ℝ) ≤
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) := by
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [dimension_along_scales P A x dyadicRadius dyadicRadius_pos hz
    tendsto_log_dyadicRadius_succ_div] at h
  have H : ∀ᶠ r : ℕ in atTop,
      ENNReal.ofReal b < normalizedPrecisionComplexity P A x (dyadicRadius r) :=
    eventually_lt_of_lt_liminf h (by isBoundedDefault)
  apply eventually_atTop.mp
  filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with r hr hr1
  rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr1] at hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  exact (le_div_iff₀ hrpos).mp (le_of_not_gt fun hbad =>
    (not_le_of_gt hr) (ENNReal.ofReal_le_ofReal hbad.le))


end

end Kolmogorov.PointToSet
