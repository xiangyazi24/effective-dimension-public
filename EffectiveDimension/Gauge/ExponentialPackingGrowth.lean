/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.ExponentialGauge

/-! # Exponential packing weights on the decorated tree
Lutz–Lutz–Mayordomo, Theorem 4.2(ii), actual-diameter counterexample. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- The (2^n) disjoint balls of diameter (2/n) have weight
diverging for every exponential gauge parameter less than two.
Lutz–Lutz–Mayordomo, Theorem 4.2(ii), counterexample. -/
theorem exponentialGauge_packing_growth (s : PositiveGaugeIndex) (hs : s.1 < 2) :
    Tendsto (fun n : ℕ => (2 : ℝ≥0∞)^n *
      (exponentialGauge.gaugeAt s).weight (ENNReal.ofReal (2 / (n:ℝ))))
      atTop (𝓝 ⊤) := by
  let a := 1-s.1/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop := hnat.const_mul_atTop ha
  have h := ENNReal.tendsto_ofReal_atTop.comp
    ((tendsto_rpow_atTop_of_base_gt_one (2:ℝ) (by norm_num)).comp hmul)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_def]
  rw [exponentialGauge_weight_ofReal s (by positivity),
    ← (show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num),
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 2
  dsimp [a]
  field_simp
  ring

end Kolmogorov.PointToSet
