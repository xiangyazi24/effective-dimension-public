/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.JumpGauge

/-!
# The jump of an arbitrary gauge family

The jump gauge is little-o of the original gauge at each fixed
parameter. Since gauge weights take values in the extended
nonnegative reals, the statement is expressed by the limit of their
quotient at radius zero.

Reference: Lutz, Lutz, and Mayordomo, *Extending the Reach of the
Point-to-Set Principle*, Lemma 3.4.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- For every gauge family and every positive parameter, the quotient
of the jump weight by the original weight tends to zero as the radius
tends to zero. This is the quotient-limit formulation of little-o
for extended nonnegative gauge weights. Lutz–Lutz–Mayordomo, Lemma 3.4. -/
theorem jumpGauge_isLittleO
    (φ : GaugeFamily) (s : PositiveGaugeIndex) :
    Tendsto
      (fun r : ℝ≥0∞ =>
        ((jumpGauge φ).gaugeAt s).weight r /
          (φ.gaugeAt s).weight r)
      (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨c, hc, hce⟩ :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hc' : 0 < c := by exact_mod_cast hc
  filter_upwards [jumpGauge_little_o φ s c hc'] with r hr
  exact (ENNReal.div_le_of_le_mul hr).trans hce.le

end Kolmogorov.PointToSet
