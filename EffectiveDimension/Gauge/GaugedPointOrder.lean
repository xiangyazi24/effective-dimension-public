/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedPointToSetLower

/-! # Comparing lower point information at different gauge indices -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Increasing the gauge index preserves vanishing lower point mass.
This uses cross-parameter little-o, as in Lutz–Lutz–Mayordomo (2023), §3. -/
theorem gaugedPointZero_mono_index
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ) (x : X)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hs : GaugedPointZero P φ A x s) :
    GaugedPointZero P φ A x t := by
  have hf : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] (0 : ℝ))
      (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ)) |>.mono_left nhdsWithin_le_nhds)
  have h := hf.eventually (φ.little_o s t hst 1 (by norm_num))
  have hm : gaugedPointMass P φ A x t ≤ᶠ[𝓝[>] (0 : ℝ)]
      gaugedPointMass P φ A x s := by
    filter_upwards [h] with r hr
    have hw : (φ.gaugeAt t).weight (ENNReal.ofReal r) ≤
        (φ.gaugeAt s).weight (ENNReal.ofReal r) := by simpa using hr
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  unfold GaugedPointZero at hs ⊢
  exact le_antisymm ((liminf_le_liminf hm).trans_eq hs) bot_le

/-- Every index above the lower gauged point dimension has vanishing
lower point mass, by the infimum definition and gauge separation.
Lutz–Lutz–Mayordomo (2023), §§3–4. -/
theorem gaugedPointZero_of_dimension_lt
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ) (x : X)
    (t : PositiveGaugeIndex)
    (ht : gaugedPointDimension P φ A x < ENNReal.ofReal t.1) :
    GaugedPointZero P φ A x t := by
  have hex : ∃ s : PositiveGaugeIndex, GaugedPointZero P φ A x s ∧
      ENNReal.ofReal s.1 < ENNReal.ofReal t.1 := by
    by_contra! h
    exact (not_le_of_gt ht) (le_iInf fun s => le_iInf fun hs => h s hs)
  obtain ⟨s, hs, hst⟩ := hex
  apply gaugedPointZero_mono_index P φ A x ?_ hs
  exact lt_of_not_ge fun h => (not_le_of_gt hst) (ENNReal.ofReal_le_ofReal h)

end Kolmogorov.PointToSet
