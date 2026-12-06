/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreeCounterexample
import EffectiveDimension.Gauge.DecoratedTreePacking
import EffectiveDimension.Gauge.ExponentialPackingGrowth
import EffectiveDimension.Gauge.GaugedStrongPoint

/-! # A precision family without the packing point-to-set reverse
Lutz–Lutz–Mayordomo (2023), printed Theorem 4.2(ii), actual diameters. -/

namespace Kolmogorov.PointToSet

open Metric
open scoped ENNReal Topology

/-- The actual-diameter packing dimension of the binary ends is at
least two at the exponential gauge. Lutz–Lutz–Mayordomo, Theorem 4.2(ii),
counterexample classical bound. -/
theorem decoratedTree_two_le_actualGaugePackingDimension :
    (2 : ℝ≥0∞) ≤ actualGaugePackingDimension exponentialGauge
      (Set.range EffectiveDimension.DecoratedBinaryTree.leaf) := by
  open EffectiveDimension.DecoratedBinaryTree in
    apply binaryEnds_le_actualGaugePackingDimension exponentialGauge leaf
    · intro a b n hab hne
      rw [dist_leaf_leaf_of_first_diff a b n hab hne, height, mul_div]
      simp
    · intro a r hr hr1
      have htop : ediam (ball (leaf a) r) ≠ ⊤ := isBounded_ball.ediam_ne_top
      rw [← ENNReal.ofReal_toReal htop, ← Metric.diam, diam_ball_leaf a hr hr1.le]
    · exact exponentialGauge_packing_growth

/-- Every end has strong exponential-gauged point dimension at most
one in every oracle. Lutz–Lutz–Mayordomo, Theorem 4.2(ii),
counterexample point bound. -/
theorem decoratedTree_gaugedStrongPointDimension_le_one (A : Set ℕ) (x : ℕ → Bool) :
    gaugedStrongPointDimension EffectiveDimension.DecoratedBinaryTree.presentation
      exponentialGauge A (EffectiveDimension.DecoratedBinaryTree.leaf x) ≤ 1 := by
  apply le_of_not_gt
  intro h
  obtain ⟨s,hs₀,hs₁,hsD⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hs : 1 < s := by
    by_contra! hle
    have hh := ENNReal.ofReal_le_ofReal hle
    exact (not_le_of_gt hs₁) (by simpa using hh)
  let S : PositiveGaugeIndex := ⟨s, by linarith⟩
  have hu := decoratedTree_exponentialPointMass_tendsto_zero A x S hs
  exact (not_le_of_gt hsD) (gaugedStrongPointDimension_le_of_tendsto _ _ _ _ S hu)

/-- The printed precision-family-only packing reverse is false with
actual diameters. Lutz–Lutz–Mayordomo, Theorem 4.2(ii). -/
theorem decoratedTree_gaugedPacking_counterexample :
    HasPrecisionFamily exponentialGauge ∧
      (∀ A : Set ℕ,
        (⨆ x ∈ Set.range EffectiveDimension.DecoratedBinaryTree.leaf,
          gaugedStrongPointDimension EffectiveDimension.DecoratedBinaryTree.presentation exponentialGauge A x)
        < actualGaugePackingDimension exponentialGauge
          (Set.range EffectiveDimension.DecoratedBinaryTree.leaf)) := by
  refine ⟨exponentialGauge_hasPrecisionFamily, ?_⟩
  intro A
  have h : (⨆ x ∈ Set.range EffectiveDimension.DecoratedBinaryTree.leaf,
      gaugedStrongPointDimension EffectiveDimension.DecoratedBinaryTree.presentation exponentialGauge A x) ≤ (1 : ℝ≥0∞) := by
    refine iSup₂_le ?_
    rintro _ ⟨y,rfl⟩
    exact decoratedTree_gaugedStrongPointDimension_le_one A y
  exact h.trans_lt ((by norm_num : (1:ℝ≥0∞) < 2).trans_le decoratedTree_two_le_actualGaugePackingDimension)

end Kolmogorov.PointToSet
