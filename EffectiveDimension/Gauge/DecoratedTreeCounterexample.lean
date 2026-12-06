/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedBinaryTree
import EffectiveDimension.Gauge.DecoratedTreeMass
import EffectiveDimension.Gauge.ExponentialPoint

/-! # A precision family without the Hausdorff point-to-set reverse
Lutz–Lutz–Mayordomo (2023), printed Theorem 4.1, actual diameters. -/

namespace Kolmogorov.PointToSet

open scoped ENNReal Topology
open MeasureTheory

noncomputable local instance : MeasurableSpace EffectiveDimension.DecoratedBinaryTree.Space := borel _
local instance : BorelSpace EffectiveDimension.DecoratedBinaryTree.Space := ⟨rfl⟩

/-- The ends of the decorated binary tree have lower exponential
gauged point dimension at most one in every oracle.
Lutz–Lutz–Mayordomo, Theorem 4.1, counterexample. -/
theorem decoratedTree_gaugedPointDimension_le_one
    (A : Set ℕ) (x : ℕ → Bool) :
    gaugedPointDimension EffectiveDimension.DecoratedBinaryTree.presentation
      exponentialGauge A (EffectiveDimension.DecoratedBinaryTree.leaf x) ≤ 1 := by
  open EffectiveDimension.DecoratedBinaryTree in
  exact gaugedPointDimension_exponential_le_one_of_prefix presentation A (leaf x)
    name name_computable (vertexPrefix x) (vertexPrefix_length x) (dist_named_prefix_leaf x)

/-- Every end has vanishing exponential mass at all small radii for
each index greater than one. Lutz–Lutz–Mayordomo, Theorem 4.2(ii),
counterexample strong point bound. -/
theorem decoratedTree_exponentialPointMass_tendsto_zero
    (A : Set ℕ) (x : ℕ → Bool) (s : PositiveGaugeIndex) (hs : 1 < s.1) :
    Filter.Tendsto (gaugedPointMass EffectiveDimension.DecoratedBinaryTree.presentation
      exponentialGauge A (EffectiveDimension.DecoratedBinaryTree.leaf x) s)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  open EffectiveDimension.DecoratedBinaryTree in
  exact exponentialPointMass_tendsto_zero_of_prefix presentation A (leaf x)
    name name_computable (vertexPrefix x) (vertexPrefix_length x) (dist_named_prefix_leaf x) s hs

/-- The ends have actual-diameter gauged Hausdorff dimension at least two.
Lutz–Lutz–Mayordomo, Theorem 4.1, counterexample classical bound. -/
theorem decoratedTree_two_le_gaugedHausdorffDimension :
    (2 : ℝ≥0∞) ≤ gaugedHausdorffDimension exponentialGauge
      (Set.range EffectiveDimension.DecoratedBinaryTree.leaf) := by
  open EffectiveDimension.DecoratedBinaryTree in
    have h := binaryEnds_le_gaugedHausdorffDimension leaf exponentialGauge
      ⟨2,by norm_num⟩
      (fun a b n hab hne => by
        rw [dist_leaf_leaf_of_first_diff a b n hab hne]
        unfold height
        ring_nf
        exact le_rfl)
      (fun k => (exponentialGauge_weight_two_div k).ge)
    norm_num at h ⊢
    exact h

/-- The printed precision-family-only Hausdorff reverse is false.
This counterexample is for actual diameters and radius-based point
precision. Lutz–Lutz–Mayordomo, Theorem 4.1. -/
theorem decoratedTree_gaugedHausdorff_counterexample :
    HasPrecisionFamily exponentialGauge ∧
      (∀ A : Set ℕ,
        (⨆ x ∈ Set.range EffectiveDimension.DecoratedBinaryTree.leaf,
          gaugedPointDimension EffectiveDimension.DecoratedBinaryTree.presentation exponentialGauge A x)
        < gaugedHausdorffDimension exponentialGauge
          (Set.range EffectiveDimension.DecoratedBinaryTree.leaf)) := by
  refine ⟨exponentialGauge_hasPrecisionFamily,?_⟩
  intro A
  have h : (⨆ x ∈ Set.range EffectiveDimension.DecoratedBinaryTree.leaf,
      gaugedPointDimension EffectiveDimension.DecoratedBinaryTree.presentation exponentialGauge A x) ≤ (1 : ℝ≥0∞) := by
    refine iSup₂_le ?_
    rintro _ ⟨y,rfl⟩
    exact decoratedTree_gaugedPointDimension_le_one A y
  exact h.trans_lt ((by norm_num : (1:ℝ≥0∞) < 2).trans_le decoratedTree_two_le_gaugedHausdorffDimension)

end Kolmogorov.PointToSet
