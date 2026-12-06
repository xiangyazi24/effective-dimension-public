/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LutzLutzMayordomoSparseTree
import EffectiveDimension.Hyperspace.LutzLutzMayordomoSparsePacking
import EffectiveDimension.Hyperspace.LutzLutzMayordomoSparseHyperspace
import EffectiveDimension.Hyperspace.LutzLutzMayordomoSlowGauge

/-!
# Lutz–Lutz–Mayordomo, journal Theorem 5.6: counterexample

The base gauge need not have a precision family even when its jump
does. On the sparse cut space, the base packing mass is spread among
many distinct scales. The jump hyperspace mass is nevertheless zero.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

/-- Lutz–Lutz–Mayordomo, journal Theorem 5.6, fails on a compact metric
space even with all of the printed jump-gauge conditions. The base
packing dimension is at least one and the jump hyperspace packing
dimension is zero, for actual metric diameters in both packing measures. -/
theorem lutzLutzMayordomo_journal_theorem56_counterexample :
    TopologicalSpace.SeparableSpace SparseTree ∧
    AnalyticSet (univ : Set SparseTree) ∧
    HasPrecisionFamily (jumpGauge slowGauge) ∧
    (∀ s t : PositiveGaugeIndex, s.1 < t.1 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((jumpGauge slowGauge).gaugeAt t).weight (ENNReal.ofReal (2 * r)) ≤
        ENNReal.ofReal C * ((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal r)) ∧
    (∀ s : PositiveGaugeIndex, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal r)).toReal ≤
        C / Real.log (Real.log r⁻¹)) ∧
    1 ≤ actualGaugePackingDimension slowGauge (univ : Set SparseTree) ∧
    actualGaugePackingDimension (jumpGauge slowGauge) (hyperspaceOver (univ : Set SparseTree)) = 0 := by
  refine ⟨inferInstance, isClosed_univ.analyticSet, slowGauge_jump_precision, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    refine ⟨1, one_pos, ?_⟩
    simpa using slowGauge_jump_cross_scale s t hst
  · intro s
    exact ⟨1, slowGauge_jump_loglog s⟩
  · exact sparseTree_packingDimension_ge_one slowGauge sparseTree_ultrametric
      sparseTree_packing slowGauge_dyadic_progression_sum
  · exact sparseHyperspace_jumpPackingDimension_eq_zero slowGauge
      sparseTree_cover slowGauge_jump_dyadic_small

/-- The strict reverse inequality in the compact counterexample to
Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem lutzLutzMayordomo_journal_theorem56_false :
    ¬ actualGaugePackingDimension slowGauge (univ : Set SparseTree) ≤
      actualGaugePackingDimension (jumpGauge slowGauge) (hyperspaceOver (univ : Set SparseTree)) := by
  obtain ⟨_, _, _, _, _, hbase, hjump⟩ := lutzLutzMayordomo_journal_theorem56_counterexample
  rw [hjump]
  exact fun h => (not_le_of_gt (show (0 : ℝ≥0∞) < 1 by norm_num)) (hbase.trans h)


end

end Kolmogorov.PointToSet
