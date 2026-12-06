/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- Open-set Portmanteau for finite (not necessarily probability)
measures, using bounded continuous tests from below. -/
theorem finiteMeasure_le_liminf_open_of_tendsto
    [HasOuterApproxClosed Y] {mLim : FiniteMeasure Y} {mSeq : ℕ → FiniteMeasure Y}
    (hweak : Tendsto mSeq atTop (𝓝 mLim)) {U : Set Y} (hU : IsOpen U) :
    (mLim : Measure Y) U ≤ liminf (fun n => (mSeq n : Measure Y) U) atTop := by
  let hc := hU.isClosed_compl
  let g (m : ℕ) : Y →ᵇ ℝ≥0 :=
    ⟨⟨fun y => 1 - hc.apprSeq m y,
      continuous_const.sub (hc.apprSeq m).continuous⟩,
      ⟨1, fun y z => by
        rw [NNReal.dist_eq, abs_le]
        constructor <;> linarith [show (↑(1 - hc.apprSeq m y) : ℝ) ≤ 1 by exact_mod_cast tsub_le_self,
          show (↑(1 - hc.apprSeq m z) : ℝ) ≤ 1 by exact_mod_cast tsub_le_self,
          NNReal.coe_nonneg (1 - hc.apprSeq m y), NNReal.coe_nonneg (1 - hc.apprSeq m z)]⟩⟩
  have hg1 (m : ℕ) (y : Y) : g m y ≤ 1 := tsub_le_self
  have hg0 (m : ℕ) {y : Y} (hy : y ∉ U) : g m y = 0 := by
    change 1 - hc.apprSeq m y = 0
    rw [HasOuterApproxClosed.apprSeq_apply_eq_one hc m hy, tsub_self]
  have hgLim : Tendsto (fun m y => g m y) atTop (𝓝 (U.indicator fun _ => (1 : ℝ≥0))) := by
    rw [tendsto_pi_nhds]
    intro y
    by_cases hy : y ∈ U
    · have hz := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hc)) y
      have hz' : Tendsto (fun m => hc.apprSeq m y) atTop (𝓝 0) := by simpa [hy] using hz
      simpa [g, hy] using (tendsto_const_nhds.sub hz' (a := (1 : ℝ≥0)))
    · simpa only [hg0 _ hy, indicator_of_notMem hy] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0)) atTop (𝓝 0))
  have hlim := measure_of_cont_bdd_of_tendsto_indicator (mLim : Measure Y) hU.measurableSet g hg1 hgLim
  apply le_of_tendsto' hlim
  intro m
  have ht := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hweak) (g m)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [← lintegral_indicator_one hU.measurableSet]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    change (↑(g m y) : ℝ≥0∞) ≤ 1
    exact_mod_cast hg1 m y
  · simp [hy, hg0 m hy]

end Kolmogorov.PointToSet

