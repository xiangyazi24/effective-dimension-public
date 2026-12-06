/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreeCounterexample

/-! # The exact Hausdorff dimension of the decorated tree's ends
Lutz–Lutz–Mayordomo, Theorem 4.1, actual-diameter counterexample. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric EffectiveDimension.DecoratedBinaryTree
open scoped Topology ENNReal BigOperators

noncomputable local instance : MeasurableSpace Space := borel _
local instance : BorelSpace Space := ⟨rfl⟩

private theorem decoratedTree_height_step (k : ℕ) : height (k+1) < height k := by
  unfold height
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private theorem decoratedTree_ediam_ball_le (x : Space) {r : ℝ} :
    ediam (ball x r) ≤ ENNReal.ofReal (2*r) := by
  apply ediam_le_iff.mpr
  intro a ha b hb
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := dist_triangle a x b
  rw [dist_comm x b] at h
  linarith only [h, Metric.mem_ball.mp ha, Metric.mem_ball.mp hb]

private theorem decoratedTree_hausdorffMeasure_zero (s : PositiveGaugeIndex) (hs : 2 < s.1) :
    gaugedHausdorffMeasure exponentialGauge s (Set.range leaf) = 0 := by
  let R (k : ℕ) := 2 * height k
  let I (k : ℕ) := Fin (k+1) → Bool
  let U (k : ℕ) (b : I k) := ball (node (List.ofFn b)) (height k)
  have hR : Tendsto (fun k => ENNReal.ofReal (R k)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    have h' : Tendsto R atTop (𝓝 0) := by simpa [R,height] using h
    simpa using ENNReal.tendsto_ofReal h'
  have hcover (k : ℕ) : Set.range leaf ⊆ ⋃ b, U k b := by
    rintro _ ⟨x,rfl⟩
    refine Set.mem_iUnion.mpr ⟨fun i => x i,?_⟩
    change dist (leaf x) (node (vertexPrefix x (k+1))) < height k
    rw [dist_leaf_prefix]
    exact decoratedTree_height_step k
  have hdiam (k : ℕ) (b : I k) : ediam (U k b) ≤ ENNReal.ofReal (R k) :=
    decoratedTree_ediam_ball_le _
  have hmeasure := Measure.mkMetric_le_liminf_sum (Set.range leaf) (fun k => ENNReal.ofReal (R k))
    hR U (Eventually.of_forall hdiam) (Eventually.of_forall hcover) (exponentialGauge.gaugeAt s).weight
  change gaugedHausdorffMeasure exponentialGauge s (Set.range leaf) ≤ _ at hmeasure
  let a : ℝ := s.1/2-1
  have ha : 0 < a := by dsimp [a]; linarith
  have hv : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun k : ℕ => -a*((k:ℝ)+1)) atTop atBot := by
    simpa only [Function.comp_def,neg_mul] using (tendsto_neg_atTop_atBot.comp (hv.const_mul_atTop ha))
  have hmass := ENNReal.tendsto_ofReal
    ((tendsto_rpow_atBot_of_base_gt_one (2:ℝ) (by norm_num)).comp hw)
  have hsum (k : ℕ) :
      ∑ b : I k, (exponentialGauge.gaugeAt s).weight (ediam (U k b)) ≤
        ENNReal.ofReal ((2:ℝ)^(-a*((k:ℝ)+1))) := by
    calc
      _ ≤ ∑ _b : I k, (exponentialGauge.gaugeAt s).weight (ENNReal.ofReal (R k)) :=
        Finset.sum_le_sum fun b _ => (exponentialGauge.gaugeAt s).mono (hdiam k b)
      _ = _ := by
        have hCard : Fintype.card (I k) = 2^(k+1) := by simp [I]
        rw [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          exponentialGauge_weight_ofReal s (by dsimp [R,height]; positivity),
          ← (show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num),
          ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 2
        dsimp [a,R,height]
        push_cast
        field_simp
        ring
  have hmass' : Tendsto
      (fun k => ∑ b : I k, (exponentialGauge.gaugeAt s).weight (ediam (U k b)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞))) _ (fun _ => bot_le) hsum
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hmass
  exact le_antisymm (hmeasure.trans_eq hmass'.liminf_eq) bot_le

/-- The decorated binary ends have actual-diameter exponential-gauged
Hausdorff dimension exactly two. Lutz–Lutz–Mayordomo, printed
Theorem 4.1, counterexample. -/
theorem decoratedTree_gaugedHausdorffDimension_eq_two :
    gaugedHausdorffDimension exponentialGauge (Set.range leaf) = 2 := by
  refine le_antisymm ?_ decoratedTree_two_le_gaugedHausdorffDimension
  by_contra! h
  obtain ⟨s,hs₀,hs,hs'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hs₂ : (2:ℝ) < s := by
    by_contra! hn
    exact (not_le_of_gt hs) (by simpa using ENNReal.ofReal_le_ofReal hn)
  let t : PositiveGaugeIndex := ⟨s,by linarith⟩
  exact (not_le_of_gt hs') (gaugedHausdorffDimension_le_of_zero exponentialGauge _ t
    (decoratedTree_hausdorffMeasure_zero t hs₂))

end Kolmogorov.PointToSet
