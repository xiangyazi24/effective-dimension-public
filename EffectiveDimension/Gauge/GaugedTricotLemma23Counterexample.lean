/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreePackingCounterexample
import EffectiveDimension.Gauge.GaugedTricotLemma23

/-!
# Lutz–Lutz–Mayordomo, Lemma 2.3(2): a decorated-tree counterexample

Depth-k prefix vertices cover the binary ends at every radius greater
than their remaining height. The resulting exponential upper Minkowski
index is at most one, whereas actual-diameter packing dimension is at least two.
-/

namespace Kolmogorov.PointToSet

open EffectiveDimension.DecoratedBinaryTree Filter Metric
open scoped Topology ENNReal

/-- For Lutz–Lutz–Mayordomo, Lemma 2.3(2), depth-k vertices give a cover
of the ends by at most 2^k open balls of radius greater than height k. -/
theorem decoratedTree_openBallCoveringNumber_le (k : ℕ) {r : ℝ}
    (hr : height k < r) :
    openBallCoveringNumber (Set.range leaf) r ≤ (2 : ℝ≥0∞) ^ k := by
  classical
  let center : (Fin k → Bool) → Space := fun w => node (List.ofFn w)
  have hcover : Set.range leaf ⊆ ⋃ c ∈ Set.range center, ball c r := by
    rintro _ ⟨x, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨center (fun i => x i), ⟨_, rfl⟩, ?_⟩
    change dist (leaf x) (node (vertexPrefix x k)) < r
    rw [dist_leaf_prefix]
    exact hr
  have hcard : (Set.range center).encard ≤ ((2 ^ k : ℕ) : ℕ∞) := by
    calc
      (Set.range center).encard ≤ (Set.univ : Set (Fin k → Bool)).encard := by
        rw [← Set.image_univ]
        exact Set.encard_image_le center _
      _ = _ := by simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  unfold openBallCoveringNumber
  refine (iInf_le_of_le (Set.range center) (iInf_le _ hcover)).trans ?_
  exact_mod_cast hcard

/-- Lutz–Lutz–Mayordomo, Lemma 2.3(2): the upper Minkowski covering mass
of the decorated-tree ends tends to zero at every exponential index above one. -/
theorem decoratedTree_exponentialCoveringMass_tendsto_zero
    (s : PositiveGaugeIndex) (hs : 1 < s.1) :
    Tendsto (fun r : ℝ => openBallCoveringNumber (Set.range leaf) r *
      (exponentialGauge.gaugeAt s).weight (ENNReal.ofReal r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun r : ℝ => -(s.1 - 1) * r⁻¹) (𝓝[>] (0 : ℝ)) atBot := by
    simpa only [Function.comp_def, neg_mul] using
      (tendsto_neg_atTop_atBot.comp (hinv.const_mul_atTop (sub_pos.mpr hs)))
  have hdecay : Tendsto (fun r : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (-(s.1 - 1) * r⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_rpow_atBot_of_base_gt_one (2 : ℝ) (by norm_num)).comp hneg)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    let k := ⌊r⁻¹⌋₊
    have hk : (k : ℝ) ≤ r⁻¹ := Nat.floor_le (inv_nonneg.mpr hp.le)
    have hk' : r⁻¹ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc : height k < r := by
      unfold height
      apply (div_lt_iff₀ (by positivity)).2
      have H := mul_lt_mul_of_pos_right hk' hp
      rwa [inv_mul_cancel₀ hp.ne', mul_comm] at H
    calc
      _ ≤ (2 : ℝ≥0∞) ^ k * (exponentialGauge.gaugeAt s).weight (ENNReal.ofReal r) :=
        mul_le_mul' (decoratedTree_openBallCoveringNumber_le k hc) le_rfl
      _ ≤ _ := by
        rw [exponentialGauge_weight_ofReal s hp,
          ← (show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num),
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [div_eq_mul_inv]
        linarith only [hk]

/-- Lutz–Lutz–Mayordomo, Lemma 2.3(2): the exponential upper gauged
Minkowski dimension of the binary ends is at most one. -/
theorem decoratedTree_gaugedUpperMinkowskiDimension_le_one :
    gaugedUpperMinkowskiDimension exponentialGauge (Set.range leaf) ≤ 1 := by
  apply le_of_not_gt
  intro h
  obtain ⟨s, _, hs₁, hsD⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hs : 1 < s := by
    by_contra! hle
    exact (not_le_of_gt hs₁) (by simpa using ENNReal.ofReal_le_ofReal hle)
  let S : PositiveGaugeIndex := ⟨s, by linarith⟩
  have hzero := (decoratedTree_exponentialCoveringMass_tendsto_zero S hs).limsup_eq
  rw [gaugedUpperMinkowskiDimension_eq] at hsD
  exact (not_le_of_gt hsD) (iInf_le_of_le S (iInf_le_of_le hzero le_rfl))

/-- Lutz–Lutz–Mayordomo, Lemma 2.3(2): the decorated-tree ends have
countable-cover Minkowski index at most one and packing dimension at least two,
despite the existence of a precision family for the exponential gauge. -/
theorem decoratedTree_lemma23_part2_counterexample :
    HasPrecisionFamily exponentialGauge ∧
      coverUpperMinkowskiIndex exponentialGauge (Set.range leaf) ≤ 1 ∧
      (2 : ℝ≥0∞) ≤ actualGaugePackingDimension exponentialGauge (Set.range leaf) := by
  refine ⟨exponentialGauge_hasPrecisionFamily, ?_, decoratedTree_two_le_actualGaugePackingDimension⟩
  unfold coverUpperMinkowskiIndex
  refine iInf_le_of_le (fun _ : ℕ => Set.range leaf) (iInf_le_of_le ?_ ?_)
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨0, hx⟩
  · exact iSup_le fun _ => decoratedTree_gaugedUpperMinkowskiDimension_le_one

/-- Lutz–Lutz–Mayordomo, Lemma 2.3(2), as printed for arbitrary metric
spaces, is false. -/
theorem lutzLutzMayordomo_lemma23_part2_printed_false :
    ¬ (∀ (X : Type) [MetricSpace X] (φ : GaugeFamily), HasPrecisionFamily φ →
      ∀ E : Set X, actualGaugePackingDimension φ E ≤ coverUpperMinkowskiIndex φ E) := by
  intro h
  obtain ⟨hprecision, hM, hP⟩ := decoratedTree_lemma23_part2_counterexample
  have hle := h Space exponentialGauge hprecision (Set.range leaf)
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (hP.trans (hle.trans hM))


end Kolmogorov.PointToSet
