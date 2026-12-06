/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exponential gauges and reciprocal precisions
This is the gauge family of the actual-diameter counterexample to
the precision-family-only reverse of Lutz–Lutz–Mayordomo, Theorem 4.1. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal NNReal
noncomputable section

private def exponentialGaugeWeight (s : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = 0 then 0 else if r = ⊤ then ⊤ else ENNReal.ofReal ((2 : ℝ) ^ (-s / r.toReal))

private theorem exponentialGaugeWeight_finite (s : ℝ) (r : ℝ≥0∞)
    (hr : 0 < r) (hf : r < ⊤) :
    exponentialGaugeWeight s r = ENNReal.ofReal ((2 : ℝ) ^ (-s / r.toReal)) := by
  simp only [exponentialGaugeWeight, ite_eq_right hr.ne', ite_eq_right hf.ne]

private theorem exponentialGaugeWeight_mono (s : ℝ) (hs : 0 < s) :
    Monotone (exponentialGaugeWeight s) := by
  intro a b hab
  by_cases hb : b = ⊤
  · simp [hb, exponentialGaugeWeight]
  by_cases ha : a = 0
  · simp [ha, exponentialGaugeWeight]
  have ha' : a < ⊤ := hab.trans_lt (lt_top_iff_ne_top.mpr hb)
  have hb' : 0 < b := (pos_iff_ne_zero.mpr ha).trans_le hab
  have hap := ENNReal.toReal_pos ha ha'.ne
  have hab' := ENNReal.toReal_mono hb hab
  rw [exponentialGaugeWeight_finite s a (pos_iff_ne_zero.mpr ha) ha',
    exponentialGaugeWeight_finite s b hb' (lt_top_iff_ne_top.mpr hb)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := div_le_div_of_nonneg_left hs.le hap hab'
  simpa only [neg_div] using neg_le_neg h

private theorem exponentialGauge_nhds_zero :
    𝓝 (0 : ℝ≥0∞) = 𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0 := by
  have hset : Set.Ici (0 : ℝ≥0∞) = Set.univ := by ext r; simp
  have hge : 𝓝[≥] (0 : ℝ≥0∞) = 𝓝 (0 : ℝ≥0∞) := by
    rw [hset, nhdsWithin_univ]
  rw [← hge, ← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton]

private theorem exponentialGauge_right_finite :
    ∀ᶠ r : ℝ≥0∞ in 𝓝[>] (0 : ℝ≥0∞), r ≠ ⊤ :=
  by
    have h : ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞), r ≠ ⊤ :=
      ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
    exact h.filter_mono nhdsWithin_le_nhds

private theorem exponentialGauge_right_toReal :
    Tendsto ENNReal.toReal (𝓝[>] (0 : ℝ≥0∞)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin, exponentialGauge_right_finite] with r hr htop
    exact ENNReal.toReal_pos hr.ne' htop

private theorem exponentialGauge_continuousAt_zero (s : ℝ) (hs : 0 < s) :
    ContinuousAt (exponentialGaugeWeight s) 0 := by
  have hi := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp exponentialGauge_right_toReal
  have hp : Tendsto (fun r : ℝ≥0∞ => -(s * r.toReal⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (hi.const_mul_atTop hs)
  have he : Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal ((2 : ℝ) ^ (-(s*r.toReal⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_rpow_atBot_of_base_gt_one (2 : ℝ) (by norm_num)).comp hp)
  have hright : Tendsto (exponentialGaugeWeight s) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := by
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin, exponentialGauge_right_finite] with r hr ht
    have hpos : (0 : ℝ≥0∞) < r := hr
    simp [exponentialGaugeWeight, hpos.ne', ht, div_eq_mul_inv, neg_mul]
  have hpure : Tendsto (exponentialGaugeWeight s) (pure (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa [exponentialGaugeWeight] using (tendsto_pure_nhds (exponentialGaugeWeight s) 0)
  change Tendsto (exponentialGaugeWeight s) (𝓝 (0 : ℝ≥0∞)) (𝓝 (exponentialGaugeWeight s 0))
  rw [show exponentialGaugeWeight s 0 = 0 by simp [exponentialGaugeWeight]]
  have hsup : Tendsto (exponentialGaugeWeight s)
      (𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0) (𝓝 0) := tendsto_sup.mpr ⟨hright,hpure⟩
  rwa [← exponentialGauge_nhds_zero] at hsup

private theorem exponentialGauge_continuousAt_finite (s : ℝ) (hs : 0 < s)
    (r : ℝ≥0∞) (hr : r < ⊤) : ContinuousAt (exponentialGaugeWeight s) r := by
  by_cases h0 : r = 0
  · simpa only [h0] using exponentialGauge_continuousAt_zero s hs
  have hrp := ENNReal.toReal_pos h0 hr.ne
  have hp : ContinuousAt (fun x : ℝ≥0∞ => -s / x.toReal) r :=
    continuousAt_const.div (ENNReal.continuousAt_toReal hr.ne) hrp.ne'
  have he : ContinuousAt (fun x : ℝ≥0∞ => ENNReal.ofReal ((2 : ℝ) ^ (-s / x.toReal))) r :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.comp hp)
  apply he.congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (by simpa using h0),
    ENNReal.isOpen_ne_top.mem_nhds hr.ne] with x hx hxt
  simp [exponentialGaugeWeight, show x ≠ (0 : ℝ≥0∞) from hx, hxt]

private theorem exponentialGauge_little_o (s t : PositiveGaugeIndex) (hst : s.1 < t.1)
    (c : ℝ≥0) (hc : 0 < c) :
    exponentialGaugeWeight t.1 ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * exponentialGaugeWeight s.1 r) := by
  have hpos : 0 < t.1-s.1 := sub_pos.mpr hst
  have hc' : exponentialGaugeWeight (t.1-s.1) 0 < (c : ℝ≥0∞) := by
    simpa [exponentialGaugeWeight] using (show (0 : ℝ≥0∞) < c by exact_mod_cast hc)
  have hsmall := (exponentialGauge_continuousAt_zero _ hpos).tendsto.eventually (Iio_mem_nhds hc')
  have hright : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0,
      exponentialGaugeWeight t.1 r ≤ (c : ℝ≥0∞) * exponentialGaugeWeight s.1 r := by
    filter_upwards [self_mem_nhdsWithin, exponentialGauge_right_finite,
      hsmall.filter_mono nhdsWithin_le_nhds] with r hr ht hsmall'
    have heq : exponentialGaugeWeight t.1 r =
        exponentialGaugeWeight (t.1-s.1) r * exponentialGaugeWeight s.1 r := by
      rw [exponentialGaugeWeight_finite _ r hr (lt_top_iff_ne_top.mpr ht),
        exponentialGaugeWeight_finite _ r hr (lt_top_iff_ne_top.mpr ht),
        exponentialGaugeWeight_finite _ r hr (lt_top_iff_ne_top.mpr ht), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
    rw [heq]
    gcongr
  have hpure : ∀ᶠ r : ℝ≥0∞ in pure 0,
      exponentialGaugeWeight t.1 r ≤ (c : ℝ≥0∞) * exponentialGaugeWeight s.1 r := by
    simp [exponentialGaugeWeight]
  rw [exponentialGauge_nhds_zero]
  exact Filter.eventually_sup.mpr ⟨hright,hpure⟩

/-- The family (r mapsto 2^{-s/r}), extended by zero at zero and top
at infinite radius. Counterexample gauge for Lutz–Lutz–Mayordomo,
Theorem 4.1 with actual diameters. -/
def exponentialGauge : GaugeFamily where
  gaugeAt := fun s => {
    weight := exponentialGaugeWeight s.1
    zero := by simp [exponentialGaugeWeight]
    mono := exponentialGaugeWeight_mono s.1 s.2
    pos_finite := by
      intro r hr hf
      rw [exponentialGaugeWeight_finite _ _ hr hf]
      exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩
    continuous_finite := fun r hr => (exponentialGauge_continuousAt_finite s.1 s.2 r hr).continuousWithinAt
    top := by simp [exponentialGaugeWeight] }
  little_o := exponentialGauge_little_o

/-- Evaluation at a positive finite real radius. Lutz–Lutz–Mayordomo,
Theorem 4.1, counterexample gauge. -/
theorem exponentialGauge_weight_ofReal (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) :
    (exponentialGauge.gaugeAt s).weight (ENNReal.ofReal r) =
      ENNReal.ofReal ((2 : ℝ) ^ (-s.1/r)) := by
  change exponentialGaugeWeight _ _ = _
  rw [exponentialGaugeWeight_finite _ _ (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top,
    ENNReal.toReal_ofReal hr.le]

/-- The weight at diameter (2/(k+1)) at the critical parameter
two. Lutz–Lutz–Mayordomo, Theorem 4.1, binary-tree example. -/
theorem exponentialGauge_weight_two_div (k : ℕ) :
    (exponentialGauge.gaugeAt ⟨2, by norm_num⟩).weight
      (ENNReal.ofReal (2 / ((k:ℝ)+1))) = (2:ℝ≥0∞)⁻¹ ^ (k+1) := by
  have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
  rw [exponentialGauge_weight_ofReal ⟨2, by norm_num⟩ (by positivity)]
  have h : -(2:ℝ) / (2 / ((k:ℝ)+1)) = -((k+1:ℕ):ℝ) := by
    push_cast
    field_simp
  change ENNReal.ofReal ((2:ℝ)^ (-(2:ℝ) / (2/((k:ℝ)+1)))) = _
  rw [h,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.inv_pow]
  norm_num

/-- The positive rational reciprocal scale at tree depth (k).
Lutz–Lutz–Mayordomo, Theorem 4.1, counterexample precision. -/
def exponentialPrecision (k : ℕ) : ℚ := 1 / ((k:ℚ)+1)

/-- The reciprocal scales are a paper precision family for the
exponential gauge, despite failure of diameter compatibility.
Lutz–Lutz–Mayordomo, Theorem 4.1, counterexample precision. -/
def exponentialPaperPrecisionFamily : PaperPrecisionFamily exponentialGauge where
  alpha := fun _ k => exponentialPrecision k
  alpha_pos := fun _ k => by unfold exponentialPrecision; positivity
  alpha_zero := by
    intro _
    simpa [exponentialPrecision] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0))
  next_cost := by
    intro s
    refine ⟨(2:ℝ)^s.1,by positivity,Eventually.of_forall ?_⟩
    intro k
    rw [exponentialGauge_weight_ofReal s (by unfold exponentialPrecision; positivity),
      exponentialGauge_weight_ofReal s (by unfold exponentialPrecision; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    simp only [exponentialPrecision, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    simp only [div_div_eq_mul_div, div_one]
    ring
  cross_summable := by
    intro s t hst
    let q := (2:ℝ) ^ (s.1-t.1)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst)
    refine ((summable_geometric_of_lt_one hq hq').mul_left q).congr ?_
    intro k
    rw [exponentialGauge_weight_ofReal t (by unfold exponentialPrecision; positivity),
      exponentialGauge_weight_ofReal s (by unfold exponentialPrecision; positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    simp only [exponentialPrecision, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast, div_div_eq_mul_div, div_one]
    ring

/-- The exponential family satisfies existence of paper precisions.
Lutz–Lutz–Mayordomo, Theorem 4.1, counterexample. -/
theorem exponentialGauge_hasPrecisionFamily : HasPrecisionFamily exponentialGauge :=
  ⟨exponentialPaperPrecisionFamily⟩

end
end Kolmogorov.PointToSet
