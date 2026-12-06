/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.JumpGauge
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slow logarithmic gauge family for the journal hyperspace inequality

For Lutz–Lutz–Mayordomo, journal Theorem 5.6, use a base gauge whose
reciprocal at dyadic radius (2^{-n}) is
((n+1)(1+\log(n+1))^s). Its jump decays supergeometrically in (n)
but its base gauge at index one is not summable, even on arithmetic
progressions of scales.
-/

namespace Kolmogorov.PointToSet

open Filter Set Metric
open scoped Topology ENNReal NNReal

noncomputable section

private def slowLevel (r : ℝ) : ℝ := 1 + max 0 (-Real.logb 2 r)

private def slowLog (r : ℝ) : ℝ := 1 + Real.log (slowLevel r)

private def slowRate (s r : ℝ) : ℝ := slowLevel r * slowLog r ^ s

private theorem slowLevel_one_le (r : ℝ) : 1 ≤ slowLevel r := by
  unfold slowLevel
  linarith [le_max_left (0 : ℝ) (-Real.logb 2 r)]

private theorem slowLevel_pos (r : ℝ) : 0 < slowLevel r :=
  zero_lt_one.trans_le (slowLevel_one_le r)

private theorem slowLog_one_le (r : ℝ) : 1 ≤ slowLog r := by
  unfold slowLog
  linarith [Real.log_nonneg (slowLevel_one_le r)]

private theorem slowLog_pos (r : ℝ) : 0 < slowLog r :=
  zero_lt_one.trans_le (slowLog_one_le r)

private theorem slowRate_pos (s r : ℝ) : 0 < slowRate s r :=
  mul_pos (slowLevel_pos r) (Real.rpow_pos_of_pos (slowLog_pos r) s)

private theorem slowLevel_le_rate (s r : ℝ) (hs : 0 ≤ s) :
    slowLevel r ≤ slowRate s r := by
  unfold slowRate
  exact le_mul_of_one_le_right (slowLevel_pos r).le (Real.one_le_rpow (slowLog_one_le r) hs)

private theorem slowLevel_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    slowLevel b ≤ slowLevel a := by
  unfold slowLevel
  exact add_le_add_right (max_le_max_left _
    (neg_le_neg (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ha hab))) _

private theorem slowRate_antitone {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) :
    slowRate s b ≤ slowRate s a := by
  have hL := slowLevel_antitone ha hab
  have hlog : slowLog b ≤ slowLog a := by
    unfold slowLog
    exact add_le_add_right (Real.log_le_log (slowLevel_pos b) hL) _
  exact mul_le_mul hL
    (Real.rpow_le_rpow (slowLog_pos b).le hlog hs)
    (Real.rpow_nonneg (slowLog_pos b).le _) (slowLevel_pos a).le

private theorem slowLevel_continuousAt {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt slowLevel r := by
  unfold slowLevel
  exact continuousAt_const.add (continuousAt_const.max (Real.continuousAt_logb hr).neg)

private theorem slowRate_continuousAt (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (slowRate s) r := by
  have hL := slowLevel_continuousAt hr
  have hlog : ContinuousAt slowLog r :=
    continuousAt_const.add (hL.log (slowLevel_pos r).ne')
  exact hL.mul (hlog.rpow_const (Or.inl (slowLog_pos r).ne'))

private theorem slowLevel_tendsto :
    Tendsto slowLevel (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun r : ℝ => -Real.logb 2 r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_logb_nhdsGT_zero (by norm_num))
  refine tendsto_atTop_mono (fun r => ?_) h
  unfold slowLevel
  linarith [le_max_right (0 : ℝ) (-Real.logb 2 r)]

private theorem slowLog_tendsto :
    Tendsto slowLog (𝓝[>] (0 : ℝ)) atTop := by
  have h := Real.tendsto_log_atTop.comp slowLevel_tendsto
  refine tendsto_atTop_mono (fun r => ?_) h
  show Real.log (slowLevel r) ≤ 1 + Real.log (slowLevel r)
  linarith

private theorem slowRate_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (slowRate s) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_atTop_mono (fun r => slowLevel_le_rate s r hs) slowLevel_tendsto

private theorem slowRate_factor {s t r : ℝ} :
    slowRate t r = slowRate s r * slowLog r ^ (t - s) := by
  unfold slowRate
  rw [mul_assoc, ← Real.rpow_add (slowLog_pos r)]
  congr 2
  ring

private theorem slowWeight_pos_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun r : ℝ => (slowRate s r)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  (slowRate_tendsto hs).inv_tendsto_atTop

private def slowWeight (s : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else if r = 0 then 0 else ENNReal.ofReal (slowRate s r.toReal)⁻¹

private theorem slowWeight_eq (s : ℝ) {r : ℝ≥0∞} (h0 : r ≠ 0) (ht : r ≠ ⊤) :
    slowWeight s r = ENNReal.ofReal (slowRate s r.toReal)⁻¹ := by
  simp [slowWeight, h0, ht]

private theorem slowWeight_pos_finite (s : ℝ) (r : ℝ≥0∞) (hr : 0 < r) (ht : r < ⊤) :
    0 < slowWeight s r ∧ slowWeight s r < ⊤ := by
  rw [slowWeight_eq s hr.ne' ht.ne]
  exact ⟨ENNReal.ofReal_pos.mpr (inv_pos.mpr (slowRate_pos s _)), ENNReal.ofReal_lt_top⟩

private theorem slowWeight_mono {s : ℝ} (hs : 0 ≤ s) : Monotone (slowWeight s) := by
  intro a b hab
  by_cases hb : b = ⊤
  · simp [hb, slowWeight]
  by_cases ha : a = 0
  · simp [ha, slowWeight]
  have hat : a ≠ ⊤ := fun h => hb (top_unique (h ▸ hab))
  have hb0 : b ≠ 0 := fun h => ha (le_zero_iff.mp (h ▸ hab))
  rw [slowWeight_eq s ha hat, slowWeight_eq s hb0 hb]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (slowRate_pos s _)
    (slowRate_antitone hs (ENNReal.toReal_pos ha hat) (ENNReal.toReal_mono hb hab)))

private theorem slow_nhds_zero :
    𝓝 (0 : ℝ≥0∞) = 𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0 := by
  have he : Set.Ici (0 : ℝ≥0∞) = Set.univ := by ext; simp
  have hge : 𝓝[≥] (0 : ℝ≥0∞) = 𝓝 0 := by rw [he, nhdsWithin_univ]
  rw [← hge, ← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton]

private theorem slow_right_finite :
    ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, r ≠ ⊤ := by
  have h : ∀ᶠ r : ℝ≥0∞ in 𝓝 0, r ≠ ⊤ :=
    ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
  exact h.filter_mono nhdsWithin_le_nhds

private theorem slow_toReal_tendsto :
    Tendsto ENNReal.toReal (𝓝[>] (0 : ℝ≥0∞)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin, slow_right_finite] with r hr ht
    exact ENNReal.toReal_pos hr.ne' ht

private theorem slowWeight_continuousAt_zero {s : ℝ} (hs : 0 ≤ s) :
    ContinuousAt (slowWeight s) 0 := by
  have hright : Tendsto (slowWeight s) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((slowWeight_pos_tendsto hs).comp slow_toReal_tendsto)
    simp only [ENNReal.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, slow_right_finite] with r hr ht
    exact (slowWeight_eq s hr.ne' ht).symm
  have hpure : Tendsto (slowWeight s) (pure (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa [slowWeight] using tendsto_pure_nhds (slowWeight s) (0 : ℝ≥0∞)
  change Tendsto (slowWeight s) (𝓝 (0 : ℝ≥0∞)) (𝓝 (slowWeight s 0))
  rw [show slowWeight s 0 = 0 by simp [slowWeight]]
  have hsup : Tendsto (slowWeight s)
      (𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0) (𝓝 0) :=
    tendsto_sup.mpr ⟨hright, hpure⟩
  rwa [← slow_nhds_zero] at hsup

private theorem slowWeight_continuousAt {s : ℝ} (hs : 0 ≤ s) {r : ℝ≥0∞} (ht : r ≠ ⊤) :
    ContinuousAt (slowWeight s) r := by
  by_cases h0 : r = 0
  · subst r
    exact slowWeight_continuousAt_zero hs
  have hreal := (slowRate_continuousAt s (ENNReal.toReal_pos h0 ht).ne').comp
    (ENNReal.continuousAt_toReal ht)
  have hweight := ENNReal.continuous_ofReal.continuousAt.comp
    (hreal.inv₀ (slowRate_pos s _).ne')
  have hne0 : ∀ᶠ x : ℝ≥0∞ in 𝓝 r, x ≠ 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using h0)
  have hnetop : ∀ᶠ x : ℝ≥0∞ in 𝓝 r, x ≠ ⊤ :=
    ENNReal.isOpen_ne_top.mem_nhds ht
  apply hweight.congr_of_eventuallyEq
  filter_upwards [hne0, hnetop] with x hx0 hxtop
  exact slowWeight_eq s hx0 hxtop

private def slowGaugeAt (s : PositiveGaugeIndex) : Gauge where
  weight := slowWeight s.1
  zero := by simp [slowWeight]
  top := by simp [slowWeight]
  mono := slowWeight_mono s.2.le
  pos_finite := slowWeight_pos_finite s.1
  continuous_finite := fun _ h => (slowWeight_continuousAt s.2.le h.ne).continuousWithinAt

private theorem slowWeight_little_o (s t : PositiveGaugeIndex) (hst : s.1 < t.1)
    (c : ℝ≥0) (hc : 0 < c) :
    slowWeight t.1 ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * slowWeight s.1 r) := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hpow : Tendsto (fun r : ℝ≥0∞ => slowLog r.toReal ^ (t.1 - s.1))
      (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hst)).comp (slowLog_tendsto.comp slow_toReal_tendsto)
  have hright : slowWeight t.1 ≤ᶠ[𝓝[>] (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * slowWeight s.1 r) := by
    filter_upwards [self_mem_nhdsWithin, slow_right_finite,
      hpow.eventually_ge_atTop (c : ℝ)⁻¹] with r hr ht hlarge
    rw [slowWeight_eq _ hr.ne' ht, slowWeight_eq _ hr.ne' ht,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [slowRate_factor (s := s.1) (t := t.1)]
    have he : (slowRate s.1 r.toReal * slowLog r.toReal ^ (t.1 - s.1))⁻¹ =
        (slowLog r.toReal ^ (t.1 - s.1))⁻¹ * (slowRate s.1 r.toReal)⁻¹ := by
      field_simp
    rw [he]
    have hp : 0 < slowLog r.toReal ^ (t.1 - s.1) :=
      Real.rpow_pos_of_pos (slowLog_pos _) _
    have h : (slowLog r.toReal ^ (t.1 - s.1))⁻¹ ≤ (c : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ hp]
      rw [inv_eq_one_div, div_le_iff₀ hc'] at hlarge
      simpa [mul_comm] using hlarge
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (slowRate_pos s.1 _).le)
  have hpure : slowWeight t.1 ≤ᶠ[pure (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * slowWeight s.1 r) := by
    simp [Filter.EventuallyLE, slowWeight]
  rw [slow_nhds_zero]
  exact Filter.eventually_sup.mpr ⟨hright, hpure⟩

/-- The slow logarithmic base family for Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
def slowGauge : GaugeFamily where
  gaugeAt := slowGaugeAt
  little_o := slowWeight_little_o

private theorem slowGauge_formula (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) :
    (slowGauge.gaugeAt s).weight (ENNReal.ofReal r) =
      ENNReal.ofReal (slowRate s.1 r)⁻¹ := by
  change slowWeight s.1 (ENNReal.ofReal r) = _
  rw [slowWeight_eq s.1 (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]

private theorem slowJump_formula (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) :
    ((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal r) =
      ENNReal.ofReal ((2 : ℝ) ^ (-slowRate s.1 r)) := by
  rw [jumpGauge_weight_ofReal slowGauge s hr, slowGauge_formula s hr,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (slowRate_pos s.1 r).le)]
  congr 2
  simp [div_inv_eq_mul]

private theorem slowJump_real (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) :
    (((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal r)).toReal =
      (2 : ℝ) ^ (-slowRate s.1 r) := by
  rw [slowJump_formula s hr, ENNReal.toReal_ofReal (by positivity)]

private theorem slowLevel_dyadic (n : ℕ) :
    slowLevel ((1 / 2 : ℝ) ^ n) = (n : ℝ) + 1 := by
  unfold slowLevel
  rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  simp only [mul_neg, mul_one, neg_neg]
  rw [max_eq_right (Nat.cast_nonneg n)]
  ring

private theorem slowRate_dyadic (s : ℝ) (n : ℕ) :
    slowRate s ((1 / 2 : ℝ) ^ n) = ((n : ℝ) + 1) * (1 + Real.log ((n : ℝ) + 1)) ^ s := by
  simp only [slowRate, slowLog, slowLevel_dyadic]

/-- At dyadic radii the base weight has the claimed slow decay,
Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem slowGauge_dyadic_weight (s : PositiveGaugeIndex) (n : ℕ) :
    (slowGauge.gaugeAt s).weight (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) =
      ENNReal.ofReal ((((n : ℝ) + 1) * (1 + Real.log ((n : ℝ) + 1)) ^ s.1)⁻¹) := by
  rw [slowGauge_formula s (show 0 < (1 / 2 : ℝ) ^ n by positivity), slowRate_dyadic]

private theorem slowRate_one (s : ℝ) : slowRate s 1 = 1 := by
  simp [slowRate, slowLog, slowLevel]

-- Rational precision radii: approximate a level set of the reciprocal gauge.
private theorem slowPrecision_exists (s : PositiveGaugeIndex) (j : ℕ) :
    ∃ a : ℚ, 0 < (a : ℝ) ∧ (j : ℝ) + 2 < slowRate s.1 (a : ℝ) ∧
      slowRate s.1 (a : ℝ) < (j : ℝ) + 3 := by
  let lo : ℝ := (1 / 2 : ℝ) ^ (j + 4)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hlo1 : lo ≤ 1 := by
    dsimp [lo]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hlo_rate : (j : ℝ) + 5 ≤ slowRate s.1 lo := by
    have h := slowLevel_le_rate s.1 lo s.2.le
    rw [show lo = (1 / 2 : ℝ) ^ (j + 4) by rfl, slowLevel_dyadic] at h
    push_cast at h
    linarith
  have hc : ContinuousOn (slowRate s.1) (Icc lo 1) :=
    fun _ hx => (slowRate_continuousAt s.1 (hlo.trans_le hx.1).ne').continuousWithinAt
  have hmem : (j : ℝ) + 5 / 2 ∈ Icc (slowRate s.1 1) (slowRate s.1 lo) := by
    rw [slowRate_one]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc' hlo1 hc hmem
  have hxpos : 0 < x := hlo.trans_le hx.1
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp (slowRate_continuousAt s.1 hxpos.ne') (1 / 4) (by norm_num)
  obtain ⟨a, hax, haδ⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
  have hdist : dist (a : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
    linarith
  have h := hclose hdist
  rw [Real.dist_eq, heq] at h
  exact ⟨a, hxpos.trans hax, by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

private def slowPrecision (s : PositiveGaugeIndex) (j : ℕ) : ℚ :=
  Classical.choose (slowPrecision_exists s j)

private theorem slowPrecision_bounds (s : PositiveGaugeIndex) (j : ℕ) :
    0 < (slowPrecision s j : ℝ) ∧
      (j : ℝ) + 2 < slowRate s.1 (slowPrecision s j : ℝ) ∧
      slowRate s.1 (slowPrecision s j : ℝ) < (j : ℝ) + 3 :=
  Classical.choose_spec (slowPrecision_exists s j)

private theorem slowPrecision_zero (s : PositiveGaugeIndex) :
    Tendsto (fun j => (slowPrecision s j : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (slowRate s.1 ε)]
    with j hj
  have h := slowPrecision_bounds s j
  rw [Real.dist_eq, sub_zero, abs_of_pos h.1]
  by_contra! hle
  have hh := slowRate_antitone s.2.le hε hle
  linarith [h.2.1]

private theorem slowPrecision_zero_right (s : PositiveGaugeIndex) :
    Tendsto (fun j => (slowPrecision s j : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨slowPrecision_zero s,
    Eventually.of_forall fun j => (slowPrecision_bounds s j).1⟩

private theorem slowPrecision_next (s : PositiveGaugeIndex) (j : ℕ) :
    ((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal (slowPrecision s j : ℝ)) ≤
      ENNReal.ofReal 4 * ((jumpGauge slowGauge).gaugeAt s).weight
        (ENNReal.ofReal (slowPrecision s (j + 1) : ℝ)) := by
  rw [slowJump_formula s (slowPrecision_bounds s j).1,
    slowJump_formula s (slowPrecision_bounds s (j + 1)).1, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (slowPrecision_bounds s j).2.1
  have h' := (slowPrecision_bounds s (j + 1)).2.2
  push_cast at h'
  calc
    _ ≤ (2 : ℝ) ^ (2 + -slowRate s.1 (slowPrecision s (j + 1) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num

private theorem slowPrecision_cross (s t : PositiveGaugeIndex) (hst : s.1 < t.1) :
    Summable (fun j =>
      (((jumpGauge slowGauge).gaugeAt t).weight (ENNReal.ofReal (slowPrecision s j : ℝ))).toReal /
        (((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal (slowPrecision s j : ℝ))).toReal) := by
  have hlarge := ((tendsto_rpow_atTop (sub_pos.mpr hst)).comp
    (slowLog_tendsto.comp (slowPrecision_zero_right s))).eventually_ge_atTop 2
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [hlarge] with j hj
  rw [slowJump_real t (slowPrecision_bounds s j).1, slowJump_real s (slowPrecision_bounds s j).1,
    Real.norm_of_nonneg (by positivity), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  rw [show (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (-(j : ℝ)) by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hb := (slowPrecision_bounds s j).2.1
  simp only [Function.comp_apply] at hj
  have hh := mul_le_mul_of_nonneg_left hj (slowRate_pos s.1 (slowPrecision s j : ℝ)).le
  rw [slowRate_factor (s := s.1) (t := t.1)] -- factor only the first rate
  linarith

/-- The jump of the slow family admits a precision family as required by
Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem slowGauge_jump_precision : HasPrecisionFamily (jumpGauge slowGauge) := by
  refine ⟨{
    alpha := slowPrecision
    alpha_pos := fun s j => by exact_mod_cast (slowPrecision_bounds s j).1
    alpha_zero := slowPrecision_zero
    next_cost := fun s => ⟨4, by norm_num, Eventually.of_forall (slowPrecision_next s)⟩
    cross_summable := slowPrecision_cross
  }⟩

private theorem slowLevel_twice {r : ℝ} (hr : 0 < r) (hsmall : r ≤ 1 / 2) :
    slowLevel (2 * r) = slowLevel r - 1 := by
  have h₂ : 0 < 2 * r := by positivity
  have ha : Real.logb 2 r ≤ 0 := Real.logb_nonpos (by norm_num) hr.le (by linarith)
  have hb : Real.logb 2 (2 * r) ≤ 0 :=
    Real.logb_nonpos (by norm_num) h₂.le (by linarith)
  unfold slowLevel
  rw [max_eq_right (neg_nonneg.mpr ha), max_eq_right (neg_nonneg.mpr hb),
    Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne', Real.logb_self_eq_one (by norm_num)]
  ring

private theorem slowLog_twice {r : ℝ} (hr : 0 < r) (hsmall : r ≤ 1 / 2)
    (hL : 2 ≤ slowLevel r) : slowLog r / 2 ≤ slowLog (2 * r) := by
  have hh : slowLevel r / 2 ≤ slowLevel (2 * r) := by
    rw [slowLevel_twice hr hsmall]
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < slowLevel r / 2) hh
  rw [Real.log_div (slowLevel_pos r).ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlb := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hL
  unfold slowLog
  linarith

/-- The jump satisfies the cross-parameter doubling estimate in
Lutz–Lutz–Mayordomo, journal Theorem 5.6 (constant one). -/
theorem slowGauge_jump_cross_scale (s t : PositiveGaugeIndex) (hst : s.1 < t.1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((jumpGauge slowGauge).gaugeAt t).weight (ENNReal.ofReal (2 * r)) ≤
        ((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal r) := by
  have hsmall' : ∀ᶠ r : ℝ in 𝓝 0, r < 1 / 2 :=
    gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
    hsmall'.filter_mono nhdsWithin_le_nhds
  have hpow : Tendsto (fun r : ℝ => slowLog r ^ (t.1-s.1)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hst)).comp slowLog_tendsto
  have hlarge := hpow.eventually_ge_atTop (2 * (2 : ℝ) ^ t.1)
  filter_upwards [self_mem_nhdsWithin, hsmall, slowLevel_tendsto.eventually_ge_atTop 2,
    hlarge] with r hr hsmall hL hlarge
  have hL2 : slowLevel r / 2 ≤ slowLevel (2 * r) := by
    rw [slowLevel_twice hr hsmall.le]
    linarith
  have hl2 := slowLog_twice hr hsmall.le hL
  have hp := Real.rpow_le_rpow (div_nonneg (slowLog_pos r).le (by norm_num : (0 : ℝ) ≤ 2)) hl2 t.2.le
  rw [Real.div_rpow (slowLog_pos r).le (by norm_num : (0 : ℝ) ≤ 2)] at hp
  have hm := mul_le_mul hL2 hp (div_nonneg (Real.rpow_nonneg (slowLog_pos r).le t.1)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.1))
    (slowLevel_pos (2 * r)).le
  have hrate : slowRate t.1 r / (2 * (2 : ℝ) ^ t.1) ≤ slowRate t.1 (2 * r) := by
    unfold slowRate
    calc
      _ = slowLevel r / 2 * (slowLog r ^ t.1 / (2 : ℝ) ^ t.1) := by
        field_simp
      _ ≤ _ := hm
  have hcompare : slowRate s.1 r ≤ slowRate t.1 r / (2 * (2 : ℝ) ^ t.1) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ t.1),
      slowRate_factor (s := s.1) (t := t.1)]
    exact mul_le_mul_of_nonneg_left hlarge (slowRate_pos s.1 r).le
  rw [slowJump_formula t (mul_pos (by norm_num : (0 : ℝ) < 2) hr), slowJump_formula s hr]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hcompare.trans hrate)))

/-- The jump satisfies the log-log estimate in Lutz–Lutz–Mayordomo,
journal Theorem 5.6 (constant one). -/
theorem slowGauge_jump_loglog (s : PositiveGaugeIndex) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal r)).toReal ≤
        1 / Real.log (Real.log r⁻¹) := by
  have hlog : Tendsto (fun r : ℝ => Real.log r⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_gt_atTop 0,
    hloglog.eventually_gt_atTop 0] with r hr hl hll
  rw [slowJump_real s hr]
  have hF : -Real.logb 2 r ≤ slowRate s.1 r := by
    refine le_trans ?_ (slowLevel_le_rate s.1 r s.2.le)
    unfold slowLevel
    linarith [le_max_right (0 : ℝ) (-Real.logb 2 r)]
  have hsmall : (2 : ℝ) ^ (-slowRate s.1 r) ≤ r := by
    calc
      _ ≤ (2 : ℝ) ^ Real.logb 2 r :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_logb (by norm_num) (by norm_num) hr
  refine hsmall.trans ?_
  have h1 := Real.log_le_sub_one_of_pos hl
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  have hprod := mul_le_mul_of_nonneg_left (show Real.log (Real.log r⁻¹) ≤ r⁻¹ by linarith) hr.le
  rw [mul_inv_cancel₀ hr.ne'] at hprod
  exact (le_div_iff₀ hll).mpr hprod

/-- At dyadic scales the jump decays faster than (4^{-n}) for every
positive parameter, Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem slowGauge_jump_dyadic_small (s : PositiveGaugeIndex) :
    ∀ᶠ n : ℕ in atTop,
      ((jumpGauge slowGauge).gaugeAt s).weight (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ≤
        (1 / 4 : ℝ≥0∞) ^ n := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 + Real.log ((n : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (Real.tendsto_log_atTop.comp hN)
    simp only [Function.comp_apply]
    linarith
  filter_upwards [((tendsto_rpow_atTop s.2).comp hl).eventually_ge_atTop 2] with n hn
  have hcast : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = (1 / 4 : ℝ≥0∞) ^ n := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [slowJump_formula s (show 0 < (1 / 2 : ℝ) ^ n by positivity), slowRate_dyadic, ← hcast]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1 / 4 : ℝ) ^ n = (2 : ℝ) ^ (-(2 * (n : ℝ))) by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_two, one_div, inv_pow]
    norm_num]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  simp only [Function.comp_apply] at hn
  have hh := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (n : ℝ) + 1)
  linarith

/-- The base weights at parameter one have divergent sum on each arithmetic
progression of dyadic radii, Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem slowGauge_dyadic_progression_sum (A B : ℕ) (_hA : 0 < A) :
    ∑' k : ℕ, (slowGauge.gaugeAt ⟨1, by norm_num⟩).weight
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (A * k + B))) = ⊤ := by
  by_contra hne
  let f (k : ℕ) : ℝ := (slowRate 1 ((1 / 2 : ℝ) ^ (A * k + B)))⁻¹
  have hsum : Summable f := by
    refine (ENNReal.summable_toReal hne).congr ?_
    intro k
    rw [slowGauge_formula _ (show 0 < (1 / 2 : ℝ) ^ (A*k+B) by positivity),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (slowRate_pos _ _).le)]
  have hf (k : ℕ) : 0 ≤ f k := inv_nonneg.mpr (slowRate_pos _ _).le
  have hanti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ hmn
    dsimp [f]
    apply inv_anti₀ (slowRate_pos _ _)
    exact slowRate_antitone zero_le_one (by positivity)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.add_le_add_right (Nat.mul_le_mul_left A hmn) B))
  have hcond := (summable_condensed_iff_of_nonneg hf hanti).mpr hsum
  let C : ℝ := (A : ℝ) + B + 1
  let D : ℝ := 1 + Real.log C + Real.log 2
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
  have hD : 0 < D := by
    have hlog := Real.log_nonneg hC
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [D]; linarith
  have hCD : 0 < C * D := mul_pos (zero_lt_one.trans_le hC) hD
  have hbound (k : ℕ) : ((k : ℝ) + 1)⁻¹ ≤ (C * D) * ((2 : ℝ) ^ k * f (2 ^ k)) := by
    let x : ℝ := (A : ℝ) * (2 : ℝ)^k + B + 1
    have hx : 1 ≤ x := by
      dsimp [x]
      linarith [show 0 ≤ (A : ℝ) * (2 : ℝ)^k by positivity, Nat.cast_nonneg (α := ℝ) B]
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hpow : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hxC : x ≤ C * (2 : ℝ)^k := by
      dsimp [x, C]
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ (B : ℝ) + 1 by positivity)]
    have hlog := Real.log_le_log hxpos hxC
    rw [Real.log_mul (by positivity : C ≠ 0) (by positivity : (2 : ℝ)^k ≠ 0),
      Real.log_pow] at hlog
    have hDx : 1 + Real.log x ≤ D * ((k : ℝ) + 1) := by
      dsimp [D]
      nlinarith [Real.log_nonneg hC, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
        Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.log_nonneg hC)]
    have hden : x * (1 + Real.log x) ≤ (C * (2 : ℝ)^k) * (D * ((k : ℝ) + 1)) :=
      mul_le_mul hxC hDx (by linarith [Real.log_nonneg hx]) (by positivity)
    have hxden : 0 < x * (1 + Real.log x) := mul_pos hxpos (by linarith [Real.log_nonneg hx])
    have hf' : f (2 ^ k) = (x * (1 + Real.log x))⁻¹ := by
      dsimp [f]
      rw [slowRate_dyadic, Real.rpow_one]
      push_cast
      rfl
    rw [hf', ← mul_assoc, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hxden]
    convert hden using 1
    · ring
    · ring
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound (hcond.mul_left (C * D))
  have hs' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) := by simpa using hs
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs')

end

end Kolmogorov.PointToSet
