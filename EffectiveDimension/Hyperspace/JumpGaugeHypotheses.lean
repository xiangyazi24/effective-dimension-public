/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import EffectiveDimension.Gauge.GaugeFamily
import EffectiveDimension.Hyperspace.FactorialMinkowski
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump gauges for Lutz–Lutz–Mayordomo, Theorem 5.2

The jump of the power gauge is 2^(-r^(-s)) at positive
finite radius. Only the value at infinite radius is changed,
from one to infinity, to meet the extended gauge interface.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal NNReal

noncomputable section

/-- The infinite-radius extension of the power jump,
Lutz–Lutz–Mayordomo (2023), equation (2.1). -/
private def jumpGaugeWeight (s : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else jumpPowerWeight s r

private theorem jumpGaugeWeight_zero (s : ℝ) :
    jumpGaugeWeight s 0 = 0 := by
  simp [jumpGaugeWeight]

private theorem jumpGaugeWeight_top (s : ℝ) :
    jumpGaugeWeight s ⊤ = ⊤ := by
  simp [jumpGaugeWeight]

private theorem jumpGaugeWeight_positive_finite
    (s : ℝ) (r : ℝ≥0∞) (hr : 0 < r) (hfin : r < ⊤) :
    0 < jumpGaugeWeight s r ∧ jumpGaugeWeight s r < ⊤ := by
  have hzero : r ≠ 0 := hr.ne'
  have htop : r ≠ ⊤ := hfin.ne
  rw [jumpGaugeWeight, ite_eq_right htop,
    jumpPowerWeight_of_pos_finite s r hzero htop]
  constructor
  · exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  · simp

private theorem jumpGaugeWeight_monotone (s : ℝ) (hs : 0 < s) :
    Monotone (jumpGaugeWeight s) := by
  intro a b hab
  by_cases hbtop : b = ⊤
  · simp [hbtop, jumpGaugeWeight]
  have hatop : a ≠ ⊤ := by
    intro ha
    exact hbtop (top_unique (ha ▸ hab))
  by_cases ha0 : a = 0
  · simp [ha0, jumpGaugeWeight_zero]
  have hb0 : b ≠ 0 := by
    intro hb
    exact ha0 (le_zero_iff.mp (hb ▸ hab))
  have hreal : a.toReal ≤ b.toReal :=
    ENNReal.toReal_mono hbtop hab
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
  have hp : b.toReal ^ (-s) ≤ a.toReal ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hpos hreal (by linarith)
  have he :
      (2 : ℝ) ^ (-(a.toReal ^ (-s))) ≤
        (2 : ℝ) ^ (-(b.toReal ^ (-s))) :=
    Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hp)
  rw [jumpGaugeWeight, ite_eq_right hatop,
    jumpPowerWeight_of_pos_finite s a ha0 hatop,
    jumpGaugeWeight, ite_eq_right hbtop,
    jumpPowerWeight_of_pos_finite s b hb0 hbtop]
  exact ENNReal.ofReal_le_ofReal he

private theorem jumpGauge_nhds_zero :
    𝓝 (0 : ℝ≥0∞) = 𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0 := by
  have hset : Set.Ici (0 : ℝ≥0∞) = Set.univ := by
    ext r
    simp
  have hge : 𝓝[≥] (0 : ℝ≥0∞) = 𝓝 (0 : ℝ≥0∞) := by
    rw [hset, nhdsWithin_univ]
  rw [← hge, ← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton]

private theorem jumpGauge_toReal_tendsto_right :
    Tendsto ENNReal.toReal
      (𝓝[>] (0 : ℝ≥0∞)) (𝓝[>] (0 : ℝ)) := by
  have hfinite : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, r ≠ ⊤ := by
    have h : ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞), r ≠ ⊤ :=
      ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
    exact h.filter_mono nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left
        nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin, hfinite] with r hr htop
    exact ENNReal.toReal_pos hr.ne' htop

private theorem jumpGaugeWeight_continuousAt_zero
    (s : ℝ) (hs : 0 < s) :
    ContinuousAt (jumpGaugeWeight s) 0 := by
  have hfinite : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, r ≠ ⊤ := by
    have h : ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞), r ≠ ⊤ :=
      ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
    exact h.filter_mono nhdsWithin_le_nhds
  have hp :
      Tendsto (fun r : ℝ≥0∞ => r.toReal ^ (-s))
        (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp
      jumpGauge_toReal_tendsto_right
  have hn :
      Tendsto (fun r : ℝ≥0∞ => -(r.toReal ^ (-s)))
        (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp hp
  have he :
      Tendsto
        (fun r : ℝ≥0∞ =>
          ENNReal.ofReal ((2 : ℝ) ^ (-(r.toReal ^ (-s)))))
        (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_rpow_atBot_of_base_gt_one
        (2 : ℝ) (by norm_num)).comp hn)
  have hright :
      Tendsto (jumpGaugeWeight s)
        (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := by
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hfinite] with r hr htop
    have hzero : r ≠ 0 := hr.ne'
    simp [jumpGaugeWeight, htop,
      jumpPowerWeight_of_pos_finite s r hzero htop]
  have hpure :
      Tendsto (jumpGaugeWeight s) (pure (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa [jumpGaugeWeight] using
      (tendsto_pure_nhds (jumpGaugeWeight s) (0 : ℝ≥0∞))
  change Tendsto (jumpGaugeWeight s) (𝓝 (0 : ℝ≥0∞))
    (𝓝 (jumpGaugeWeight s 0))
  rw [jumpGaugeWeight_zero]
  have hsup : Tendsto (jumpGaugeWeight s)
      (𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0) (𝓝 0) :=
    tendsto_sup.mpr ⟨hright, hpure⟩
  rwa [← jumpGauge_nhds_zero] at hsup

private theorem jumpGaugeWeight_continuousAt_finite
    (s : ℝ) (hs : 0 < s) (r : ℝ≥0∞) (hfin : r < ⊤) :
    ContinuousAt (jumpGaugeWeight s) r := by
  by_cases hr0 : r = 0
  · simpa [hr0] using jumpGaugeWeight_continuousAt_zero s hs
  have htop : r ≠ ⊤ := hfin.ne
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 htop
  have hpower :
      ContinuousAt (fun x : ℝ≥0∞ => x.toReal ^ (-s)) r :=
    (Real.continuousAt_rpow_const r.toReal (-s)
      (Or.inl hrpos.ne')).comp (ENNReal.continuousAt_toReal htop)
  have hreal :
      ContinuousAt (fun x : ℝ≥0∞ =>
        (2 : ℝ) ^ (-(x.toReal ^ (-s)))) r :=
    (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0))
      |>.continuousAt.comp hpower.neg
  have hweight :
      ContinuousAt (fun x : ℝ≥0∞ =>
        ENNReal.ofReal ((2 : ℝ) ^ (-(x.toReal ^ (-s))))) r :=
    ENNReal.continuous_ofReal.continuousAt.comp hreal
  have hne0 : ∀ᶠ x : ℝ≥0∞ in 𝓝 r, x ≠ 0 :=
    (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hr0))
  have hnetop : ∀ᶠ x : ℝ≥0∞ in 𝓝 r, x ≠ ⊤ :=
    ENNReal.isOpen_ne_top.mem_nhds htop
  apply hweight.congr_of_eventuallyEq
  filter_upwards [hne0, hnetop] with x hx0 hxtop
  simp [jumpGaugeWeight, hxtop,
    jumpPowerWeight_of_pos_finite s x hx0 hxtop]

/-- A single power-jump gauge, extended at infinity;
Lutz–Lutz–Mayordomo (2023), equation (2.1). -/
private def jumpGaugeAt (s : PositiveGaugeIndex) : Gauge where
  weight := jumpGaugeWeight s.1
  zero := jumpGaugeWeight_zero s.1
  mono := jumpGaugeWeight_monotone s.1 s.2
  pos_finite := jumpGaugeWeight_positive_finite s.1
  continuous_finite := by
    intro r hr
    exact (jumpGaugeWeight_continuousAt_finite s.1 s.2 r hr).continuousWithinAt
  top := jumpGaugeWeight_top s.1

private theorem jumpGaugeWeight_little_o
    (s t : PositiveGaugeIndex) (hst : s.1 < t.1)
    (c : ℝ≥0) (hc : 0 < c) :
    (jumpGaugeWeight t.1) ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * jumpGaugeWeight s.1 r) := by
  have hdelta : 0 < t.1 - s.1 := sub_pos.mpr hst
  have hpower :
      Tendsto (fun r : ℝ≥0∞ =>
        r.toReal ^ (-(t.1 - s.1))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp
      jumpGauge_toReal_tendsto_right
  have hlarge :
      ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0,
        2 ≤ r.toReal ^ (-(t.1 - s.1)) :=
    hpower.eventually_ge_atTop 2
  have hfinite : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, r ≠ ⊤ := by
    have h : ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞), r ≠ ⊤ :=
      ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
    exact h.filter_mono nhdsWithin_le_nhds
  have hcp : (0 : ℝ≥0∞) < (c : ℝ≥0∞) := by
    exact_mod_cast hc
  have hcp' : jumpGaugeWeight s.1 0 < (c : ℝ≥0∞) := by
    simpa only [jumpGaugeWeight_zero] using hcp
  have hsmall :
      ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞),
        jumpGaugeWeight s.1 r ≤ (c : ℝ≥0∞) :=
    ((jumpGaugeWeight_continuousAt_zero s.1 s.2).tendsto.eventually
      (Iio_mem_nhds hcp')).mono (fun _ h => h.le)
  have hright :
      ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0,
        jumpGaugeWeight t.1 r ≤
          (c : ℝ≥0∞) * jumpGaugeWeight s.1 r := by
    filter_upwards [hlarge, hfinite,
      hsmall.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hlarge htop hsmall hr
    have hrzero : r ≠ 0 := hr.ne'
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hrzero htop
    have hpow :
        2 * (r.toReal ^ (-s.1)) ≤ r.toReal ^ (-t.1) := by
      have hmul := mul_le_mul_of_nonneg_right hlarge
        (Real.rpow_nonneg hrpos.le (-s.1))
      calc
        2 * (r.toReal ^ (-s.1)) ≤
            (r.toReal ^ (-(t.1 - s.1))) *
              (r.toReal ^ (-s.1)) := hmul
        _ = r.toReal ^ (-t.1) := by
          rw [← Real.rpow_add hrpos]
          congr 1
          ring
    have hexp :
        (2 : ℝ) ^ (-(r.toReal ^ (-t.1))) ≤
          (2 : ℝ) ^ (-(r.toReal ^ (-s.1))) *
            (2 : ℝ) ^ (-(r.toReal ^ (-s.1))) := by
      calc
        _ ≤ (2 : ℝ) ^ (-(r.toReal ^ (-s.1)) +
            -(r.toReal ^ (-s.1))) :=
          Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hpow])
        _ = _ := Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    have hsquare :
        jumpGaugeWeight t.1 r ≤
          jumpGaugeWeight s.1 r * jumpGaugeWeight s.1 r := by
      rw [jumpGaugeWeight, ite_eq_right htop,
        jumpPowerWeight_of_pos_finite t.1 r hrzero htop,
        jumpGaugeWeight, ite_eq_right htop,
        jumpPowerWeight_of_pos_finite s.1 r hrzero htop]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hexp
    calc
      _ ≤ jumpGaugeWeight s.1 r * jumpGaugeWeight s.1 r := hsquare
      _ ≤ (c : ℝ≥0∞) * jumpGaugeWeight s.1 r :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
  rw [jumpGauge_nhds_zero]
  refine eventually_sup.mpr ⟨hright, ?_⟩
  simp [jumpGaugeWeight_zero]

/-- The canonical power-jump gauge family satisfies the little-o
condition of Lutz–Lutz–Mayordomo (2023), §2 and equation (2.1). -/
noncomputable def jumpGaugeFamily : GaugeFamily where
  gaugeAt := jumpGaugeAt
  little_o := jumpGaugeWeight_little_o

/-- Agreement with the journal's jump at all finite radii;
Lutz–Lutz–Mayordomo (2023), equation (2.1). -/
theorem jumpGaugeFamily_weight_eq
    (s : PositiveGaugeIndex) (d : ℝ≥0∞) (hd : d < ⊤) :
    (jumpGaugeFamily.gaugeAt s).weight d = jumpPowerWeight s.1 d := by
  exact ite_eq_right hd.ne


/-- Rational precision radii in the intervals of
Lutz–Lutz–Mayordomo (2023), equation (2.2). -/
private theorem jumpPrecision_exists (s : PositiveGaugeIndex) (j : ℕ) :
    ∃ a : ℚ,
      ((j + 2 : ℕ) : ℝ) ^ (-(s.1)⁻¹) < (a : ℝ) ∧
        (a : ℝ) < ((j + 1 : ℕ) : ℝ) ^ (-(s.1)⁻¹) := by
  have hbase :
      ((j + 1 : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self (j + 1)
  have hexp : -(s.1)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr s.2)
  exact exists_rat_btwn
    (Real.rpow_lt_rpow_of_neg (by positivity) hbase hexp)

private noncomputable def jumpPrecision
    (s : PositiveGaugeIndex) (j : ℕ) : ℚ :=
  Classical.choose (jumpPrecision_exists s j)

private theorem jumpPrecision_bounds (s : PositiveGaugeIndex) (j : ℕ) :
    ((j + 2 : ℕ) : ℝ) ^ (-(s.1)⁻¹) <
      (jumpPrecision s j : ℝ) ∧
    (jumpPrecision s j : ℝ) <
      ((j + 1 : ℕ) : ℝ) ^ (-(s.1)⁻¹) :=
  Classical.choose_spec (jumpPrecision_exists s j)

private theorem jumpPrecision_pos (s : PositiveGaugeIndex) (j : ℕ) :
    0 < jumpPrecision s j := by
  have h : (0 : ℝ) < (jumpPrecision s j : ℝ) :=
    (Real.rpow_pos_of_pos (by positivity) _).trans
      (jumpPrecision_bounds s j).1
  exact_mod_cast h

private theorem jumpPrecision_inverse_power
    (s : PositiveGaugeIndex) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) <
        (jumpPrecision s j : ℝ) ^ (-s.1) ∧
      (jumpPrecision s j : ℝ) ^ (-s.1) <
        ((j + 2 : ℕ) : ℝ) := by
  have hsne : s.1 ≠ 0 := ne_of_gt s.2
  have hpow (k : ℕ) (hk : 0 < k) :
      (((k : ℝ) ^ (-(s.1)⁻¹)) ^ (-s.1)) = (k : ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ))]
    have hmul : (-(s.1)⁻¹) * (-s.1) = 1 := by
      field_simp
    rw [hmul, Real.rpow_one]
  have hpos : 0 < (jumpPrecision s j : ℝ) :=
    (by exact_mod_cast jumpPrecision_pos s j)
  have hneg : -s.1 < 0 := by linarith only [s.2]
  constructor
  · have h := Real.rpow_lt_rpow_of_neg hpos
      (jumpPrecision_bounds s j).2 hneg
    simpa only [hpow (j + 1) (by omega)] using h
  · have h := Real.rpow_lt_rpow_of_neg
      (Real.rpow_pos_of_pos (by positivity :
        (0 : ℝ) < ((j + 2 : ℕ) : ℝ)) _)
      (jumpPrecision_bounds s j).1 hneg
    simpa only [hpow (j + 2) (by omega)] using h

private theorem jumpPrecision_tendsto_zero (s : PositiveGaugeIndex) :
    Tendsto (fun j : ℕ => (jumpPrecision s j : ℝ))
      atTop (𝓝 0) := by
  have hbase :
      Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hupper :
      Tendsto (fun j : ℕ =>
        ((j + 1 : ℕ) : ℝ) ^ (-(s.1)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ((tendsto_rpow_neg_atTop (inv_pos.mpr s.2)).comp hbase)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper ?_ ?_
  · intro j
    exact (lt_trans
      (Real.rpow_pos_of_pos
        (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ)) _)
      (jumpPrecision_bounds s j).1).le
  · intro j
    exact (jumpPrecision_bounds s j).2.le

private theorem jumpGaugeWeight_ofReal_pos
    (s : ℝ) (r : ℝ) (hr : 0 < r) :
    jumpGaugeWeight s (ENNReal.ofReal r) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r ^ (-s)))) := by
  have hzero : ENNReal.ofReal r ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hr).ne'
  have htop : ENNReal.ofReal r ≠ ⊤ := by simp
  rw [jumpGaugeWeight, ite_eq_right htop,
    jumpPowerWeight_of_pos_finite s _ hzero htop,
    ENNReal.toReal_ofReal hr.le]

private theorem jumpGaugeWeight_ofReal_toReal
    (s : ℝ) (r : ℝ) (hr : 0 < r) :
    (jumpGaugeWeight s (ENNReal.ofReal r)).toReal =
      (2 : ℝ) ^ (-(r ^ (-s))) := by
  rw [jumpGaugeWeight_ofReal_pos s r hr,
    ENNReal.toReal_ofReal
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]

private theorem jumpPrecision_next_cost
    (s : PositiveGaugeIndex) (j : ℕ) :
    jumpGaugeWeight s.1
      (ENNReal.ofReal (jumpPrecision s j : ℝ)) ≤
      (4 : ℝ≥0∞) *
        jumpGaugeWeight s.1
          (ENNReal.ofReal (jumpPrecision s (j + 1) : ℝ)) := by
  have hb := jumpPrecision_inverse_power s j
  have hb' := jumpPrecision_inverse_power s (j + 1)
  have hdiff :
      -((jumpPrecision s j : ℝ) ^ (-s.1)) ≤
      2 + -((jumpPrecision s (j + 1) : ℝ) ^ (-s.1)) := by
    have hcast :
        (((j + 1) + 2 : ℕ) : ℝ) =
          ((j + 1 : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    linarith only [hb.1, hb'.2, hcast]
  have hreal :
      (2 : ℝ) ^ (-((jumpPrecision s j : ℝ) ^ (-s.1))) ≤
        4 * (2 : ℝ) ^
          (-((jumpPrecision s (j + 1) : ℝ) ^ (-s.1))) := by
    calc
      _ ≤ (2 : ℝ) ^
          (2 + -((jumpPrecision s (j + 1) : ℝ) ^ (-s.1))) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) hdiff
      _ = _ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
  rw [jumpGaugeWeight_ofReal_pos s.1 _ (by exact_mod_cast jumpPrecision_pos s j),
    jumpGaugeWeight_ofReal_pos s.1 _
      (by exact_mod_cast jumpPrecision_pos s (j + 1))]
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_ofNat] at h
  exact h

private theorem jumpPrecision_exponential_summable
    (q A : ℝ) (hq : 1 < q) (hA : 0 < A) :
    Summable (fun j : ℕ =>
      (2 : ℝ) ^
        (-A * (((j + 1 : ℕ) : ℝ) ^ q) + ((j + 2 : ℕ) : ℝ))) := by
  have hbase :
      Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hpow :
      Tendsto (fun j : ℕ =>
        ((j + 1 : ℕ) : ℝ) ^ (q - 1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ((tendsto_rpow_atTop (by linarith only [hq])).comp hbase)
  have hlarge :
      ∀ᶠ j : ℕ in atTop,
        4 / A ≤ ((j + 1 : ℕ) : ℝ) ^ (q - 1) :=
    hpow.eventually_ge_atTop (4 / A)
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hgeom
  filter_upwards [hlarge] with j hj
  have hjpos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have hpower :
      ((j + 1 : ℕ) : ℝ) ^ q =
        ((j + 1 : ℕ) : ℝ) ^ (q - 1) *
          ((j + 1 : ℕ) : ℝ) := by
    calc
      _ = ((j + 1 : ℕ) : ℝ) ^ ((q - 1) + 1) := by
        congr 1; ring
      _ = _ := by
        rw [Real.rpow_add hjpos, Real.rpow_one]
  have hdom :
      4 * ((j + 1 : ℕ) : ℝ) ≤
        A * (((j + 1 : ℕ) : ℝ) ^ q) := by
    have hm := mul_le_mul_of_nonneg_right hj hjpos.le
    have ham := mul_le_mul_of_nonneg_left hm hA.le
    have hcancel :
        A * ((4 / A) * ((j + 1 : ℕ) : ℝ)) =
          4 * ((j + 1 : ℕ) : ℝ) := by
      have hne : A ≠ 0 := ne_of_gt hA
      field_simp
    rw [hcancel] at ham
    rwa [hpower]
  have he :
      -A * (((j + 1 : ℕ) : ℝ) ^ q) +
          ((j + 2 : ℕ) : ℝ) ≤ -(j : ℝ) := by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      push_cast
      ring
    have hj2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by
      push_cast
      ring
    linarith only [hdom, hj0, hj1, hj2]
  have hreal :
      (2 : ℝ) ^
          (-A * (((j + 1 : ℕ) : ℝ) ^ q) + ((j + 2 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-(j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) he
  have hgeomEq :
      (2 : ℝ) ^ (-(j : ℝ)) = (1 / 2 : ℝ) ^ j := by
    simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, inv_pow, one_div]
  have hterm :
      0 ≤ (2 : ℝ) ^
        (-A * (((j + 1 : ℕ) : ℝ) ^ q) + ((j + 2 : ℕ) : ℝ)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hterm, hgeomEq] using hreal

private theorem jumpPrecision_exponent_comparison
    (s t : PositiveGaugeIndex)
    (j : ℕ) :
    (jumpPrecision s j : ℝ) ^ (-t.1) ≥
      ((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1) := by
  have ha : 0 < (jumpPrecision s j : ℝ) :=
    (by exact_mod_cast jumpPrecision_pos s j)
  have hq : 0 < t.1 / s.1 := div_pos t.2 s.2
  have hpow :
      (jumpPrecision s j : ℝ) ^ (-t.1) =
      ((jumpPrecision s j : ℝ) ^ (-s.1)) ^ (t.1 / s.1) := by
    have hmul : (-s.1) * (t.1 / s.1) = -t.1 := by
      have hsne : s.1 ≠ 0 := ne_of_gt s.2
      field_simp
    rw [← Real.rpow_mul ha.le, hmul]
  rw [hpow]
  exact Real.rpow_le_rpow (by positivity)
    (jumpPrecision_inverse_power s j).1.le hq.le

private theorem jumpPrecision_exponent_bound
    (s t : PositiveGaugeIndex)
    (j : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    -A * ((jumpPrecision s j : ℝ) ^ (-t.1)) +
        ((jumpPrecision s j : ℝ) ^ (-s.1)) ≤
      -A * (((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1)) +
        ((j + 2 : ℕ) : ℝ) := by
  have ht := jumpPrecision_exponent_comparison s t j
  have hs := (jumpPrecision_inverse_power s j).2
  have hmul := mul_le_mul_of_nonneg_left ht hA
  linarith only [hmul, hs]

private theorem jumpPrecision_ratio_bound
    (s t : PositiveGaugeIndex)
    (j : ℕ) :
    (jumpGaugeWeight t.1
      (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal /
      (jumpGaugeWeight s.1
        (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal ≤
      (2 : ℝ) ^
        (-(((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1)) +
          ((j + 2 : ℕ) : ℝ)) := by
  have ha : 0 < (jumpPrecision s j : ℝ) :=
    (by exact_mod_cast jumpPrecision_pos s j)
  rw [jumpGaugeWeight_ofReal_toReal t.1 _ ha,
    jumpGaugeWeight_ofReal_toReal s.1 _ ha]
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2)
    (by
      have h := jumpPrecision_exponent_bound s t j 1 (by norm_num)
      simpa only [neg_one_mul, sub_eq_add_neg, neg_neg] using h)

/-- A rational precision family satisfying equations (2.2)–(2.4)
of Lutz–Lutz–Mayordomo (2023). -/
noncomputable def jumpPaperPrecisionFamily :
    PaperPrecisionFamily jumpGaugeFamily where
  alpha := jumpPrecision
  alpha_pos := jumpPrecision_pos
  alpha_zero := jumpPrecision_tendsto_zero
  next_cost := by
    intro s
    refine ⟨4, by norm_num, ?_⟩
    refine Eventually.of_forall (fun j => ?_)
    simpa only [jumpGaugeFamily, jumpGaugeAt, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat] using (jumpPrecision_next_cost s j)
  cross_summable := by
    intro s t hst
    have hq : 1 < t.1 / s.1 := by
      exact (lt_div_iff₀ s.2).mpr (by simpa using hst)
    have hsum :
        Summable (fun j : ℕ =>
          (2 : ℝ) ^
            (-(((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1)) +
              ((j + 2 : ℕ) : ℝ))) := by
      simpa only [neg_one_mul] using
        jumpPrecision_exponential_summable
          (t.1 / s.1) 1 hq (by norm_num)
    exact Summable.of_nonneg_of_le
      (fun j => by
        change 0 ≤
          (jumpGaugeWeight t.1
            (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal /
          (jumpGaugeWeight s.1
            (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal
        positivity)
      (fun j => by
        change
          (jumpGaugeWeight t.1
            (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal /
          (jumpGaugeWeight s.1
            (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal ≤ _
        exact jumpPrecision_ratio_bound s t j)
      hsum

/-- The canonical power-jump family has a paper precision family,
Lutz–Lutz–Mayordomo (2023), equations (2.2)–(2.4). -/
theorem jumpGaugeFamily_hasPrecisionFamily :
    HasPrecisionFamily jumpGaugeFamily :=
  ⟨jumpPaperPrecisionFamily⟩


private theorem jumpPrecision_twice_ratio_bound
    (s t : PositiveGaugeIndex)
    (j : ℕ) :
    (jumpGaugeWeight t.1
      (ENNReal.ofReal (2 * (jumpPrecision s j : ℝ)))).toReal /
      (jumpGaugeWeight s.1
        (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal ≤
      (2 : ℝ) ^
        (-(2 : ℝ) ^ (-t.1) *
          (((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1)) +
            ((j + 2 : ℕ) : ℝ)) := by
  have ha : 0 < (jumpPrecision s j : ℝ) :=
    (by exact_mod_cast jumpPrecision_pos s j)
  have h2a : 0 < 2 * (jumpPrecision s j : ℝ) :=
    mul_pos (by norm_num) ha
  rw [jumpGaugeWeight_ofReal_toReal t.1 _ h2a,
    jumpGaugeWeight_ofReal_toReal s.1 _ ha,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  have hmul :
      (2 * (jumpPrecision s j : ℝ)) ^ (-t.1) =
        (2 : ℝ) ^ (-t.1) *
          ((jumpPrecision s j : ℝ) ^ (-t.1)) :=
    Real.mul_rpow (by norm_num) ha.le
  have he :=
    jumpPrecision_exponent_bound s t j
      ((2 : ℝ) ^ (-t.1))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hbound :
      -((2 * (jumpPrecision s j : ℝ)) ^ (-t.1)) +
          ((jumpPrecision s j : ℝ) ^ (-s.1)) ≤
        -(2 : ℝ) ^ (-t.1) *
          (((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1)) +
            ((j + 2 : ℕ) : ℝ) := by
    rw [hmul]
    linarith only [he]
  exact Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa only [sub_eq_add_neg, neg_neg] using hbound)

/-- The precision family also controls the actual radius-doubling
cost in Lutz–Lutz–Mayordomo (2023), equation (2.4). -/
theorem jumpGaugeFamily_radiusCompatible :
    RadiusCompatible jumpGaugeFamily jumpPaperPrecisionFamily := by
  intro s t hst
  have hq : 1 < t.1 / s.1 := by
    exact (lt_div_iff₀ s.2).mpr (by simpa using hst)
  have hA : 0 < (2 : ℝ) ^ (-t.1) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hsum :
      Summable (fun j : ℕ =>
        (2 : ℝ) ^
          (-(2 : ℝ) ^ (-t.1) *
            (((j + 1 : ℕ) : ℝ) ^ (t.1 / s.1)) +
              ((j + 2 : ℕ) : ℝ))) :=
    jumpPrecision_exponential_summable
      (t.1 / s.1) ((2 : ℝ) ^ (-t.1)) hq hA
  exact Summable.of_nonneg_of_le
    (fun j => by
      change 0 ≤
        (jumpGaugeWeight t.1
          (ENNReal.ofReal (2 * (jumpPrecision s j : ℝ)))).toReal /
        (jumpGaugeWeight s.1
          (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal
      positivity)
    (fun j => by
      change
        (jumpGaugeWeight t.1
          (ENNReal.ofReal (2 * (jumpPrecision s j : ℝ)))).toReal /
        (jumpGaugeWeight s.1
          (ENNReal.ofReal (jumpPrecision s j : ℝ))).toReal ≤ _
      exact jumpPrecision_twice_ratio_bound s t j)
    hsum

/-- The first small-radius requirement of Lutz–Lutz–Mayordomo
(2023), equation (1.7), holds with the explicit constant one:
ψ_t(2r) ≤ ψ_s(r) eventually whenever 0 < s < t. -/
theorem jumpPowerWeight_two_mul_eventually_le
    (s t : PositiveGaugeIndex) (hst : s.1 < t.1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      jumpPowerWeight t.1 (ENNReal.ofReal (2 * r)) ≤
        jumpPowerWeight s.1 (ENNReal.ofReal r) := by
  have hpow :
      Tendsto (fun r : ℝ => r ^ (-(t.1 - s.1)))
        (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith only [hst])
  have hlarge :
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (2 : ℝ) ^ t.1 ≤ r ^ (-(t.1 - s.1)) :=
    hpow.eventually_ge_atTop _
  filter_upwards [self_mem_nhdsWithin, hlarge] with r hr hlarge
  have h2r : 0 < 2 * r := mul_pos (by norm_num) hr
  have hpowmul :
      (2 * r) ^ (-t.1) =
        (2 : ℝ) ^ (-t.1) * (r ^ (-t.1)) :=
    Real.mul_rpow (by norm_num) hr.le
  have hpowadd :
      r ^ (-t.1) =
        r ^ (-(t.1 - s.1)) * r ^ (-s.1) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hcancel :
      (2 : ℝ) ^ (-t.1) * (2 : ℝ) ^ t.1 = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hdom : r ^ (-s.1) ≤ (2 * r) ^ (-t.1) := by
    rw [hpowmul, hpowadd]
    have hm :=
      mul_le_mul_of_nonneg_right hlarge
        (Real.rpow_nonneg hr.le (-s.1))
    have hp :=
      mul_le_mul_of_nonneg_left hm
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-t.1))
    calc
      r ^ (-s.1) =
          (2 : ℝ) ^ (-t.1) *
            ((2 : ℝ) ^ t.1 * r ^ (-s.1)) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (2 : ℝ) ^ (-t.1) *
          (r ^ (-(t.1 - s.1)) * r ^ (-s.1)) := hp
  have hzero1 : ENNReal.ofReal (2 * r) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr h2r).ne'
  have hzero2 : ENNReal.ofReal r ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hr).ne'
  have htop1 : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
  have htop2 : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [jumpPowerWeight_of_pos_finite t.1 _ hzero1 htop1,
    jumpPowerWeight_of_pos_finite s.1 _ hzero2 htop2,
    ENNReal.toReal_ofReal h2r.le,
    ENNReal.toReal_ofReal hr.le]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hdom))

private theorem jumpPowerWeight_eventually_le_radius
    (s : PositiveGaugeIndex) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (2 : ℝ) ^ (-(r ^ (-s.1))) ≤ r := by
  have hpow :
      Tendsto (fun r : ℝ => r ^ (-s.1))
        (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith only [s.2])
  have hdecay :
      Tendsto (fun x : ℝ =>
        x ^ (s.1⁻¹) * Real.exp (-(Real.log 2) * x))
        atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (s.1⁻¹) (Real.log 2) (Real.log_pos (by norm_num))
  have hlim :
      Tendsto (fun r : ℝ =>
        (r ^ (-s.1)) ^ (s.1⁻¹) *
          (2 : ℝ) ^ (-(r ^ (-s.1))))
        (𝓝[>] 0) (𝓝 0) := by
    convert hdecay.comp hpow using 1
    ext r
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring_nf
  have hsmall :
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (r ^ (-s.1)) ^ (s.1⁻¹) *
          (2 : ℝ) ^ (-(r ^ (-s.1))) ≤ 1 :=
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      (fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hsmall
  have hmul : (-s.1) * s.1⁻¹ = -1 := by
    have hsne : s.1 ≠ 0 := ne_of_gt s.2
    field_simp
  have hrpow :
      (r ^ (-s.1)) ^ (s.1⁻¹) = r⁻¹ := by
    rw [← Real.rpow_mul hr.le, hmul, Real.rpow_neg_one]
  rw [hrpow] at hsmall
  have h := mul_le_mul_of_nonneg_left hsmall hr.le
  have hrinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  simpa only [← mul_assoc, hrinv, one_mul, mul_one] using h

/-- The second small-radius requirement of Lutz–Lutz–Mayordomo
(2023), equation (1.7): ψ_s(r) ≤ 1/log log(1/r) eventually.
The displayed constant is one. -/
theorem jumpPowerWeight_loglog_eventually_le
    (s : PositiveGaugeIndex) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (jumpPowerWeight s.1 (ENNReal.ofReal r)).toReal ≤
        1 / Real.log (Real.log (r⁻¹)) := by
  have hlog :
      Tendsto (fun r : ℝ => Real.log (r⁻¹))
        (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hloglog :
      Tendsto (fun r : ℝ => Real.log (Real.log (r⁻¹)))
        (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpositive :
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 < Real.log (r⁻¹) ∧
          0 < Real.log (Real.log (r⁻¹)) :=
    (hlog.eventually_gt_atTop 0).and
      (hloglog.eventually_gt_atTop 0)
  filter_upwards [self_mem_nhdsWithin, hpositive,
    jumpPowerWeight_eventually_le_radius s] with
    r hr hlogs hsmall
  have hweight :
      (jumpPowerWeight s.1 (ENNReal.ofReal r)).toReal =
        (2 : ℝ) ^ (-(r ^ (-s.1))) := by
    have hzero : ENNReal.ofReal r ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hr).ne'
    have htop : ENNReal.ofReal r ≠ ⊤ := by simp
    rw [jumpPowerWeight_of_pos_finite s.1 _ hzero htop,
      ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  rw [hweight]
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hlogbound :
      Real.log (Real.log (r⁻¹)) ≤ r⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos hlogs.1
    have h2 := Real.log_le_sub_one_of_pos hinv
    linarith only [h1, h2]
  have hprod : r * Real.log (Real.log (r⁻¹)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hlogbound hr.le
    have hrinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    simpa only [hrinv] using h
  have hrbound : r ≤ 1 / Real.log (Real.log (r⁻¹)) :=
    (le_div_iff₀ hlogs.2).mpr (by simpa only [mul_comm] using hprod)
  exact hsmall.trans hrbound

/-- Lutz–Lutz–Mayordomo (2023), Theorem 5.2:
the power-jump precision and both estimates (1.7) hold, but
the claimed equality of actual-diameter jump packing and
radius-based upper Minkowski dimensions fails on the factorial
hyperspace. -/
theorem factorialHyperspace_jumpGauge_hypotheses_and_failure :
    HasPrecisionFamily jumpGaugeFamily ∧
    RadiusCompatible jumpGaugeFamily jumpPaperPrecisionFamily ∧
    (∀ s t : PositiveGaugeIndex, s.1 < t.1 →
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        jumpPowerWeight t.1 (ENNReal.ofReal (2 * r)) ≤
          jumpPowerWeight s.1 (ENNReal.ofReal r)) ∧
    (∀ s : PositiveGaugeIndex,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (jumpPowerWeight s.1 (ENNReal.ofReal r)).toReal ≤
          1 / Real.log (Real.log (r⁻¹))) ∧
    jumpActualDiameterPackingDimension
        (Set.univ : Set FactorialHyperspace) ≠
      jumpUpperMinkowskiDimension
        (Set.univ : Set FactorialHyperspace) := by
  exact ⟨jumpGaugeFamily_hasPrecisionFamily,
    jumpGaugeFamily_radiusCompatible,
    fun s t hst => jumpPowerWeight_two_mul_eventually_le s t hst,
    jumpPowerWeight_loglog_eventually_le,
    factorialHyperspace_jumpPacking_ne_jumpUpperMinkowski⟩

end

end Kolmogorov.PointToSet
