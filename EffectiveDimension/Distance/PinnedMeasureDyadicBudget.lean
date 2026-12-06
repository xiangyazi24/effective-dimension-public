/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

/-- A positive extended probability has an integer dyadic rounding
from below within a factor of two. -/
theorem pinnedDyadicWeightLength {p : ℝ≥0∞} (hp : p ≠ 0) (h1 : p ≤ 1) :
    ∃ ℓ : ℕ, (2 : ℝ≥0∞)⁻¹ ^ ℓ ≤ p ∧ p ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ ℓ := by
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp ht).2 p (pos_iff_ne_zero.mpr hp))
  have ex : ∃ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k ≤ p := ⟨k, (hk k le_rfl).le⟩
  let l := Nat.find ex
  refine ⟨l, Nat.find_spec ex, ?_⟩
  by_cases h : l = 0
  · simpa [h] using h1.trans (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · have hprev : p < (2 : ℝ≥0∞)⁻¹ ^ (l - 1) := by
      apply lt_of_not_ge
      exact Nat.find_min ex (by omega : l - 1 < Nat.find ex)
    have hsum : l = l - 1 + 1 := by omega
    nth_rw 1 [hsum]
    rw [pow_succ, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    exact hprev.le

/-- The dyadic scale overhead has a summable exponential weight
and grows at most logarithmically in the precision. -/
def pinnedMeasureScale (r : ℕ) : ℕ := 2 * Nat.clog 2 (r+2)

/-- Summability of the dyadic scale overhead. -/
theorem pinnedMeasureScale_mass :
    (∑' r, (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r) < ⊤ := by
  let f : ℕ → ℝ := fun r => (((r : ℝ) + 2)^2)⁻¹
  have hs : Summable f := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    have h' := (summable_nat_add_iff 2).2 h
    simpa [f, Nat.cast_add] using h'
  have hf (r : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r ≤ ENNReal.ofReal (f r) := by
    have hh : ((r : ℝ)+2) ≤ (2 : ℝ)^Nat.clog 2 (r+2) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (r+2)
    unfold pinnedMeasureScale f
    have hz : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * Nat.clog 2 (r+2)) := by positivity
    rw [← ENNReal.ofReal_ofNat (n:=2), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
      ← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hf2 : (2:ℝ) ^ (2 * Nat.clog 2 (r+2)) =
        ((2:ℝ) ^ Nat.clog 2 (r+2))^2 := by
      rw [← pow_mul, Nat.mul_comm]
    rw [inv_pow, hf2]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh 2)
  calc
    (∑' r, (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r) ≤
        ∑' r, ENNReal.ofReal (f r) := ENNReal.tsum_le_tsum hf
    _ < ⊤ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hs]; exact ENNReal.ofReal_lt_top

/-- A uniform real logarithmic upper bound on the padding. -/
theorem pinnedMeasureScale_log (r : ℕ) :
    (pinnedMeasureScale r : ℝ) ≤ 2 * Real.logb 2 ((r : ℝ)+2) + 2 := by
  have hpos : 0 < Nat.clog 2 (r+2) := Nat.clog_pos (by decide) (by omega)
  have hs : (2 : ℝ) ^ (Nat.clog 2 (r+2)-1) < (r : ℝ)+2 := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < r+2 by omega)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ)<(2:ℝ)^(Nat.clog 2 (r+2)-1) by positivity) hs.le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 (r+2)), Nat.cast_one] at hlog
  dsimp [pinnedMeasureScale]
  push_cast
  linarith

end Kolmogorov.PointToSet
