/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Exponential covering counts and jump gauges in the hyperspace
Minkowski argument of Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

/-- Base-two exponentiation of an extended covering count, preserving
infinity rather than collapsing it to its zero real coercion. -/
noncomputable def twoPowCover (n : ℝ≥0∞) : ℝ≥0∞ :=
  if n = ⊤ then ⊤ else (2 : ℝ≥0∞) ^ n.toReal

/-- Infinity remains infinity after exponentiating an extended count. -/
@[simp] theorem twoPowCover_top : twoPowCover ⊤ = ⊤ := by
  simp [twoPowCover]

/-- For a finite natural covering count, extended exponentiation is
the ordinary power of two. -/
@[simp] theorem twoPowCover_natCast (n : ℕ) :
    twoPowCover (n : ℝ≥0∞) = (2 : ℝ≥0∞)^n := by
  rw [twoPowCover, ite_eq_right (by simp), ENNReal.toReal_natCast, ENNReal.rpow_natCast]

/-- Exponentiating an extended covering count is monotone, including
when the larger count is infinite. -/
theorem twoPowCover_mono : Monotone twoPowCover := by
  intro n m h
  by_cases hm : m = ⊤
  · simp [hm]
  · have hn : n ≠ ⊤ := fun e => hm (top_le_iff.mp (e ▸ h))
    rw [twoPowCover, ite_eq_right hn, twoPowCover, ite_eq_right hm]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (ENNReal.toReal_mono hm h)

/-- The scalar jump applied to one positive finite gauge weight. At zero
it is defined to be zero, as in the continuous scale extension. -/
noncomputable def coverJumpWeight (a : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 then 0 else (2 : ℝ≥0∞) ^ (-a.toReal⁻¹)

private theorem coverJumpWeight_pos {a : ℝ≥0∞} (ha : a ≠ 0) : 0 < coverJumpWeight a := by
  rw [coverJumpWeight, ite_eq_right (fun h => (ha h).elim)]
  exact ENNReal.rpow_pos (by norm_num) (by norm_num)

private theorem regular_mul_le_one {a N : ℝ≥0∞}
    (ha0 : a ≠ 0) (h : N*a ≤ 1) :
    N ≠ ⊤ ∧ N.toReal ≤ a.toReal⁻¹ := by
  have ht : N ≠ ⊤ := by
    intro heq
    rw [heq, ENNReal.top_mul ha0] at h
    exact (not_le_of_gt ENNReal.one_lt_top) h
  have hA : N ≤ a⁻¹ := ENNReal.le_inv_iff_mul_le.2 h
  have hI : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  exact ⟨ht, by simpa only [ENNReal.toReal_inv] using
    (ENNReal.toReal_le_toReal ht hI).2 hA⟩

/-- If the base count has mass at most one and the target gauge is at
most half the base gauge, an exponential upper covering bound gives
the jump-mass bound (2^{-1/(2b)}). -/
theorem coverJumpMass_upper {N H a b : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (hscale : 2*b ≤ a) (hbound : H ≤ twoPowCover N) (h : N*a ≤ 1) :
    H * coverJumpWeight b ≤ (2 : ℝ≥0∞) ^ (-(b.toReal⁻¹/2)) := by
  obtain ⟨ht,hN⟩ := regular_mul_le_one ha0 h
  have ha : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hb : 0 < b.toReal := ENNReal.toReal_pos hb0 hbt
  have hs : 2*b.toReal ≤ a.toReal := by
    have H := ENNReal.toReal_mono hat hscale
    simpa using H
  have hi : a.toReal⁻¹ ≤ b.toReal⁻¹/2 := by
    have inv := inv_anti₀ (by positivity : 0 < 2*b.toReal) hs
    simpa only [mul_inv, div_eq_mul_inv, mul_comm] using inv
  calc
    H * coverJumpWeight b ≤ twoPowCover N * coverJumpWeight b :=
      mul_le_mul' hbound le_rfl
    _ = (2 : ℝ≥0∞) ^ (N.toReal - b.toReal⁻¹) := by
      rw [twoPowCover, coverJumpWeight, ite_eq_right ht, ite_eq_right hb0, sub_eq_add_neg,
        ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A jump-mass bound of one and exponential lower covering bound
force the base count to be at most (1/a+1). The additive one allows
the empty subset to be absent from the hyperspace. -/
theorem coverCount_lower {N H a : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (hbound : twoPowCover N ≤ H+1) (h : H * coverJumpWeight a ≤ 1) :
    N ≠ ⊤ ∧ N.toReal ≤ a.toReal⁻¹+1 := by
  have hJ0 : coverJumpWeight a ≠ 0 := (coverJumpWeight_pos ha0).ne'
  obtain ⟨ht,hH⟩ := regular_mul_le_one hJ0 h
  have hO : (H+1 : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ht, by norm_num⟩
  have hNt : N ≠ ⊤ := by
    intro hn
    simp only [twoPowCover, hn] at hbound
    exact hO (top_le_iff.mp hbound)
  refine ⟨hNt,?_⟩
  have hH' : H ≤ (coverJumpWeight a)⁻¹ := ENNReal.le_inv_iff_mul_le.2 h
  have hInv : (coverJumpWeight a)⁻¹ = (2 : ℝ≥0∞) ^ a.toReal⁻¹ := by
    rw [coverJumpWeight, ite_eq_right ha0, ← ENNReal.rpow_neg, neg_neg]
  rw [hInv] at hH'
  have hone : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ a.toReal⁻¹ :=
    ENNReal.one_le_rpow (by norm_num) (inv_pos.mpr (ENNReal.toReal_pos ha0 hat))
  have hpow : (2 : ℝ≥0∞) ^ N.toReal ≤ (2 : ℝ≥0∞) ^ (a.toReal⁻¹+1) := by
    calc
      _ = twoPowCover N := by simp only [twoPowCover, ite_eq_right hNt]
      _ ≤ H+1 := hbound
      _ ≤ (2 : ℝ≥0∞)^a.toReal⁻¹ + (2 : ℝ≥0∞)^a.toReal⁻¹ := add_le_add hH' hone
      _ = _ := by
        rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one, mul_two]
  apply le_of_not_gt
  intro H
  exact (not_lt_of_ge hpow) (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) H)

/-- The lower covering bound transfers a small jump mass to the base,
with one additive gauge weight for the absent empty compact subset. -/
theorem coverMass_lower {N H a b : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (hbound : twoPowCover N ≤ H+1) (h : H * coverJumpWeight a ≤ 1) :
    N * b ≤ a⁻¹*b+b := by
  obtain ⟨hNt,hN⟩ := coverCount_lower ha0 hat hbound h
  have hinv : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  have hI : a⁻¹+1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hinv,by norm_num⟩
  have hh : N ≤ a⁻¹+1 := (ENNReal.toReal_le_toReal hNt hI).1 (by
    simpa only [ENNReal.toReal_add hinv ENNReal.one_ne_top, ENNReal.toReal_inv,
      ENNReal.toReal_one] using hN)
  calc
    _ ≤ (a⁻¹+1)*b := mul_le_mul' hh le_rfl
    _ = _ := by rw [add_mul, one_mul]

end Kolmogorov.PointToSet
