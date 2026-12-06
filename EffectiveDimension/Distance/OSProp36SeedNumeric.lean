/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmThmB1

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Proposition 3.6 of Orponen–Shmerkin: explicit sufficient numerical conditions
for the fine-scale seed. -/
theorem os36_seed_numeric {α κ η Cμ Cν t : ℝ}
    (hα0 : 0 < α) (hκ1 : κ ≤ 1) (hη : 0 < η)
    (hCμ : 0 < Cμ) (hCν : 0 < Cν) (ht : 0 < t) (ht1 : t ≤ 1)
    (hu3 : 3 * t ^ (η / 2) ≤ 1)
    (hbb : (6 * (3 + 264 * Cν)) * t ^ (κ - 5 * η / 2) ≤ 1)
    (hcc : (44 * Cμ * (3 * (3 + 264 * Cν)) ^ α) *
      t ^ (κ * α / 2 - 2 * η * α - 3 * η) ≤ 1) :
      t ≤ 1 ∧
      2 * (3 * t + 88 * (Cν * (3 * t) ^ κ) / (t ^ η) ^ 2) ≤ t ^ (η / 2) / 3 ∧
      2 * t ^ η + t ^ (η / 2) / 3 ≤ t ^ (η / 2) ∧
      (2 / t ^ η) ^ 2 * ((8 / t ^ η + 3) *
        (Cμ * (3 * (3 * t + 88 * (Cν * (3 * t) ^ κ) / (t ^ η) ^ 2)) ^ α)) ≤
        t ^ (κ * α / 2) := by
  set W₀ := 3 + 264 * Cν with hW₀
  have hW₀0 : 0 < W₀ := by positivity
  set m := κ * α / 2 - 2 * η * α - 3 * η with hmdef
  set u := t ^ (η / 2) with hudef
  set a := t ^ η with hadef
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht _
  have hua : a = u * u := by rw [hudef, hadef, ← Real.rpow_add ht]; congr 1; ring
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht.le ht1 hη.le
  set v := t ^ (κ - 2 * η) with hvdef
  have hv0 : 0 < v := Real.rpow_pos_of_pos ht _
  have hva : v * a ^ 2 = t ^ κ := by
    rw [hvdef, hadef, sq, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have h3k : (3 * t) ^ κ ≤ 3 * t ^ κ := by
    rw [Real.mul_rpow (by norm_num) ht.le]
    have : (3 : ℝ) ^ κ ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hκ1
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht.le _)
  have htv : t ≤ v := by
    have := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith : κ - 2 * η ≤ 1)
    rwa [Real.rpow_one] at this
  set w := 3 * t + 88 * (Cν * (3 * t) ^ κ) / a ^ 2 with hwdef
  have hw0 : 0 < w := by positivity
  have hw : w ≤ W₀ * v := by
    have h1 : 88 * (Cν * (3 * t) ^ κ) / a ^ 2 ≤ 264 * Cν * v := by
      rw [div_le_iff₀ (by positivity)]
      calc
        88 * (Cν * (3 * t) ^ κ) ≤ 88 * (Cν * (3 * t ^ κ)) := by gcongr
        _ = 264 * Cν * (v * a ^ 2) := by rw [hva]; ring
        _ = 264 * Cν * v * a ^ 2 := by ring
    rw [hwdef, hW₀]
    nlinarith
  have hvsplit : v = t ^ (κ - 5 * η / 2) * u := by
    rw [hvdef, hudef, ← Real.rpow_add ht]; congr 1; ring
  refine ⟨ht1, ?_, ?_, ?_⟩
  · have : 2 * (W₀ * v) ≤ u / 3 := by
      rw [hvsplit]
      have h := mul_le_mul_of_nonneg_right hbb hu0.le
      nlinarith
    linarith
  · rw [hua]
    nlinarith
  · have hK1 : 8 / a + 3 ≤ 11 / a := by
      rw [div_add' _ _ _ ha0.ne', div_le_div_iff_of_pos_right ha0]
      linarith
    have hw3 : (3 * w) ^ α ≤ (3 * W₀) ^ α * t ^ ((κ - 2 * η) * α) := by
      calc
        (3 * w) ^ α ≤ (3 * W₀ * v) ^ α := Real.rpow_le_rpow (by positivity) (by nlinarith) hα0.le
        _ = (3 * W₀) ^ α * v ^ α := Real.mul_rpow (by positivity) hv0.le
        _ = _ := by rw [hvdef, ← Real.rpow_mul ht.le]
    have ha3 : a ^ 3 = t ^ (3 * η) := by
      rw [hadef, ← Real.rpow_mul_natCast ht.le]; congr 1; push_cast; ring
    have hsplit : t ^ ((κ - 2 * η) * α) = t ^ (κ * α / 2) * t ^ m * a ^ 3 := by
      rw [ha3, ← Real.rpow_add ht, ← Real.rpow_add ht, hmdef]; congr 1; ring
    have hCw : 0 ≤ Cμ * (3 * w) ^ α := by positivity
    calc
      _ ≤ (2 / a) ^ 2 * (11 / a * (Cμ * ((3 * W₀) ^ α * t ^ ((κ - 2 * η) * α)))) := by
        gcongr
      _ = (44 * Cμ * (3 * W₀) ^ α * t ^ m) * t ^ (κ * α / 2) := by
        rw [hsplit]; field_simp; ring
      _ ≤ 1 * t ^ (κ * α / 2) := mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg ht.le _)
      _ = _ := one_mul _

end Kolmogorov.PointToSet
