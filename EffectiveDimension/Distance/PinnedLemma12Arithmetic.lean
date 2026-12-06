/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-! The separation exponent and integer description budget in Stull's Lemma 12. -/

namespace EffectiveDimension.StullLemma12

/-- Below the expensive branch, the separation deficit costs at most
twice its ceiling in planar index bits. The bound permits the endpoint
where the deficit is zero. -/
theorem separation_budget (r : ℕ) (s ε η overhead k : ℝ)
    (hs : 0 ≤ s) (hsr : s ≤ (r : ℝ))
    (hoverhead : overhead < ε * (r : ℝ) / 2)
    (hlow : η * (r : ℝ) +
      min (ε * (r : ℝ)) ((r : ℝ) - s - ε * (r : ℝ)) ≤ k)
    (hcap : k ≤ (η + ε / 2) * (r : ℝ) + overhead) :
    ∃ m : ℕ, m ≤ r ∧ (r : ℝ) - s ≤ (m : ℝ) ∧
      2 * (m : ℝ) ≤ 3 * ε * (r : ℝ) + 2 * overhead + 2 := by
  let m := ⌈(r : ℝ) - s⌉₊
  have hb : (r : ℝ) - s - ε * (r : ℝ) < ε * (r : ℝ) := by
    by_contra! h
    rw [min_eq_left h] at hlow
    nlinarith
  rw [min_eq_right hb.le] at hlow
  have hscale : (r : ℝ) - s ≤ 3 * ε * (r : ℝ) / 2 + overhead := by nlinarith
  have hce := Nat.ceil_lt_add_one (sub_nonneg.mpr hsr)
  refine ⟨m, Nat.ceil_le.mpr (sub_le_self _ hs),
    Nat.le_ceil _, ?_⟩
  change (↑m : ℝ) < ((r : ℝ) - s) + 1 at hce
  linarith

/-- Slope-`τ` form of `separation_budget`: with the expensive branch
`τ (r - s) - ε r`, the deficit `r - s` costs at most `(3 ε r + 2 overhead)/τ`
plus rounding. Fiedler–Stull (2408.00889), Lemma 20. -/
theorem separation_budget_slope (r : ℕ) (τ s ε η overhead k : ℝ) (hτ : 0 < τ)
    (hs : 0 ≤ s) (hsr : s ≤ (r : ℝ))
    (hoverhead : overhead < ε * (r : ℝ) / 2)
    (hlow : η * (r : ℝ) +
      min (ε * (r : ℝ)) (τ * ((r : ℝ) - s) - ε * (r : ℝ)) ≤ k)
    (hcap : k ≤ (η + ε / 2) * (r : ℝ) + overhead) :
    ∃ m : ℕ, m ≤ r ∧ (r : ℝ) - s ≤ (m : ℝ) ∧
      2 * τ * (m : ℝ) ≤ 3 * ε * (r : ℝ) + 2 * overhead + 2 * τ := by
  let m := ⌈(r : ℝ) - s⌉₊
  have hb : τ * ((r : ℝ) - s) - ε * (r : ℝ) < ε * (r : ℝ) := by
    by_contra! h
    rw [min_eq_left h] at hlow
    nlinarith
  rw [min_eq_right hb.le] at hlow
  have hscale : τ * ((r : ℝ) - s) ≤ 3 * ε * (r : ℝ) / 2 + overhead := by nlinarith
  have hce := Nat.ceil_lt_add_one (sub_nonneg.mpr hsr)
  refine ⟨m, Nat.ceil_le.mpr (sub_le_self _ hs), Nat.le_ceil _, ?_⟩
  change (↑m : ℝ) < ((r : ℝ) - s) + 1 at hce
  have := mul_le_mul_of_nonneg_left hce.le hτ.le
  nlinarith

/-- The maximum permitted length of a simulated program is obtained by a
ceiling, with one bit of rounding slack. -/
theorem cap_rounding (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < x + 1 :=
  ⟨Nat.le_ceil x, Nat.ceil_lt_add_one hx⟩

/-- Turning the real logarithmic separation into an integer deficit exactly
preserves the required radius comparison. -/
theorem separated_power (r m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (h : (r : ℝ) + Real.logb 2 δ ≤ (m : ℝ)) :
    δ ≤ (2 : ℝ) ^ ((m : ℝ) - r) := by
  have hineq : Real.logb 2 δ ≤ (m : ℝ) - r := by linarith
  have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hineq
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hδ] at ht

end EffectiveDimension.StullLemma12
