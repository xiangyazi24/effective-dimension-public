/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite slope grids at all positive dyadic scales -/

namespace Kolmogorov.PointToSet

/-- Integer slope-grid indices covering the closed slope chart [-1,1]. -/
def oswDyadicSlopeIndices (k : ℕ) : Finset ℤ :=
  Finset.Icc (-(2:ℤ)^k) ((2:ℤ)^k)

/-- Each chart grid point remains in [-1,1]. -/
theorem abs_oswDyadicSlope_le_one (k : ℕ) (i : ℤ) (hi : i ∈ oswDyadicSlopeIndices k) :
    |(i:ℝ)*(1/2:ℝ)^k| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  have hl : -(2:ℝ)^k ≤ (i:ℝ) := by exact_mod_cast h₁
  have hr : (i:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast h₂
  rw [show (1/2:ℝ)^k = ((2:ℝ)^k)⁻¹ by rw [one_div, inv_pow], ← div_eq_mul_inv,
    abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  apply (div_le_one (by positivity)).mpr
  exact abs_le.mpr ⟨hl,hr⟩

/-- Every slope of the closed chart is within one mesh of an index in the
finite dyadic slope grid. This includes the endpoint slopes. -/
theorem exists_oswDyadicSlope_near (k : ℕ) (a : ℝ) (ha : |a| ≤ 1) :
    ∃ i ∈ oswDyadicSlopeIndices k, |a - (i:ℝ)*(1/2:ℝ)^k| ≤ (1/2:ℝ)^k := by
  let N : ℝ := 2^k
  have hN : 0 < N := by dsimp [N]; positivity
  let i : ℤ := ⌊a*N⌋
  have hi₀ : (i:ℝ) ≤ a*N := Int.floor_le _
  have hi₁ : a*N < (i:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨ha₀,ha₁⟩ := abs_le.mp ha
  have hil : -(2:ℤ)^k ≤ i := Int.le_floor.mpr (by
    push_cast
    change -N ≤ a*N
    nlinarith only [mul_le_mul_of_nonneg_right ha₀ hN.le])
  have hl : -N ≤ (i:ℝ) := by
    have hh : (↑ (-(2:ℤ)^k) : ℝ) ≤ (i:ℝ) := Int.cast_le.mpr hil
    push_cast at hh
    exact hh
  have hr : (i:ℝ) ≤ N := by
    nlinarith only [hi₀, mul_le_mul_of_nonneg_right ha₁ hN.le]
  refine ⟨i,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · exact_mod_cast (show -(2:ℝ)^k ≤ i from hl)
  · exact_mod_cast (show (i:ℝ) ≤ (2:ℝ)^k from hr)
  rw [show (1/2:ℝ)^k = N⁻¹ by dsimp [N]; rw [one_div, inv_pow], ← div_eq_mul_inv,
    abs_of_nonneg (by have := (div_le_iff₀ hN).mpr hi₀; linarith)]
  rw [← one_div]
  have h := (div_lt_div_iff_of_pos_right hN).mpr (show a*N-(i:ℝ)<1 by linarith)
  rw [sub_div, mul_div_cancel_right₀ _ hN.ne'] at h
  exact h.le

/-- For all positive widths at most 1, use a dyadic scale no smaller than
that width and strictly less than twice that width. -/
theorem exists_oswDyadicScale_near (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ k : ℕ, r ≤ (1/2:ℝ)^k ∧ (1/2:ℝ)^k < 2*r := by
  obtain ⟨k,hl,hh⟩ := exists_nat_pow_near_of_lt_one hr hr₁
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
  refine ⟨k,hh,?_⟩
  rw [pow_succ] at hl
  linarith

end Kolmogorov.PointToSet
