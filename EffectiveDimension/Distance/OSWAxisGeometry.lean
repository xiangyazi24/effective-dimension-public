/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Slope–intercept control for pairs of axes through separated pins. -/

namespace Kolmogorov.PointToSet

/-- If two axes have close slopes and intercepts, the first axis has a
small secant error at the second pin. The bound is uniform on a bounded
horizontal coordinate chart. -/
theorem axis_secant_error_le
    (u₁ v₁ u₂ v₂ a₁ a₂ M ρ : ℝ)
    (hρ : 0 ≤ ρ) (hu₂ : |u₂| ≤ M)
    (ha : |a₂ - a₁| ≤ ρ)
    (hb : |(v₁ - a₁*u₁) - (v₂ - a₂*u₂)| ≤ ρ) :
    |(v₁ - v₂) - a₁ * (u₁ - u₂)| ≤ (M+1)*ρ := by
  have h : (v₁ - v₂) - a₁ * (u₁ - u₂) =
      ((v₁ - a₁*u₁) - (v₂ - a₂*u₂)) + (a₁-a₂)*u₂ := by ring
  rw [h]
  calc
    _ ≤ |(v₁ - a₁*u₁) - (v₂ - a₂*u₂)| + |(a₁-a₂)*u₂| := abs_add_le _ _
    _ ≤ ρ + ρ*M := by
      rw [abs_mul, abs_sub_comm a₁ a₂]
      exact add_le_add hb <| mul_le_mul ha hu₂ (abs_nonneg _) hρ
    _ = _ := by ring

/-- In a bounded slope chart, close axes through pins whose maximum
coordinate separation is at least d either have parameter error at least
d divided by twice the chart factor, or the first slope is within an
explicit radius of the secant slope. In the latter case the horizontal
separation is bounded below, so the secant division is nondegenerate. -/
theorem axis_secant_slope_or_parameter_gap
    (u₁ v₁ u₂ v₂ a₁ a₂ M L ρ d : ℝ)
    (hρ : 0 ≤ ρ) (hd : 0 < d) (hu₂ : |u₂| ≤ M)
    (hL : |a₁| ≤ L)
    (hsep : d ≤ max |u₁-u₂| |v₁-v₂|)
    (ha : |a₂-a₁| ≤ ρ)
    (hb : |(v₁-a₁*u₁) - (v₂-a₂*u₂)| ≤ ρ) :
    d ≤ 2*(M+1)*ρ ∨
      (d / (2*(L+1)) ≤ |u₁-u₂| ∧
        |a₁ - (v₁-v₂)/(u₁-u₂)| ≤ 2*(L+1)*(M+1)*ρ/d) := by
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans hL
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans hu₂
  have hE := axis_secant_error_le u₁ v₁ u₂ v₂ a₁ a₂ M ρ hρ hu₂ ha hb
  have hV : |v₁-v₂| ≤ L*|u₁-u₂| + (M+1)*ρ := by
    have heq : v₁-v₂ = a₁*(u₁-u₂) + ((v₁-v₂) - a₁*(u₁-u₂)) := by ring
    conv_lhs => rw [heq]
    exact (abs_add_le _ _).trans <| by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hL (abs_nonneg _)) hE
  by_cases hgap : d ≤ 2*(M+1)*ρ
  · exact Or.inl hgap
  · right
    have hden : 0 < 2*(L+1) := by positivity
    have hh : d / (2*(L+1)) ≤ |u₁-u₂| := by
      apply (div_le_iff₀ hden).mpr
      rcases le_max_iff.mp hsep with hh | hv
      · have hx := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(L+1) by linarith)
          (abs_nonneg (u₁-u₂))
        linarith
      · have hx : 0 ≤ |u₁-u₂| := abs_nonneg _
        nlinarith [hV, lt_of_not_ge hgap]
    refine ⟨hh, ?_⟩
    have hu : 0 < |u₁-u₂| := (div_pos hd hden).trans_le hh
    have hu' : u₁-u₂ ≠ 0 := abs_pos.mp hu
    have hid : a₁ - (v₁-v₂)/(u₁-u₂) =
        -((v₁-v₂)-a₁*(u₁-u₂))/(u₁-u₂) := by
      field_simp [hu']
      ring
    rw [hid, abs_div, abs_neg]
    calc
      _ ≤ ((M+1)*ρ) / |u₁-u₂| := div_le_div_of_nonneg_right hE hu.le
      _ ≤ ((M+1)*ρ) / (d/(2*(L+1))) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hd hden) hh
      _ = _ := by rw [div_div_eq_mul_div]; ring

end Kolmogorov.PointToSet
