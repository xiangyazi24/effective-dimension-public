/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAxisGeometry
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Interval.Set.Basic

/-!
# Slope-grid localization for the OSW axis chart

The control coordinates at a pin are the slope parameter and the intercept
`v + a*u`; the geometric slope is therefore `-a`. Chart overlap with a
separated pin either forces a large parameter tolerance, or localizes the
first parameter to an explicit interval of slope-grid indices.
-/

namespace Kolmogorov.PointToSet

/-- Two close axis-chart records through separated pins localize the first
grid index, or force a large parameter tolerance. The grid is affine, with
origin `a₀` and positive mesh `δ`. An optional nonnegative error `η`
allows `a₁` to be a nearby slope rather than the exact grid centre. -/
theorem axis_slope_grid_index_or_parameter_gap
    (u₁ v₁ u₂ v₂ a₁ a₂ M L ρ d a₀ δ η : ℝ) (i : ℤ)
    (hρ : 0 ≤ ρ) (hd : 0 < d) (hu₂ : |u₂| ≤ M) (hL : |a₁| ≤ L)
    (hsep : d ≤ max |u₁-u₂| |v₁-v₂|)
    (ha : |a₂-a₁| ≤ ρ)
    (hb : |(v₁+a₁*u₁) - (v₂+a₂*u₂)| ≤ ρ)
    (hδ : 0 < δ)
    (hgrid : |a₀ + δ * (i : ℝ) - a₁| ≤ η) :
    d ≤ 2*(M+1)*ρ ∨
      (d / (2*(L+1)) ≤ |u₁-u₂| ∧
        (i : ℝ) ∈ Set.Icc
          (((-(v₁-v₂)/(u₁-u₂)) - a₀ - (2*(L+1)*(M+1)*ρ/d + η)) / δ)
          (((-(v₁-v₂)/(u₁-u₂)) - a₀ + (2*(L+1)*(M+1)*ρ/d + η)) / δ)) := by
  have hL' : |-a₁| ≤ L := by simpa only [abs_neg] using hL
  have ha' : |(-a₂)-(-a₁)| ≤ ρ := by
    rw [show (-a₂)-(-a₁) = -(a₂-a₁) by ring, abs_neg]
    exact ha
  have hb' : |(v₁-(-a₁)*u₁) - (v₂-(-a₂)*u₂)| ≤ ρ := by
    simpa only [neg_mul, sub_neg_eq_add] using hb
  rcases axis_secant_slope_or_parameter_gap u₁ v₁ u₂ v₂ (-a₁) (-a₂)
      M L ρ d hρ hd hu₂ hL' hsep ha' hb' with hgap | ⟨hsep', hnear⟩
  · exact Or.inl hgap
  · right
    refine ⟨hsep', ?_⟩
    let s : ℝ := -(v₁-v₂)/(u₁-u₂)
    let r : ℝ := 2*(L+1)*(M+1)*ρ/d
    have hs : |a₁ - s| ≤ r := by
      change |-a₁ - (v₁-v₂)/(u₁-u₂)| ≤ r at hnear
      rw [show a₁-s = -(-a₁ - (v₁-v₂)/(u₁-u₂)) by dsimp [s]; rw [neg_div]; ring,
        abs_neg]
      exact hnear
    have hi : |a₀ + δ * (i : ℝ) - s| ≤ r + η := by
      rw [show a₀ + δ * (i : ℝ) - s =
        (a₀ + δ * (i : ℝ) - a₁) + (a₁ - s) by ring]
      exact (abs_add_le _ _).trans (by linarith only [hgrid, hs])
    rcases abs_le.mp hi with ⟨hla, hra⟩
    change (s-a₀-(r+η))/δ ≤ (i : ℝ) ∧ (i : ℝ) ≤ (s-a₀+(r+η))/δ
    constructor
    · apply (div_le_iff₀ hδ).2
      linarith only [hla]
    · apply (le_div_iff₀ hδ).2
      linarith only [hra]

end Kolmogorov.PointToSet
