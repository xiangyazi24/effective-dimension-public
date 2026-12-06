/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace

noncomputable section

/-- An equal-radius chord is close to one of the two signed
perpendiculars to the radial direction. The error has the actual
scale ratio dist(y,z)/dist(x,y), and includes the antipodal case. -/
theorem pinnedChordDirection_signedQuarterTurn
    (x y z : PlanePoint) (hxy : x ≠ y) (hyz : y ≠ z)
    (heq : dist x y = dist x z) :
    let v := pinnedChordDirection y z
    let q := planarRotation (pinnedRadialDirection x y)
    dist v q ≤ dist y z / dist x y ∨
      dist v (-q) ≤ dist y z / dist x y := by
  intro v q
  let m : PlanePoint := (1 / 2 : ℝ) • (y + z)
  have hvm : ‖v‖ = 1 := pinnedChordDirection_unit y z hyz
  have hq : ‖q‖ = 1 := by
    change ‖planarRotation _‖ = 1
    rw [planarRotation_norm, pinnedRadialDirection_unit x y hxy]
  have hmhalf : m - y = (-(1 / 2 : ℝ)) • (y - z) := by
    dsimp [m]
    have hy : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by
      rw [← add_smul]
      norm_num
    calc
      _ = ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) -
          ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) :=
        congrArg₂ (· - ·) (smul_add _ _ _) hy.symm
      _ = _ := by rw [neg_smul, smul_sub]; abel
  have hnorm : ‖m - y‖ = dist y z / 2 := by
    rw [hmhalf, norm_smul, dist_eq_norm, Real.norm_eq_abs]
    norm_num
    ring
  by_cases hm : m = x
  · left
    have hcircle : dist y z = 2 * dist x y := by
      rw [hm, ← dist_eq_norm] at hnorm
      linarith
    rw [hcircle, mul_div_cancel_right₀ _ (dist_ne_zero.mpr hxy)]
    rw [dist_eq_norm]
    have ht := norm_sub_le v q
    linarith only [ht, hvm, hq]
  · have hproj : projectionScalar v m = projectionScalar v x := by
      change inner ℝ v m = inner ℝ v x
      rw [← sub_eq_zero, ← inner_sub_right]
      have h := (equidistant_chord_unit_directions x y z hxy hyz (show x ≠ m from fun h => hm h.symm) heq).1
      change inner ℝ v ((‖m-x‖)⁻¹ • (m-x)) = 0 at h
      rw [real_inner_smul_right, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hm)))
    have hnormdiff : ‖(m - x) - (y - x)‖ = dist y z / 2 := by
      rw [show (m - x) - (y - x) = m - y by abel, hnorm]
    have hdist := planar_normalization_dist_le (m - x) (y - x)
      (sub_ne_zero.mpr hm) (sub_ne_zero.mpr hxy.symm)
    have hdist' : ‖planarRotation (pinnedRadialDirection x m) - q‖ ≤
        dist y z / dist x y := by
      rw [← planarRotation_sub, planarRotation_norm]
      change ‖(‖m - x‖)⁻¹ • (m - x) - (‖y - x‖)⁻¹ • (y - x)‖ ≤ _
      rw [hnormdiff] at hdist
      rw [show dist x y = ‖y - x‖ by rw [dist_comm x y, dist_eq_norm]]
      convert hdist using 1
      ring
    have hn := planar_exact_normal m x v hm hvm hproj
    change v = _ ∨ v = -_ at hn
    rw [← planarRotation_smul, ← pinnedRadialDirection] at hn
    rcases hn with hn | hn
    · exact Or.inl (by rw [hn, dist_eq_norm]; exact hdist')
    · right
      rw [hn, dist_eq_norm]
      have hh : -planarRotation (pinnedRadialDirection x m) - -q =
          -(planarRotation (pinnedRadialDirection x m) - q) := by abel
      rw [hh, norm_neg]
      exact hdist'

end

end Kolmogorov.PointToSet
