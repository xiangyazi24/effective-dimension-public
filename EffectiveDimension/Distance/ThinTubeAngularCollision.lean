/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialDirectionStrip
import EffectiveDimension.Distance.FiedlerStullTubeRadial

/-! # Angular collisions lie in a thin strip
A geometric input for the Kaufman-energy seed in the high-pin case of
Orponen–Shmerkin–Wang, arXiv:2209.00348, §2. -/

namespace Kolmogorov.PointToSet

open Metric MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

private def wedge (a b : PlanePoint) : ℝ := a 0 * b 1 - a 1 * b 0

private theorem inner_coordinate (a b : PlanePoint) :
    ⟪a,b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private theorem wedge_norm_bound (a b : PlanePoint) :
    |wedge a b| ≤ ‖a‖ * ‖b‖ := by
  have h : wedge a b = ⟪radialRightAngle a, b⟫_ℝ := by
    rw [inner_coordinate]
    simp [wedge, radialRightAngle]
    ring
  rw [h, ← norm_radialRightAngle a]
  exact abs_real_inner_le_norm _ _

private theorem pinnedRadialDirection_scale (x y : PlanePoint) (hxy : x ≠ y) :
    dist y x • pinnedRadialDirection x y = y - x := by
  rw [dist_eq_norm, pinnedRadialDirection, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)), one_smul]

private theorem wedge_dist_to_line (e u : PlanePoint) (he : ‖e‖ = 1) :
    ‖u - ⟪e,u⟫_ℝ • e‖ = |wedge e u| := by
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 _ e
    rw [he, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs] using h.symm
  have hdecomp : u - ⟪e,u⟫_ℝ • e = wedge e u • radialRightAngle e := by
    ext i
    fin_cases i
    · simp [inner_coordinate, wedge, radialRightAngle]
      linear_combination -(u 0) * hsq
    · simp [inner_coordinate, wedge, radialRightAngle]
      linear_combination -(u 1) * hsq
  rw [hdecomp, norm_smul, Real.norm_eq_abs, norm_radialRightAngle, he, mul_one]

/-- If the two radial directions from x to distinct targets y,z are within
δ, then x lies in a tube along the target secant, of half-width
`dist y x * dist z x * δ / dist z y`. This is the geometric estimate
used to turn angular collisions into pin-strip mass in a Kaufman-energy
argument, as in Orponen–Shmerkin–Wang, arXiv:2209.00348, §2. -/
theorem pin_mem_secantTube_of_radial_collision
    (x y z : PlanePoint) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {δ : ℝ}
    (hδ : dist (pinnedRadialDirection x y) (pinnedRadialDirection x z) < δ) :
    x ∈ pinLineTube y (pinnedRadialDirection y z)
      (dist y x * dist z x * δ / dist z y) := by
  let u := pinnedRadialDirection x y
  let v := pinnedRadialDirection x z
  let e := pinnedRadialDirection y z
  have hu : ‖u‖ = 1 := pinnedRadialDirection_unit x y hxy
  have he : ‖e‖ = 1 := pinnedRadialDirection_unit y z hyz
  have hy : 0 < dist y x := dist_pos.mpr hxy.symm
  have hz : 0 < dist z x := dist_pos.mpr hxz.symm
  have hd : 0 < dist z y := dist_pos.mpr hyz.symm
  have hs : dist z y * wedge e (x-y) = dist y x * dist z x * wedge u (v-u) := by
    have h₁ : dist z y * wedge e (x-y) = wedge (z-y) (x-y) := by
      rw [← pinnedRadialDirection_scale y z hyz]
      simp only [e, wedge, PiLp.smul_apply, smul_eq_mul]
      ring
    have h₂ : dist y x * dist z x * wedge u (v-u) = wedge (y-x) (z-x) := by
      rw [← pinnedRadialDirection_scale x y hxy, ← pinnedRadialDirection_scale x z hxz]
      simp only [u, v, wedge, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [h₁,h₂]
    simp only [wedge, PiLp.sub_apply]
    ring
  refine ⟨⟪e,x-y⟫_ℝ, ?_⟩
  rw [dist_eq_norm, show x - (y + ⟪e,x-y⟫_ℝ • e) =
    (x-y) - ⟪e,x-y⟫_ℝ • e by abel, wedge_dist_to_line e _ he]
  apply (lt_div_iff₀ hd).2
  have habs := congrArg abs hs
  rw [abs_mul, abs_of_pos hd, abs_mul, abs_of_pos (mul_pos hy hz)] at habs
  rw [mul_comm |wedge e (x-y)|, habs]
  apply mul_lt_mul_of_pos_left _ (mul_pos hy hz)
  calc
    _ ≤ ‖u‖ * ‖v-u‖ := wedge_norm_bound _ _
    _ = dist u v := by rw [hu, one_mul, dist_eq_norm, norm_sub_rev]
    _ < δ := hδ

/-- A power bound on the pin measure of secant tubes gives the angular
collision mass estimate at the same exponent. The radius is proportional
to the angular scale divided by the target separation. Orponen–Shmerkin–Wang,
arXiv:2209.00348, §2, high-pin seed. -/
theorem radialCollision_measure_le_of_secantTube
    (μ : Measure PlanePoint) (y z : PlanePoint) (hyz : y ≠ z)
    {L C β δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hpin : ∀ᵐ x ∂μ, (x ≠ y ∧ x ≠ z) ∧ (dist y x ≤ L ∧ dist z x ≤ L))
    (htube : ∀ r : ℝ, 0 < r →
      μ (pinLineTube y (pinnedRadialDirection y z) r) ≤
        ENNReal.ofReal (C * r ^ β)) :
    μ {x | dist (pinnedRadialDirection x y) (pinnedRadialDirection x z) < δ} ≤
      ENNReal.ofReal (C * ((L * L * δ) / dist z y) ^ β) := by
  have hsep : 0 < dist z y := dist_pos.mpr hyz.symm
  refine (measure_mono_ae ?_).trans
    (htube ((L * L * δ) / dist z y) (by positivity))
  filter_upwards [hpin] with x hx hc
  obtain ⟨t,ht⟩ := pin_mem_secantTube_of_radial_collision x y z hx.1.1 hx.1.2 hyz hc
  refine ⟨t, ht.trans_le (div_le_div_of_nonneg_right ?_ hsep.le)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hx.2.1 hx.2.2 dist_nonneg hL.le) hδ.le

end Kolmogorov.PointToSet
