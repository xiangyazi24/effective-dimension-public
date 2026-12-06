/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import EffectiveDimension.Distance.RadialDirectionStrip

/-! # Turning radial fibre growth back into tube growth
The high-pin energy seed for Orponen–Shmerkin–Wang,
arXiv:2209.00348, §2. -/

namespace Kolmogorov.PointToSet

open Metric MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

private theorem inner_rot_self_zero (e : PlanePoint) :
    ⟪e, radialRightAngle e⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, radialRightAngle]
  simp
  ring

private theorem rotate_rotate (e : PlanePoint) :
    radialRightAngle (radialRightAngle e) = -e := by
  ext i
  fin_cases i <;> simp [radialRightAngle]

private theorem direction_in_caps_of_mem_pinLineTube
    (x e y : PlanePoint) (he : ‖e‖ = 1) {r g : ℝ}
    (hr : 0 < r) (hg : 0 < g) (hsep : g ≤ dist y x)
    (hy : y ∈ pinLineTube x e r) :
    pinnedRadialDirection x y ∈ ball e (2*(r/g)) ∪ ball (-e) (2*(r/g)) := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [dist_self] at hsep
    exact (not_le_of_gt hg) hsep
  have hrot : ‖radialRightAngle e‖ = 1 := (norm_radialRightAngle e).trans he
  have hinner : |⟪pinnedRadialDirection x y, radialRightAngle e⟫_ℝ| < r/g := by
    obtain ⟨t,ht⟩ := hy
    have hn : ‖y - x‖ = dist y x := dist_eq_norm y x |>.symm
    have ht0 : |⟪y - x, radialRightAngle e⟫_ℝ| < r := by
      have hid : ⟪y - x, radialRightAngle e⟫_ℝ =
          ⟪y - (x+t • e), radialRightAngle e⟫_ℝ := by
        rw [show y - (x+t • e) = (y-x) - t • e by abel]
        simp only [inner_sub_left, real_inner_smul_left, inner_rot_self_zero, mul_zero, sub_zero]
      rw [hid]
      exact (abs_real_inner_le_norm _ _).trans_lt
        (by simpa only [hrot, mul_one, ← dist_eq_norm] using ht)
    rw [pinnedRadialDirection, real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity)]
    have hd : 0 < ‖y - x‖ := by rw [hn]; exact hg.trans_le hsep
    calc
      _ < (‖y-x‖)⁻¹ * r := mul_lt_mul_of_pos_left ht0 (inv_pos.mpr hd)
      _ ≤ g⁻¹ * r := mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hd hg).2 (hn.symm ▸ hsep)) hr.le
      _ = r/g := by ring
  have h := radialDirection_strip_subset hrot (div_pos hr hg)
    (show pinnedRadialDirection x y ∈
      {u ∈ Metric.sphere (0 : PlanePoint) 1 |
        |⟪u,radialRightAngle e⟫_ℝ| < r/g} from
      ⟨pinnedRadialDirection_mem_sphere hxy,hinner⟩)
  simpa [rotate_rotate, union_comm] using h

/-- For targets uniformly separated from the pin, a radial ball-growth
estimate gives a tube-growth estimate with two angular caps and the exact
loss from separation. Orponen–Shmerkin–Wang, arXiv:2209.00348, §2. -/
theorem pinLineTube_measure_le_of_radialBall
    (ν : Measure PlanePoint) (x e : PlanePoint) (he : ‖e‖ = 1)
    {r g : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hsep : ∀ᵐ y ∂ν, g ≤ dist y x) {K : ℝ≥0∞} {β : ℝ}
    (hb : ∀ c : PlanePoint, ∀ s : ℝ, 0 < s →
      radialPushforward ν x (ball c s) ≤ K * (ENNReal.ofReal (2*s)) ^ β) :
    ν (pinLineTube x e r) ≤ 2 * K * (ENNReal.ofReal (4*(r/g))) ^ β := by
  let w := 2*(r/g)
  let U := ball e w ∪ ball (-e) w
  have hU : MeasurableSet U := isOpen_ball.measurableSet.union isOpen_ball.measurableSet
  have hle : ν (pinLineTube x e r) ≤ ν (pinnedRadialDirection x ⁻¹' U) := by
    apply measure_mono_ae
    filter_upwards [hsep] with y hy ht
    exact direction_in_caps_of_mem_pinLineTube x e y he hr hg hy ht
  rw [← radialPushforward_apply hU] at hle
  have hw : 0 < w := by dsimp [w]; positivity
  refine hle.trans ((measure_union_le _ _).trans ((add_le_add (hb e w hw) (hb (-e) w hw)).trans_eq ?_))
  rw [← two_mul, ← mul_assoc]
  have heq : 2*w = 4*(r/g) := by dsimp [w]; ring
  rw [heq]

/-- An affine tube containing a pin is contained in the tube of twice
the half-width with parallel axis through that pin. This accommodates the
literal tube convention in Orponen–Shmerkin–Wang, arXiv:2209.00348,
Definition 2.1, as well as the centered fibre interface. -/
theorem pinLineTube_subset_centered_of_mem
    (z e x : PlanePoint) {r : ℝ} (hx : x ∈ pinLineTube z e r) :
    pinLineTube z e r ⊆ pinLineTube x e (2*r) := by
  obtain ⟨s,hs⟩ := hx
  intro y hy
  obtain ⟨t,ht⟩ := hy
  refine ⟨t-s,?_⟩
  have hd : dist (z+t • e) (x+(t-s) • e) = dist (z+s • e) x := by
    simp only [dist_eq_norm,sub_smul]
    congr 1
    abel
  have htri := dist_triangle y (z+t • e) (x+(t-s) • e)
  rw [hd,dist_comm _ x] at htri
  linarith

end Kolmogorov.PointToSet
