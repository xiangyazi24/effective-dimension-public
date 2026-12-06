/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import EffectiveDimension.Distance.OSWSlopeBand
import EffectiveDimension.Distance.OSWStripTubeCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Signed chart tubes versus the geometric open tube about a line through the pin. -/
namespace Kolmogorov.PointToSet

open Set

/-- Horizontal slope chart: parameter `a` describes geometric slope `-a`. -/
noncomputable def oswSlopeUnit (a : ℝ) : PlanePoint :=
  ‖oswBandPlane (1,-a)‖⁻¹ • oswBandPlane (1,-a)

private theorem slopeVector_ne (a : ℝ) : oswBandPlane (1,-a) ≠ 0 := by
  intro h
  have hx := congrArg (fun x : PlanePoint => x.ofLp 0) h
  change (1 : ℝ) = 0 at hx
  norm_num at hx

/-- The unit vector of a slope has norm one. -/
theorem norm_oswSlopeUnit (a : ℝ) : ‖oswSlopeUnit a‖ = 1 := by
  have hp : 0 < ‖oswBandPlane (1,-a)‖ := norm_pos_iff.mpr (slopeVector_ne a)
  rw [oswSlopeUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

/-- A closed signed-residual chart tube lies in the actual open geometric
tube of every strictly larger radius. In particular radius `2*w` works
for positive chart width `w`. -/
theorem oswThroughPinTube_subset_pinLineTube
    (x : PlanePoint) (a w r : ℝ) (hw : w < r) :
    (fun y : PlanePoint => (y.ofLp 0,y.ofLp 1)) ⁻¹'
      oswThroughPinTube (x.ofLp 0,x.ofLp 1) a w ⊆ pinLineTube x (oswSlopeUnit a) r := by
  intro y hy
  change |(y.ofLp 1 + a*y.ofLp 0)-(x.ofLp 1+a*x.ofLp 0)| ≤ w at hy
  let v := oswBandPlane (1,-a)
  let d := y.ofLp 0-x.ofLp 0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr (slopeVector_ne a)
  have hmul : (d * ‖v‖) • oswSlopeUnit a = d • v := by
    change (d * ‖v‖) • (‖v‖⁻¹ • v) = d • v
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hpos.ne',mul_one]
  refine ⟨d * ‖v‖, ?_⟩
  rw [hmul]
  have hsq : dist y (x+d • v)^2 =
      |(y.ofLp 1+a*y.ofLp 0)-(x.ofLp 1+a*x.ofLp 0)|^2 := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change |y.ofLp 0-(x.ofLp 0+d*1)|^2 +
      |y.ofLp 1-(x.ofLp 1+d*(-a))|^2 = _
    have h0 : y.ofLp 0-(x.ofLp 0+d*1) = 0 := by dsimp [d]; ring
    have h1 : y.ofLp 1-(x.ofLp 1+d*(-a)) =
        (y.ofLp 1+a*y.ofLp 0)-(x.ofLp 1+a*x.ofLp 0) := by dsimp [d]; ring
    rw [h0,h1]
    simp
  have hlen : dist y (x+d • v) =
      |(y.ofLp 1+a*y.ofLp 0)-(x.ofLp 1+a*x.ofLp 0)| := by
    nlinarith [dist_nonneg (x := y) (y := x+d • v),
      abs_nonneg ((y.ofLp 1+a*y.ofLp 0)-(x.ofLp 1+a*x.ofLp 0))]
  rw [hlen]
  exact hy.trans_lt hw

private theorem lineTube_subset_chart (x e : PlanePoint) (r a : ℝ) (i j : Fin 2)
    (ha : |a| ≤ 1) (he : e.ofLp j + a * e.ofLp i = 0) :
    pinLineTube x e r ⊆
      (fun y : PlanePoint => (y.ofLp i,y.ofLp j)) ⁻¹'
        oswThroughPinTube (x.ofLp i,x.ofLp j) a (2*r) := by
  intro y hy
  obtain ⟨t, ht⟩ := hy
  let p := x+t • e
  change dist y p < r at ht
  have hcoord (k : Fin 2) : |y.ofLp k - p.ofLp k| ≤ dist y p := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (y-p) k
  have hp : p.ofLp j + a*p.ofLp i = x.ofLp j + a*x.ofLp i := by
    change (x.ofLp j+t*e.ofLp j) + a*(x.ofLp i+t*e.ofLp i) = _
    linear_combination t * he
  change |(y.ofLp j + a*y.ofLp i) - (x.ofLp j+a*x.ofLp i)| ≤ 2*r
  rw [← hp, show (y.ofLp j+a*y.ofLp i) - (p.ofLp j+a*p.ofLp i) =
    (y.ofLp j-p.ofLp j) + a*(y.ofLp i-p.ofLp i) by ring]
  calc
    _ ≤ |y.ofLp j-p.ofLp j| + |a*(y.ofLp i-p.ofLp i)| := abs_add_le _ _
    _ ≤ dist y p + dist y p := by
      rw [abs_mul]
      exact add_le_add (hcoord j) (by
        calc
          |a| * |y.ofLp i-p.ofLp i| ≤ 1 * |y.ofLp i-p.ofLp i| :=
            mul_le_mul_of_nonneg_right ha (abs_nonneg _)
          _ ≤ dist y p := by rw [one_mul]; exact hcoord i)
    _ ≤ 2*r := by linarith only [ht]

private theorem boundedChartParam {u v : ℝ} (hu : u ≠ 0) (hle : |v| ≤ |u|) :
    ∃ a : ℝ, |a| ≤ 1 ∧ v+a*u=0 := by
  refine ⟨-v/u, ?_, ?_⟩
  · rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hu), one_mul]
    exact hle
  · field_simp [hu]
    ring

/-- Any tube of unit direction admits either the horizontal or the swapped
chart with bounded parameter. One may choose the chart before choosing
the radius or target point. -/
theorem pinLineTube_two_chart_cover (x e : PlanePoint) (he : ‖e‖ = 1) :
    ∃ a : ℝ, |a| ≤ 1 ∧
      ((∀ r : ℝ, pinLineTube x e r ⊆
        (fun y : PlanePoint => (y.ofLp 0,y.ofLp 1)) ⁻¹'
          oswThroughPinTube (x.ofLp 0,x.ofLp 1) a (2*r)) ∨
       (∀ r : ℝ, pinLineTube x e r ⊆
        (fun y : PlanePoint => (y.ofLp 1,y.ofLp 0)) ⁻¹'
          oswThroughPinTube (x.ofLp 1,x.ofLp 0) a (2*r))) := by
  have hn : ¬(e.ofLp 0 = 0 ∧ e.ofLp 1 = 0) := by
    rintro ⟨h0,h1⟩
    have hsq : ‖e‖^2 = |e.ofLp 0|^2+|e.ofLp 1|^2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      rfl
    norm_num [he,h0,h1] at hsq
  by_cases h : |e.ofLp 1| ≤ |e.ofLp 0|
  · have h0 : e.ofLp 0 ≠ 0 := by
      intro h0
      rw [h0,abs_zero] at h
      exact hn ⟨h0,abs_eq_zero.mp (le_antisymm h (abs_nonneg _))⟩
    obtain ⟨a,ha,hae⟩ := boundedChartParam h0 h
    exact ⟨a,ha,Or.inl (fun r => lineTube_subset_chart x e r a 0 1 ha hae)⟩
  · have h1 : e.ofLp 1 ≠ 0 := by
      intro h1
      rw [h1,abs_zero] at h
      exact h (abs_nonneg _)
    obtain ⟨a,ha,hae⟩ := boundedChartParam h1 (le_of_lt (lt_of_not_ge h))
    exact ⟨a,ha,Or.inr (fun r => lineTube_subset_chart x e r a 1 0 ha hae)⟩

end Kolmogorov.PointToSet
