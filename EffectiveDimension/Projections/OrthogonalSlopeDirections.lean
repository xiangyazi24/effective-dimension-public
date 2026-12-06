/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialLineCharts

/-!
# Slope parameters for orthogonal projections

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 1.4. Apart from two horizontal
directions, the two orientations of a normal give Lipschitz images of the
real slope parameter. Scaling the scalar projection preserves its dimension.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped ENNReal

noncomputable section

/-- The intercepts of lines of slope `h` through points of `Y`. -/
def slopeInterceptImage (h : ℝ) (Y : Set PlanePoint) : Set ℝ :=
  (fun z : PlanePoint => z 1 - h * z 0) '' Y

/-- Express the intercept projection using its unnormalized normal vector. -/
theorem slopeInterceptImage_eq_inner (h : ℝ) (Y : Set PlanePoint) :
    slopeInterceptImage h Y = (fun z => inner ℝ (lineParameters (-h) 1) z) '' Y := by
  unfold slopeInterceptImage
  congr 1
  funext z
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem dimH_intercept_le_scalar (e : PlanePoint) (he : e 1 ≠ 0) (Y : Set PlanePoint) :
    dimH (slopeInterceptImage (-(e 0 / e 1)) Y) ≤ dimH ((fun z => inner ℝ e z) '' Y) := by
  have hsub : slopeInterceptImage (-(e 0 / e 1)) Y ⊆
      (fun t : ℝ => (e 1)⁻¹ • t) '' ((fun z => inner ℝ e z) '' Y) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    simp only [smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
    field_simp [he]
    ring
  exact (dimH_mono hsub).trans ((lipschitzWith_smul ((e 1)⁻¹)).dimH_image_le _)

/-- A bound for the exceptional slopes also bounds all exceptional unit normals. -/
theorem dimH_orthogonalDirections_le_slopes (Y : Set PlanePoint) (u : ℝ≥0∞) :
    dimH {e : PlanePoint | e ∈ Metric.sphere 0 1 ∧
      dimH ((fun z => inner ℝ e z) '' Y) < u} ≤
      dimH {h : ℝ | dimH (slopeInterceptImage h Y) < u} := by
  let F : Set ℝ := {h | dimH (slopeInterceptImage h Y) < u}
  let g (b : Bool) (h : ℝ) :=
    radialChartPoint true (if b then -radialSlopeDirection (-h) else radialSlopeDirection (-h))
  let axes : Set PlanePoint := {radialSlopeDirection 0, -radialSlopeDirection 0}
  have hg (b : Bool) : LipschitzWith 2 (g b) := by
    apply LipschitzWith.of_dist_le_mul
    intro h k
    simpa only [dist_neg_neg] using (radialChartDirection_lipschitz true b).dist_le_mul (-h) (-k)
  have hsub : {e : PlanePoint | e ∈ Metric.sphere 0 1 ∧
      dimH ((fun z => inner ℝ e z) '' Y) < u} ⊆ axes ∪ ⋃ b : Bool, g b '' F := by
    rintro e ⟨he, heY⟩
    have hnorm : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
    by_cases hz : e 1 = 0
    · left
      have he0 : e 0 ≠ 0 := by
        intro he0
        have h : e = 0 := by ext j; fin_cases j <;> assumption
        simp [h] at hnorm
      rcases lt_or_gt_of_ne he0 with hn | hp
      · right
        simpa [hnorm, hz] using radialSlopeDirection_normalize_neg e hn
      · left
        simpa [hnorm, hz] using radialSlopeDirection_normalize_pos e hp
    · right
      let v := radialChartPoint true e
      have hv0 : v 0 = e 1 := by simp [v, radialChartPoint]
      have hv1 : v 1 = e 0 := by simp [v, radialChartPoint]
      have hvnorm : ‖v‖ = 1 := (radialChartPoint_norm true e).trans hnorm
      have hF : -(e 0 / e 1) ∈ F := (dimH_intercept_le_scalar e hz Y).trans_lt heY
      rcases lt_or_gt_of_ne hz with hn | hp
      · refine mem_iUnion.mpr ⟨true, _, hF, ?_⟩
        have hv : v = -radialSlopeDirection (e 0 / e 1) := by
          simpa only [hvnorm, inv_one, one_smul, hv0, hv1] using
            radialSlopeDirection_normalize_neg v (hv0.trans_lt hn)
        simpa [g, ← hv, v] using (radialChartPoint_involutive true e)
      · refine mem_iUnion.mpr ⟨false, _, hF, ?_⟩
        have hv : v = radialSlopeDirection (e 0 / e 1) := by
          simpa only [hvnorm, inv_one, one_smul, hv0, hv1] using
            radialSlopeDirection_normalize_pos v (hp.trans_eq hv0.symm)
        simpa [g, ← hv, v] using (radialChartPoint_involutive true e)
  have hfin : axes.Finite := (Set.finite_singleton _).insert _
  calc
    _ ≤ dimH (axes ∪ ⋃ b : Bool, g b '' F) := dimH_mono hsub
    _ ≤ dimH F := by
      rw [dimH_union, hfin.dimH_zero, dimH_iUnion]
      exact max_le bot_le (iSup_le fun b => (hg b).dimH_image_le F)

end

end Kolmogorov.PointToSet
