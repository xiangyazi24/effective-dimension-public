/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ScalarProjection

/-! # Geometry of the finite-precision fibre search -/

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Correct a candidate to the exact fibre of scalar projection.
Lutz–Stull, Lemma 3.1, geometric adjustment. -/
noncomputable def lutzStullFibreCorrection (e : H) (a : ℝ) (p : H) : H :=
  p + (a - lutzStullProjection e p) • e

/-- Correcting a candidate in a unit direction sets its projection to
the prescribed scalar. Lutz–Stull, Lemma 3.1. -/
theorem lutzStullFibreCorrection_projection (e p : H) (he : ‖e‖ = 1) (a : ℝ) :
    lutzStullProjection e (lutzStullFibreCorrection e a p) = a := by
  have hs : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [lutzStullFibreCorrection, lutzStullProjection, inner_add_right,
    real_inner_smul_right, hs, mul_one]
  ring

/-- The cost of exact correction is precisely the scalar projection error.
Lutz–Stull, Lemma 3.1, geometric adjustment. -/
theorem lutzStullFibreCorrection_dist (e p : H) (he : ‖e‖ = 1) (a : ℝ) :
    dist (lutzStullFibreCorrection e a p) p = |a - lutzStullProjection e p| := by
  rw [dist_eq_norm, lutzStullFibreCorrection, add_sub_cancel_left, norm_smul, he,
    mul_one, Real.norm_eq_abs]

/-- A genuine fine candidate passes the enlarged scalar test, even if
the supplied scalar itself has a fine approximation error.
Lutz–Stull, Lemma 3.1, with explicit strict slack. -/
theorem lutzStullFibre_candidate_scalar (e z p : H) (he : ‖e‖ = 1) (q δ : ℝ)
    (hp : dist p z < δ) (hq : |lutzStullProjection e z - q| < δ) :
    |lutzStullProjection e p - q| < 3 * δ := by
  have hδ : 0 < δ := dist_nonneg.trans_lt hp
  have h := (lutzStullProjection_lipschitz e he).dist_le_mul p z
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  have ht := abs_sub_le (lutzStullProjection e p) (lutzStullProjection e z) q
  linarith

omit [InnerProductSpace ℝ H] in
/-- The intended fine candidate belongs to the search ball around the
coarse centre. Lutz–Stull, Lemma 3.1, repaired strict radii. -/
theorem lutzStullFibre_candidate_ball (z p c : H) (δ : ℝ)
    (hδ : δ ≤ 1/8) (hp : dist p z < δ) (hc : dist c z < 1/8) :
    dist p c < 1/4 := by
  have h := dist_triangle p z c
  rw [dist_comm z c] at h
  linarith

/-- A candidate passing both strict tests corrects into the exact fibre,
staying within four fine radii of the candidate and in the open unit ball
about the true source. Lutz–Stull, Lemma 3.1, repaired strict radii. -/
theorem lutzStullFibre_correct_candidate (e z p c : H) (he : ‖e‖ = 1) (q δ : ℝ)
    (hδ : δ ≤ 1/8) (hc : dist c z < 1/8) (hp : dist p c < 1/4)
    (hq : |lutzStullProjection e z - q| < δ)
    (ht : |lutzStullProjection e p - q| < 3 * δ) :
    ∃ w, lutzStullProjection e w = lutzStullProjection e z ∧
      dist w p < 4 * δ ∧ dist w z < 1 := by
  let w := lutzStullFibreCorrection e (lutzStullProjection e z) p
  have hwp : dist w p < 4 * δ := by
    rw [show w = lutzStullFibreCorrection e (lutzStullProjection e z) p from rfl,
      lutzStullFibreCorrection_dist e p he]
    have h := abs_sub_le (lutzStullProjection e z) q (lutzStullProjection e p)
    rw [abs_sub_comm q] at h
    linarith
  refine ⟨w, lutzStullFibreCorrection_projection e p he _, hwp, ?_⟩
  linarith [dist_triangle w p z, dist_triangle p c z]

end Kolmogorov.PointToSet
