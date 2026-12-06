/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ScalarProjection
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple

/-! # Scalar projection in ambient dimension one -/

namespace Kolmogorov.PointToSet

open scoped ENNReal RealInnerProductSpace

/-- A unit scalar projection in ambient dimension one is an isometry. -/
theorem lutzStull_line_scalar_isometry (e : EuclideanSpace ℝ (Fin 1)) (he : ‖e‖ = 1) :
    Isometry (lutzStullProjection e) := by
  have hs : (e 0)^2 = 1 := by
    simpa only [Fin.sum_univ_one, he, one_pow, Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 => ℝ) e).symm
  have hinv (x : EuclideanSpace ℝ (Fin 1)) : lutzStullProjection e x • e = x := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (lutzStullProjection e x • e) 0 = x 0
    simp only [PiLp.smul_apply, smul_eq_mul, lutzStullProjection, PiLp.inner_apply,
      Fin.sum_univ_one, Real.inner_apply]
    linear_combination x 0 * hs
  refine Isometry.of_dist_eq fun x y => ?_
  have hd := (lutzStullDirection_isometry e he).dist_eq
    (lutzStullProjection e x) (lutzStullProjection e y)
  simpa only [hinv] using hd.symm

private theorem projectionLine_dimH_le_packing (E : Set ℝ) :
    dimH E ≤ metricPackingDimension E := by
  rw [classicalPointToSet realPresentation E, classicalPointToSet_upper realPresentation E]
  apply iInf_mono
  intro A
  apply iSup_mono
  intro x
  apply iSup_mono
  intro _
  change Filter.liminf _ _ ≤ Filter.limsup _ _
  exact Filter.liminf_le_limsup
    (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (Filter.isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)

/-- Both projection assertions in ambient dimension one hold at every
unit direction, with no assumption on the source set. -/
theorem lutzStull_line_scalar_dimensions (e : EuclideanSpace ℝ (Fin 1)) (he : ‖e‖ = 1)
    (E : Set (EuclideanSpace ℝ (Fin 1))) :
    dimH (lutzStullProjection e '' E) = min (dimH E) 1 ∧
      min (dimH E) 1 ≤ metricPackingDimension (lutzStullProjection e '' E) := by
  have hE := (lutzStull_line_scalar_isometry e he).dimH_image E
  have hle := lutzStullProjection_dimH_le e he E
  have hge : min (dimH E) 1 ≤ dimH (lutzStullProjection e '' E) :=
    (min_le_left _ _).trans hE.ge
  exact ⟨hle.antisymm hge, hge.trans (projectionLine_dimH_le_packing _)⟩

end Kolmogorov.PointToSet
