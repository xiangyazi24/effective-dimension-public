/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DaviesSlopeImage
import EffectiveDimension.Projections.OptimalOracleProjectionAngle

/-!
# A set of dimension one whose central projections are null

Under the continuum hypothesis there is a planar set of Hausdorff dimension
one such that the orthogonal projection onto every direction with angle in
`(π/4, 3π/4)` has Hausdorff dimension zero.

Reference: R. O. Davies, "Two counterexamples concerning Hausdorff dimensions
of projections", Colloq. Math. (1979); D. M. Stull, *Optimal Oracles for
Point-to-Set Principles*, Theorem 29.
-/

namespace Kolmogorov.PointToSet

/-- In the central angle range the slope `cot θ` has absolute value below one
and the sine is positive. -/
theorem davies_cot_bound {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    0 < Real.sin θ ∧ |Real.cos θ / Real.sin θ| ≤ 1 := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hc2 : Real.cos (2 * θ) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [Real.cos_two_mul] at hc2
  have hsq : Real.cos θ ^ 2 < Real.sin θ ^ 2 := by
    nlinarith only [hc2, Real.sin_sq_add_cos_sq θ]
  refine ⟨hs, ?_⟩
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact (abs_lt_of_sq_lt_sq hsq hs.le).le

/-- The projection of the stage set onto an angle in the central range is a
contraction of the slope combination range. -/
theorem davies_projectionImage_eq (O : CountablePredecessorOrder DaviesIndex) {θ : ℝ}
    (hs : 0 < Real.sin θ) :
    projectionImage (stullProjectionAngle θ) (daviesSet O) =
      (fun w : ℝ => Real.sin θ * w) ''
        Set.range (daviesSlopeValue O (Real.cos θ / Real.sin θ)) := by
  rw [projectionImage, daviesSet, ← Set.range_comp, ← Set.range_comp]
  congr 1
  funext α
  simp only [Function.comp, projectionScalar, daviesPoint, inner_kakeyaPlanePoint,
    daviesSlopeValue]
  simp only [stullProjectionAngle]
  simp
  field_simp

/-- The central projections of the stage set are Hausdorff-null. -/
theorem daviesSet_projection_dimH_eq_zero (O : CountablePredecessorOrder DaviesIndex)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    dimH (projectionImage (stullProjectionAngle θ) (daviesSet O)) = 0 := by
  obtain ⟨hs, hb⟩ := davies_cot_bound hθ
  let β : DaviesIndex := (∅, ⟨Real.cos θ / Real.sin θ, (abs_le.1 hb).1, (abs_le.1 hb).2⟩)
  have hβ : daviesSlope β = Real.cos θ / Real.sin θ := rfl
  have hlip : LipschitzWith 1 (fun w : ℝ => Real.sin θ * w) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
    simp only [NNReal.coe_one, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sin_le_one θ)
  refine le_antisymm ?_ zero_le
  rw [davies_projectionImage_eq O hs]
  refine (hlip.dimH_image_le _).trans ?_
  rw [← hβ]
  exact (daviesSlope_range_dimH_eq_zero O β).le

/-- Under the continuum hypothesis there is a planar set of Hausdorff
dimension one all of whose central projections are Hausdorff-null.
D. M. Stull, Theorem 29, after R. O. Davies. -/
theorem exists_euclideanPlaneSet_centralProjections_null_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), dimH E = 1 ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
        dimH (projectionImage (stullProjectionAngle θ) E) = 0 := by
  let O := countablePredecessorOrderOfCardinalLE (daviesIndex_card_le CH)
  exact ⟨daviesSet O, daviesSet_dimH_eq_one O, fun θ hθ => daviesSet_projection_dimH_eq_zero O hθ⟩

end Kolmogorov.PointToSet
