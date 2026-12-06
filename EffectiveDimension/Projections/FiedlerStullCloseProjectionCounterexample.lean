/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.NormalRecovery

/-!
# Close projection-fibre competitors

Fiedler–Stull (arXiv:2309.11701v1), Lemma 13, p. 7.
The annular-domain restriction is essential: retaining the separation
precision while clamping a negative direction precision to zero cannot
extend the bound to arbitrarily close distinct competitors.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace Computability

noncomputable section

/-- Moving along the perpendicular unit direction leaves the projection
unchanged and realizes exactly the prescribed positive separation. -/
private theorem perpendicular_displacement (x e : PlanePoint)
    (he : ‖e‖ = 1) {a : ℝ} (ha : 0 < a) :
    dist x (x + a • planarRotation e) = a ∧
      projectionScalar e x = projectionScalar e (x + a • planarRotation e) := by
  constructor
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha, planarRotation_norm, he, mul_one]
  · change inner ℝ e x = inner ℝ e (x + a • planarRotation e)
    rw [inner_add_right, real_inner_smul_right, planarRotation_inner_self,
      mul_zero, add_zero]

/-- All points within dyadic radius two of a fixed point share a
single admissible rational center at precision one. -/
private theorem nearby_coarse_complexity (x : PlanePoint) :
    ∃ B : ℕ, ∀ w : PlanePoint, dist x w ≤ dyadicRadius 2 →
      precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ) w
        (dyadicRadius 1) ≤ B := by
  let q : Fin 2 → ℚ := realDyadicGrid x (2 + dyadicGridShift 2)
  have hq : dist (rationalEuclideanPoint q) x < dyadicRadius 2 :=
    Metric.mem_ball.mp (realDyadicGrid_mem_ball x 2)
  refine ⟨oracleComplexity (∅ : Set ℕ) (rationalEuclideanVectorCode 2 q),
    fun w hw => ?_⟩
  apply euclideanPrecisionComplexity_le_rationalVectorCode ∅ 2 w 1 q
  calc
    dist (rationalEuclideanPoint q) w ≤
        dist (rationalEuclideanPoint q) x + dist x w := dist_triangle _ _ _
    _ < dyadicRadius 2 + dyadicRadius 2 := add_lt_add_of_lt_of_le hq hw
    _ = dyadicRadius 1 := by norm_num [dyadicRadius]

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemma 13, p. 7:
clamping only the negative direction precision does not remove the
need for the separation-scale restriction. There are one fixed point
and one fixed unit projection direction such that every proposed
logarithmic-error constant fails at observation precision one, for
a distinct competitor on the exact projection fibre at separation
strictly smaller than the observation radius.

The omitted conditional direction complexity is nonnegative, so the
strict inequality also contradicts the proposed clamped bound including
that term. This does not contradict the annular-domain theorem. -/
theorem fs2309_lemma13_clamped_counterexample :
    ∃ x e : PlanePoint, ‖e‖ = 1 ∧
      ∀ C : ℝ, ∃ (k : ℕ) (w : PlanePoint), 1 < k ∧
        dist x w = dyadicRadius k ∧ projectionScalar e x = projectionScalar e w ∧
        (precisionComplexityNat (euclideanPresentation 2) ∅ w (dyadicRadius 1) : ℝ) +
          C * Real.logb 2 3 + C <
        (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius k) : ℝ) := by
  obtain ⟨x, hx⟩ := (euclidean_ae_full_relative_dimensions 2 (∅ : Set ℕ)).exists
  have hxlow : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 = 2 := by
    simpa using congrArg Prod.fst hx
  have hdim : ENNReal.ofReal (1 : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 := by
    rw [hxlow]
    norm_num
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) (∅ : Set ℕ) x hdim
  obtain ⟨B, hB⟩ := nearby_coarse_complexity x
  let e : PlanePoint := !₂[1, 0]
  have he : ‖e‖ = 1 := by
    have hs : ‖e‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [e, Fin.sum_univ_two]
    calc
      ‖e‖ = Real.sqrt (‖e‖ ^ 2) := (Real.sqrt_sq (norm_nonneg e)).symm
      _ = 1 := by rw [hs, Real.sqrt_one]
  refine ⟨x, e, he, fun C => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((B : ℝ) + C * Real.logb 2 3 + C)
  let k : ℕ := max N (max 2 m)
  have hkN : N ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := (le_max_left 2 m).trans (le_max_right N (max 2 m))
  have hmk : m ≤ k := (le_max_right 2 m).trans (le_max_right N (max 2 m))
  let w : PlanePoint := x + dyadicRadius k • planarRotation e
  have hgeom := perpendicular_displacement x e he (dyadicRadius_pos k)
  change dist x w = dyadicRadius k ∧
    projectionScalar e x = projectionScalar e w at hgeom
  have hnear : dist x w ≤ dyadicRadius 2 := by
    rw [hgeom.1]
    exact dyadicRadius_antitone hk2
  have hcoarse : (precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ) w
      (dyadicRadius 1) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hB w hnear
  have hfine : (k : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ) x
        (dyadicRadius k) : ℝ) := by
    simpa only [one_mul] using hN k hkN
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  refine ⟨k, w, by omega, hgeom.1, hgeom.2, ?_⟩
  linarith only [hcoarse, hm, hmkR, hfine]

end

end Kolmogorov.PointToSet
