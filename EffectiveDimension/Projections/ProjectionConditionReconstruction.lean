/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Projections.LineSupported
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional reconstruction of a scalar projection

Given rational approximations of a planar point x and a direction e,
the rational dot product approximates the scalar projection e · x.
Thus the scalar projection has bounded conditional precision
information given the joint point (x, e), with three extra bits of
condition precision.

References: Lutz–Lutz (2018), Section 4 and Appendix A;
Lutz–Stull (2018), Section 1, scalar orthogonal projection.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped RealInnerProductSpace

/-- The rational dot product of the two planar blocks of a decoded
four-coordinate rational condition, encoded as a one-coordinate
rational vector. Lutz–Stull (2018), Section 1. -/
def projectionConditionInnerCode
    (p : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode 1
    (fun _ =>
      rationalEuclideanVectorDecode 4 p.1.1.1 0 *
          rationalEuclideanVectorDecode 4 p.1.1.1 2 +
        rationalEuclideanVectorDecode 4 p.1.1.1 1 *
          rationalEuclideanVectorDecode 4 p.1.1.1 3)

private theorem projectionConditionVector_app_computable (i : Fin 4) :
    Computable (fun v : Fin 4 → ℚ => v i) :=
  (Computable.fin_app.comp
    (Computable.id : Computable (fun v : Fin 4 → ℚ => v))
    (Computable.const i)).of_eq (fun _ => rfl)

private theorem projectionConditionConstVector_computable :
    Computable (fun r : ℚ => (fun _ : Fin 1 => r)) := by
  have hv : Computable (fun r : ℚ =>
      List.Vector.ofFn (fun _ : Fin 1 => r)) :=
    Computable.vector_ofFn (fun _ => Computable.id)
  exact (Primrec.vector_get'.to_comp.comp hv).of_eq
    (fun r => by funext j; simp only [List.Vector.get_ofFn])

/-- The rational dot-product reconstruction is computable.
Lutz–Lutz (2018), Appendix A. -/
theorem projectionConditionInnerCode_computable :
    Computable projectionConditionInnerCode := by
  have hdec : Computable
      (fun p : ((BitString × BitString) × ℕ) × ℕ =>
        rationalEuclideanVectorDecode 4 p.1.1.1) :=
    (rationalEuclideanVectorDecode_computable 4).comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have happ (i : Fin 4) : Computable
      (fun p : ((BitString × BitString) × ℕ) × ℕ =>
        rationalEuclideanVectorDecode 4 p.1.1.1 i) :=
    (projectionConditionVector_app_computable i).comp hdec
  have hprod02 := computable₂_ratMul.comp (happ 0) (happ 2)
  have hprod13 := computable₂_ratMul.comp (happ 1) (happ 3)
  have hsum := computable₂_ratAdd.comp hprod02 hprod13
  have hvec := projectionConditionConstVector_computable.comp hsum
  exact ((rationalEuclideanVectorCode_computable 1).comp hvec).of_eq
    (fun _ => rfl)

private theorem projectionCondition_coord_abs_le
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have h := euclidean_coordinate_dist_le x 0 i
  simpa only [Real.dist_eq, dist_zero_right, PiLp.zero_apply,
    sub_zero, Real.norm_eq_abs] using h

/-- The rational dot product of a condition approximant at precision
t + 3 approximates the scalar projection at precision t.
Lutz–Stull (2018), Section 1. -/
private theorem projectionCondition_dot_near
    (x e : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (hx : ‖x‖ ≤ 2) (he : ‖e‖ ≤ 1) (p : Fin 4 → ℚ)
    (hp : dist (rationalEuclideanPoint p) (euclideanAppend x e) <
      dyadicRadius (t + 3)) :
    |((p 0 * p 2 + p 1 * p 3 : ℚ) : ℝ) - projectionScalar e x| <
      dyadicRadius t := by
  set δ : ℝ := dyadicRadius (t + 3) with hδdef
  have hδpos : 0 < δ := dyadicRadius_pos _
  have hδ : δ * 8 = dyadicRadius t := by
    simp only [hδdef, dyadicRadius, pow_add]
    ring
  have hδle : δ ≤ 1 / 8 := by
    have h1 : dyadicRadius t ≤ 1 := by
      unfold dyadicRadius
      exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hcoord (i : Fin 4) :
      |(p i : ℝ) - euclideanAppend x e i| < δ := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint p) (euclideanAppend x e) i
    simpa only [rationalEuclideanPoint_apply, Real.dist_eq] using
      h.trans_lt hp
  have hx0 := (projectionCondition_coord_abs_le x 0).trans hx
  have hx1 := (projectionCondition_coord_abs_le x 1).trans hx
  have he0 := (projectionCondition_coord_abs_le e 0).trans he
  have he1 := (projectionCondition_coord_abs_le e 1).trans he
  have hA0 : euclideanAppend x e 0 = x 0 := rfl
  have hA1 : euclideanAppend x e 1 = x 1 := rfl
  have hA2 : euclideanAppend x e 2 = e 0 := rfl
  have hA3 : euclideanAppend x e 3 = e 1 := rfl
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have h3 := hcoord 3
  rw [hA0] at h0
  rw [hA1] at h1
  rw [hA2] at h2
  rw [hA3] at h3
  set a0 : ℝ := (p 0 : ℝ) - x 0 with ha0
  set a1 : ℝ := (p 1 : ℝ) - x 1 with ha1
  set a2 : ℝ := (p 2 : ℝ) - e 0 with ha2
  set a3 : ℝ := (p 3 : ℝ) - e 1 with ha3
  have hproj : projectionScalar e x = x 0 * e 0 + x 1 * e 1 := by
    simp only [projectionScalar, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
  have hexpand :
      ((p 0 * p 2 + p 1 * p 3 : ℚ) : ℝ) - projectionScalar e x =
        x 0 * a2 + a0 * e 0 + a0 * a2 +
          (x 1 * a3 + a1 * e 1 + a1 * a3) := by
    rw [hproj]
    push_cast
    simp only [ha0, ha1, ha2, ha3]
    ring
  have hprodLe (u v : ℝ) (c : ℝ) (hu : |u| ≤ c) (hv : |v| < δ)
      (hc : 0 ≤ c) : |u * v| ≤ c * δ := by
    rw [abs_mul]
    exact mul_le_mul hu hv.le (abs_nonneg _) hc
  have b1 := hprodLe (x 0) a2 2 hx0 h2 (by norm_num)
  have b2 : |a0 * e 0| ≤ 1 * δ := by
    rw [mul_comm]; exact hprodLe (e 0) a0 1 he0 h0 (by norm_num)
  have b3 := hprodLe a0 a2 δ h0.le h2 hδpos.le
  have b4 := hprodLe (x 1) a3 2 hx1 h3 (by norm_num)
  have b5 : |a1 * e 1| ≤ 1 * δ := by
    rw [mul_comm]; exact hprodLe (e 1) a1 1 he1 h1 (by norm_num)
  have b6 := hprodLe a1 a3 δ h1.le h3 hδpos.le
  rw [hexpand]
  calc
    |x 0 * a2 + a0 * e 0 + a0 * a2 +
        (x 1 * a3 + a1 * e 1 + a1 * a3)| ≤
        |x 0 * a2| + |a0 * e 0| + |a0 * a2| +
          (|x 1 * a3| + |a1 * e 1| + |a1 * a3|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      · exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
    _ < dyadicRadius t := by
      nlinarith

/-- The scalar projection e · x has logarithmic conditional precision
information given (x, e) at three extra bits of condition precision,
uniformly over bounded points and directions.
Lutz–Lutz (2018), Appendix A; Lutz–Stull (2018), Section 1. -/
theorem projectionScalar_conditional_reconstruction (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x e : EuclideanSpace ℝ (Fin 2)) (t : ℕ),
      ‖x‖ ≤ 2 → ‖e‖ ≤ 1 →
      (conditionalPrecisionComplexityNat 1 4 (by decide) (by decide) A
        (euclideanOne (projectionScalar e x)) (euclideanAppend x e) t (t + 3) : ℝ) ≤
        C * Real.logb 2 ((t : ℝ) + 2) + C := by
  obtain ⟨C, hC, hRec⟩ :=
    conditionalPrecisionComplexityNat_le_of_reconstruction
      A 4 1 (by decide) (by decide)
      projectionConditionInnerCode projectionConditionInnerCode_computable 1
  refine ⟨3 * C, by positivity, ?_⟩
  intro x e t hx he
  have hReconstruct :
      ∀ j : ℕ,
        dist ((euclideanPresentation 4).ι j) (euclideanAppend x e) <
          dyadicRadius (t + 3) →
        ∃ a < 1, ∃ q : Fin 1 → ℚ,
          projectionConditionInnerCode
            (((natBits (euclideanCanonicalIndex 4 j), []), 0), a) =
            rationalEuclideanVectorCode 1 q ∧
          dist (rationalEuclideanPoint q)
            (euclideanOne (projectionScalar e x)) < dyadicRadius t := by
    intro j hj
    let p : Fin 4 → ℚ :=
      rationalEuclideanVectorDecode 4
        (natBits (euclideanCanonicalIndex 4 j))
    have hcenter :
        rationalEuclideanPoint p = (euclideanPresentation 4).ι j := by
      calc
        rationalEuclideanPoint p =
            (euclideanPresentation 4).ι
              (euclideanCanonicalIndex 4 j) := by
              rw [euclideanPresentation_center_rationalVector]
              have hm :
                  decodeBits (natBits (euclideanCanonicalIndex 4 j)) =
                    euclideanCanonicalIndex 4 j :=
                decodeBits_natBits _
              simp only [p, rationalEuclideanVectorDecode, hm]
              rfl
        _ = (euclideanPresentation 4).ι j :=
          euclideanCanonicalIndex_center 4 j
    have hp : dist (rationalEuclideanPoint p) (euclideanAppend x e) <
        dyadicRadius (t + 3) := by
      rw [hcenter]; exact hj
    refine ⟨0, Nat.one_pos, fun _ => p 0 * p 2 + p 1 * p 3, rfl, ?_⟩
    have hnear := projectionCondition_dot_near x e t hx he p hp
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp only [rationalEuclideanPoint_apply, euclideanOne,
      PiLp.toLp_apply, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
    exact hnear
  have hCost := hRec (euclideanOne (projectionScalar e x))
    (euclideanAppend x e) [] 0 t (t + 3) hReconstruct
  have hlog2 : Real.logb 2 ((0 : ℝ) + 2) = 1 := by
    norm_num
  simp only [List.length_nil, Nat.cast_zero] at hCost
  rw [hlog2] at hCost
  have hLogT : 0 ≤ Real.logb 2 ((t : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    linarith only [ht]
  have hCLog : 0 ≤ 3 * C * Real.logb 2 ((t : ℝ) + 2) := by positivity
  linarith only [hCost, hCLog]

end Kolmogorov.PointToSet
