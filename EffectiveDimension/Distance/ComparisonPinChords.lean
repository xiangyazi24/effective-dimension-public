/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Line.LineEnumerationBound

/-!
# Changing the comparison pin in Fiedler–Stull (2309.11701), Lemma 42

A rational competitor can be constructed on a circle about a truncated pin.
The error in its squared radius about the true pin is bounded by the pin
error *times the chord length*. Correcting the radius gives an exact competitor
while preserving its finite-advice description up to logarithmic overhead.
This is an upper bound for a competitor, not a lower bound for the distance.
-/

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace

/-- Lemma 42 comparison geometry: the change in squared radii of two
points equidistant from `u` is bilinear in the pin error and the chord. -/
theorem comparisonPin_squaredRadius (x u Y p : PlanePoint) (hc : dist u p = dist u Y) :
    dist x p ^ 2 - dist x Y ^ 2 = 2 * inner ℝ (u - x) (p - Y) := by
  have h := congrArg (fun d : ℝ => d ^ 2) hc
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right] at h ⊢
  linarith only [h]

/-- The radial discrepancy at the true pin is small at *product* scale,
not just at the coarser of the pin and chord scales. -/
theorem comparisonPin_radiusError (x u Y p : PlanePoint) (hc : dist u p = dist u Y) :
    |dist x p - dist x Y| * dist x Y ≤ 2 * dist x u * dist Y p := by
  have hid : |dist x p ^ 2 - dist x Y ^ 2| =
      |dist x p - dist x Y| * (dist x p + dist x Y) := by
    rw [show dist x p ^ 2 - dist x Y ^ 2 =
      (dist x p - dist x Y) * (dist x p + dist x Y) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  have hcs := abs_real_inner_le_norm (u-x) (p-Y)
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm u x, dist_comm p Y] at hcs
  have heq := congrArg abs (comparisonPin_squaredRadius x u Y p hc)
  change |dist x p ^ 2 - dist x Y ^ 2| = |2 * inner ℝ (u - x) (p - Y)| at heq
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at heq
  nlinarith only [heq, hcs, mul_nonneg (abs_nonneg (dist x p - dist x Y))
    (dist_nonneg : 0 ≤ dist x p)]

/-- Finite-advice upper bound for a true long-chord competitor from a
rational point on a comparison circle. The bound on the chord length
change keeps track of the depth as well as exact equality of radii. -/
theorem comparisonPin_circleCode (A : Set ℕ) (M : ℝ) :
    ∃ C : ℝ, ∀ (x u y Y : PlanePoint) (q : Fin 2 → ℚ) (r : ℕ),
      0 < dist x Y → dist Y y < dyadicRadius r →
      dist u (rationalEuclideanPoint q) = dist u Y →
      2 * dist x u * dist Y (rationalEuclideanPoint q) ≤
        (M * dyadicRadius r) * dist x Y →
      ∃ w : PlanePoint, dist x w = dist x y ∧
        dist (rationalEuclideanPoint q) w < (M+1)*dyadicRadius r ∧
        |dist y w - dist Y (rationalEuclideanPoint q)| < (M+2)*dyadicRadius r ∧
        ∀ σ : BitString, (advisedPrecisionComplexityNat 2 A w r σ : ℝ) ≤
          (oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 q) σ : ℝ) +
            C*Real.logb 2 ((r:ℝ)+2)+C := by
  obtain ⟨C,hC⟩ := advisedPrecisionComplexityNat_le_nearby_rationalCode 2 (by decide) A (M+1)
  refine ⟨C, ?_⟩
  intro x u y Y q r hpos hY hc hprod
  let p := rationalEuclideanPoint q
  have herr := le_of_mul_le_mul_right ((comparisonPin_radiusError x u Y p hc).trans hprod) hpos
  have htri := pinnedDistance_reverse_triangle x Y y
  have hrad : |dist x y - dist x p| < (M+1)*dyadicRadius r := by
    rw [abs_sub_comm]
    linarith only [herr, abs_sub_le (dist x p) (dist x Y) (dist x y), htri, hY]
  obtain ⟨w,hw,hwnear⟩ := pinned_exact_radius_nearby x p (dist x y) _ dist_nonneg hrad
  refine ⟨w,hw,hwnear,?_,fun σ => hC σ w q r hwnear.le⟩
  have hst := pinnedDistance_stability Y y p w
  rw [abs_sub_comm] at hst
  linarith only [hst,hY,hwnear]

end Kolmogorov.PointToSet
