/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationTheorem
import EffectiveDimension.Projections.FibrePrecision
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Lower bounds for compatible rational line descriptions

For Lutz–Stull, arXiv:1612.00143v3, Lemma 6, the short representative
selected for a frequent incidence query must describe either a separated
incident line or the original parameter pair at nearly the same scale.
This comparison uses the separation parameter only through its sign.
-/

namespace Kolmogorov.PointToSet

/-- A description passing the rational incidence test cannot save more
than the permitted rate gap and a logarithmic precision allowance, including
when the corrected incident line falls inside the excluded inner ball. -/
theorem lineEnumeration_passing_description_lower
    (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀) (lineParameters a b) < 1 / 8) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∃ R : ℕ, ∀ r ≥ R, ∀ (ε η δ : ℝ), 0 ≤ ε → 0 ≤ δ →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) : ℝ) ≤
        (η + ε) * r →
      (∀ u v : ℝ, u * x + v = a * x + b →
        dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) < 1 →
        (η - ε) * r + δ * ((r : ℝ) + Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ)) →
      ∀ y : BitString, lineEnumerationTest p₀ M (linePointPrecisionWord a b x r) y = true →
        (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) : ℝ) ≤
          oraclePrefixComplexityNat ∅ y [] + 2 * ε * r +
            C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨c, R, hc⟩ := lineEnumeration_incident_choice ∅ a b x p₀ M hp₀ hM
  obtain ⟨f, hf, href⟩ := precisionComplexityNat_refine_const ∅ 2 3
  refine ⟨|c| + f, max R 3, fun r hr ε η δ hε hδ hcost hsep y hy => ?_⟩
  obtain ⟨hi, hunit, hcode⟩ := hc [] r y ((le_max_left _ _).trans hr) hy
  let u : ℝ := rationalEuclideanVectorDecode 2 y 0
  let v := a * x + b - u * x
  let p := lineParameters a b
  let w := lineParameters u v
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  change (advisedPrecisionComplexityNat 2 ∅ w r [] : ℝ) ≤ (oraclePrefixComplexityNat ∅ y [] : ℝ) + c * L + c at hcode
  change dist w p < 1 at hunit
  change (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r) : ℝ) ≤
    (oraclePrefixComplexityNat ∅ y [] : ℝ) + 2 * ε * r + (|c| + f) * (L + 1)
  have habs := mul_le_mul_of_nonneg_right (le_abs_self c) hL
  by_cases hd : dyadicRadius r ≤ dist w p
  · have hlow := hsep u v hi hd hunit
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (dyadicRadius_pos r) hd
    have hrlog : Real.logb 2 (dyadicRadius r) = -(r : ℝ) := by
      change Real.logb 2 (((2 : ℝ)⁻¹) ^ r) = -(r : ℝ)
      rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    rw [hrlog] at hlog
    have hpen := mul_nonneg hδ (show 0 ≤ (r : ℝ) + Real.logb 2 (dist w p) by linarith only [hlog])
    have hw : (precisionComplexityNat (euclideanPresentation 2) ∅ w (dyadicRadius r) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 ∅ w r [] : ℝ) := by
      exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 ∅ w r
    change (η - ε) * r + δ * ((r : ℝ) + Real.logb 2 (dist w p)) ≤ _ at hlow
    change (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r) : ℝ) ≤ _ at hcost
    linarith only [hlow, hpen, hcost, hw, hcode, habs, le_abs_self c, hf, mul_nonneg hf hL]
  · let j := r - 3
    have hj : j + 3 = r := Nat.sub_add_cancel ((le_max_right _ _).trans hr)
    have hdist : dist p w < 4 * dyadicRadius (j + 3) := by
      rw [hj, dist_comm p w]
      linarith only [lt_of_not_ge hd, dyadicRadius_pos r]
    have hcoarse := advisedFibrePrecision_le_of_dist_lt 2 ∅ [] w p j hdist
    rw [hj] at hcoarse
    have hcoarse' : (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius j) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 ∅ w r [] : ℝ) := by
      exact_mod_cast (precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 ∅ p j).trans hcoarse
    have hfin := href p j
    rw [hj] at hfin
    have hjr : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 3
    have hlog : Real.logb 2 ((j : ℝ) + 2) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [hjr])
    linarith only [hfin, hcoarse', hcode, mul_le_mul_of_nonneg_left hlog hf, habs,
      le_abs_self c, mul_nonneg hε (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

end Kolmogorov.PointToSet
