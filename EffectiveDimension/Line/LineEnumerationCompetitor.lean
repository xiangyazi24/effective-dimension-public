/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.CoarseRefinement
import EffectiveDimension.Line.LineEnumeration
import EffectiveDimension.Euclidean.BiLipschitzInvariance
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# A fixed rational-slope competitor for a point on a line

Lutz–Stull, arXiv:1612.00143v3, Lemma 6. At parameter distance between
one quarter and one half, a competing line with rational slope costs at
most one bit per unit of precision up to logarithmic coding costs.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- An arbitrary fixed Euclidean point has a precision description with
one bit per coordinate per unit of precision and logarithmic overhead. -/
theorem lineEnumeration_ambient_budget {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r,
      (precisionComplexityNat (euclideanPresentation n) ∅ z (dyadicRadius r) : ℝ) ≤
        n * (r : ℝ) + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  let q : Fin n → ℚ := 0
  let M := dist (rationalEuclideanPoint q) z
  obtain ⟨c, hc⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode n hn ∅ M
  let k := oraclePrefixComplexityNat ∅ (rationalEuclideanVectorCode n q) []
  refine ⟨|c| + k, by positivity, fun r => ?_⟩
  have h := hc [] z q r 0 (Nat.zero_le _) (by simp [M, dyadicRadius])
  have ht : (precisionComplexityNat (euclideanPresentation n) ∅ z (dyadicRadius r) : ℝ) ≤
      (advisedPrecisionComplexityNat n ∅ z r [] : ℝ) := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n ∅ z r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hh := mul_le_mul_of_nonneg_right (le_abs_self c) hL
  change _ ≤ k + n * ((r : ℝ) - (0 : ℕ)) + c * L + c at h
  simp only [Nat.cast_zero, sub_zero] at h
  change _ ≤ (n : ℝ) * r + (|c| + k) * (L + 1)
  linarith only [h, ht, hh, le_abs_self c, mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hL]

private theorem fixedSlope_computable (u : ℚ) :
    RationallyComputableMap 1 2 (fun v => lineParameters u (v 0)) := by
  refine ⟨fun v => ![u, v.1 0], ?_, ?_⟩
  · apply computable_rational_coordinates
    intro j
    fin_cases j
    · exact Computable.const u
    · change Computable (fun v : (Fin 1 → ℚ) × ℕ => v.1 (0 : Fin 1))
      exact Computable.fin_app.comp Computable.fst (Computable.const (0 : Fin 1))
  · intro p r
    have heq : rationalEuclideanPoint ![u, p 0] = lineParameters u (rationalEuclideanPoint p 0) := by
      apply PiLp.ext
      intro j
      fin_cases j
      · change (u : ℝ) = lineParameters u _ 0
        exact (lineParameters_zero _ _).symm
      · change (p 0 : ℝ) = lineParameters u (p 0) 1
        exact (lineParameters_one _ _).symm
    rw [heq, dist_self]
    exact dyadicRadius_pos r

private theorem fixedSlope_lipschitz (u : ℚ) :
    LipschitzWith 1 (fun v : RealPoint => lineParameters u (v 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one, one_mul]
  have h := lineParameters_dist_sq (u : ℝ) (p 0) u (q 0)
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at h
  have hd : |p 0 - q 0| ≤ dist p q := by
    simpa only [Real.dist_eq] using euclidean_coordinate_dist_le p q (0 : Fin 1)
  exact (by
    apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rwa [sq_abs] : dist (lineParameters u (p 0)) (lineParameters u (q 0)) ≤ |p 0 - q 0|).trans hd

/-- A single incident line stays in the printed annulus at all sufficiently
fine scales and has precision complexity at most `r + O(log r)`. -/
theorem lineEnumeration_rational_slope_competitor (a b x : ℝ) :
    ∃ u : ℚ, ∃ C : ℝ, 0 ≤ C ∧
      (1 / 4 : ℝ) < dist (lineParameters u (a*x+b-u*x)) (lineParameters a b) ∧
      dist (lineParameters u (a*x+b-u*x)) (lineParameters a b) < 1 / 2 ∧
      ∀ r, (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters u (a*x+b-u*x)) (dyadicRadius r) : ℝ) ≤
          r + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  let K := Real.sqrt (1 + x ^ 2)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hKs : K ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hq : a + (1/4 : ℝ) / K < a + (1/2 : ℝ) / K := by
    gcongr
    norm_num
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hq
  let d := dist (lineParameters u (a*x+b-u*x)) (lineParameters a b)
  have hlow : 1/4 < ((u : ℝ) - a) * K := (div_lt_iff₀ hK).mp (by linarith only [hu])
  have hhi : ((u : ℝ) - a) * K < 1/2 := (lt_div_iff₀ hK).mp (by linarith only [hu'])
  have hd : d = ((u : ℝ) - a) * K := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith only [hlow])).mp
    rw [mul_pow, hKs]
    exact lineEnumeration_incidence_distance_sq a b x u
  let v := a*x+b-u*x
  obtain ⟨C, hC, hc⟩ := (fixedSlope_computable u).precision_le_of_lipschitz (fixedSlope_lipschitz u) ∅
  obtain ⟨D, hD, hb⟩ := lineEnumeration_ambient_budget (by decide : 0 < 1) (euclideanOne v)
  refine ⟨u, C+D, add_nonneg hC hD, (show 1/4 < d by rw [hd]; exact hlow), (show d < 1/2 by rw [hd]; exact hhi), fun r => ?_⟩
  have h := hc (euclideanOne v) r
  have hh := hb r
  change (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ) ≤ _
    at h ⊢
  push_cast at hh
  linarith only [h, hh]

end Kolmogorov.PointToSet
