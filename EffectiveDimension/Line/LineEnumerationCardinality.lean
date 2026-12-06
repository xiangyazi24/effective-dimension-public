/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationShortHits

/-!
# Complexity savings and the cardinality of an incidence query

For Lutz–Stull, arXiv:1612.00143v3, Lemma 6, compare the representative
of a frequent query with the lower bound for every compatible description.
The logarithm of the query's cardinality is then bounded without dividing
the coding cost by the separation parameter.
-/

namespace Kolmogorov.PointToSet

/-- Compare the description of one selected hit to the lower bound on
incident competitors. The conclusion bounds the entire compatible pool. -/
theorem lineEnumeration_cardinality_of_short_hit (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀) (lineParameters a b) < 1/8) (hM : 0 ≤ M)
    (pool : ℕ → BitString → Finset BitString)
    (hpass : ∀ k q w, w ∈ pool k q → lineEnumerationTest p₀ M q w = true)
    (c : ℕ) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ r ≥ R, ∀ (ε η δ : ℝ), 0 ≤ ε → 0 ≤ δ →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) : ℝ) ≤
        (η + ε) * r →
      (∀ u v : ℝ, u*x+v=a*x+b →
        dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) < 1 →
        (η - ε) * r + δ * ((r : ℝ) + Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ)) →
      let k := precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) + c
      let query := linePointPrecisionWord a b x r
      let P := pool k query
      (∃ w ∈ P, (oraclePrefixComplexityNat ∅ w [] : ℝ) + Real.logb 2 (P.card : ℝ) ≤
        (k : ℝ) + S * (Real.logb 2 ((r : ℝ) + 2) + 1)) →
      Real.logb 2 (P.card : ℝ) ≤ 2 * ε * r + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨G, R, hG⟩ := lineEnumeration_passing_description_lower a b x p₀ M hp₀ hM
  refine ⟨|G| + |S| + c, by positivity, R, fun r hr ε η δ hε hδ hcost hsep => ?_⟩
  dsimp only
  rintro ⟨w, hw, hrep⟩
  have hbound := hG r hr ε η δ hε hδ hcost hsep w (hpass _ _ _ hw)
  let L := Real.logb 2 ((r : ℝ) + 2) + 1
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hlog]
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self G) (zero_le_one.trans hL)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self S) (zero_le_one.trans hL)
  have h₃ := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast at hrep
  dsimp only [L] at h₁ h₂ h₃
  linarith only [hbound, hrep, h₁, h₂, h₃]

/-- The logarithm of the number of hits is bounded by the program budget
plus one. This uses the number of words of bounded length. -/
theorem lineEnumeration_log_card_le {N k : ℕ} (hN : 0 < N) (hb : N < 2 ^ (k+1)) :
    Real.logb 2 (N : ℝ) ≤ k + 1 := by
  have hh : (N : ℝ) ≤ (2 : ℝ) ^ (k+1) := by exact_mod_cast hb.le
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hN) hh
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

end Kolmogorov.PointToSet
