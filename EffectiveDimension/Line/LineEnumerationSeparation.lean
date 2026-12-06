/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationCardinality
import EffectiveDimension.Line.LineEnumerationCompetitor
import EffectiveDimension.Line.LineEnumerationUniformRank
import EffectiveDimension.Line.LineEnumerationRates

/-!
# The finite-scale line bound from short hitting descriptions

Lutz–Stull, arXiv:1612.00143v3, Lemma 6. The logarithmic saving at a
frequent observation controls its index cost. A rational-slope competitor
controls the remaining dependence on separation. The observation and the
incidence triple use a single uniform oracle machine.
-/

namespace Kolmogorov.PointToSet

/-- The information hypotheses on the parameter pair at precision `r`
from Lutz–Stull, arXiv:1612.00143v3, Lemma 6. -/
def LineEnumerationHypotheses (a b x : ℝ) (r : ℕ) (ε η δ : ℝ) : Prop :=
  (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) : ℝ) ≤
    (η + ε) * r ∧
  ∀ u v : ℝ, u*x+v=a*x+b →
    dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
    dist (lineParameters u v) (lineParameters a b) < 1 →
    (η-ε)*r + δ*((r : ℝ) + Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ)

private theorem lineParameter_linear_budget (a b : ℝ) (padding : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r,
      ((precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) + padding : ℕ) : ℝ) ≤
        D * ((r : ℝ) + 2) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (|a|+|b|)
  obtain ⟨C, hC, hc⟩ := euclideanPrecisionComplexity_linear_shell ∅ 2 B
  have hbox : ∀ j : Fin 2, |lineParameters a b j| ≤ (B : ℝ) := by
    intro j
    fin_cases j
    · change |lineParameters a b 0| ≤ _
      rw [lineParameters_zero]
      linarith [abs_nonneg b]
    · change |lineParameters a b 1| ≤ _
      rw [lineParameters_one]
      linarith [abs_nonneg a]
  refine ⟨C+padding, by positivity, fun r => ?_⟩
  push_cast
  nlinarith only [hc _ hbox r, (Nat.cast_nonneg padding : (0 : ℝ) ≤ padding),
    mul_nonneg (Nat.cast_nonneg padding : (0 : ℝ) ≤ padding) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

/-- The incidence bound given a short representative for each nonempty
compatible pool. The actual representative is supplied by the finite
hitting construction. -/
theorem lineEnumeration_of_hit_complexity (a b x : ℝ)
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hcenter : dist (rationalEuclideanPoint p₀) (lineParameters a b) < 1/8) (hM : 0 ≤ M)
    (pool : ℕ → BitString → Finset BitString)
    (hpass : ∀ k q w, w ∈ pool k q → lineEnumerationTest p₀ M q w = true)
    (huniform : ∃ (padding : ℕ) (U : ℝ), 0 ≤ U ∧ ∀ (A : Set ℕ) (r : ℕ), 3 ≤ r →
      let k := precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) + padding
      let N := (pool k (linePointPrecisionWord a b x r)).card
      0 < N ∧ N < 2 ^ (k+1) ∧
        (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
          uPrecisionComplexityNat 2 A (linePoint a b x) r + Real.logb 2 (N : ℝ) +
            U * Real.logb 2 ((r : ℝ)+2))
    (hshort : ∀ D : ℝ, 0 ≤ D → ∃ S : ℝ, ∀ (r k : ℕ), (k : ℝ) ≤ D*((r : ℝ)+2) →
      let P := pool k (linePointPrecisionWord a b x r)
      0 < P.card → ∃ w ∈ P, (oraclePrefixComplexityNat ∅ w [] : ℝ) + Real.logb 2 (P.card : ℝ) ≤
        (k : ℝ) + S*(Real.logb 2 ((r : ℝ)+2)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (ε η δ : ℝ), 0 < ε → 0 < η → 0 < δ →
      LineEnumerationHypotheses a b x r ε η δ →
      ∀ A : Set ℕ,
        (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
          (uPrecisionComplexityNat 2 A (linePoint a b x) r : ℝ) +
          (4*ε/δ)*r + C*(Real.logb 2 ((r : ℝ)+2)+1) := by
  obtain ⟨padding, U, hU, hu⟩ := huniform
  obtain ⟨D, hD, hd⟩ := lineParameter_linear_budget a b padding
  obtain ⟨S, hs⟩ := hshort D hD
  obtain ⟨G, hG, R, hg⟩ := lineEnumeration_cardinality_of_short_hit a b x p₀ M hcenter hM pool hpass padding S
  obtain ⟨V, hV, hv⟩ := lineEnumeration_ambient_budget (by decide : 0 < 2) (lineParameters a b)
  obtain ⟨u, B, hB, hdistlow, hdisthi, hb⟩ := lineEnumeration_rational_slope_competitor a b x
  obtain ⟨sm, hsm⟩ := lineEnumeration_uniform_bounded_precision (linePoint a b x) (lineTriplePoint a b x) (max R 3)
  let C := 2*(U+G) + padding + 1 + V + 2*B + 4 + sm
  refine ⟨C, by dsimp [C]; positivity, fun r ε η δ hε hη hδ H A => ?_⟩
  let L := Real.logb 2 ((r : ℝ)+2)+1
  have hl0 : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hl0]
  have hL0 := zero_le_one.trans hL
  let K := precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r)
  let k := K + padding
  let P := pool k (linePointPrecisionWord a b x r)
  let obs := uPrecisionComplexityNat 2 A (linePoint a b x) r
  let tr := uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r
  change (tr : ℝ) ≤ obs + (4*ε/δ)*r + C*L
  by_cases hr : max R 3 ≤ r
  · obtain ⟨hN, hk, htr⟩ := hu A r ((le_max_right _ _).trans hr)
    change (tr : ℝ) ≤ obs + Real.logb 2 (P.card : ℝ) + U * Real.logb 2 ((r : ℝ)+2) at htr
    have hhit := hs r k (hd r) hN
    have hbits := hg r ((le_max_left _ _).trans hr) ε η δ hε.le hδ.le H.1 H.2 hhit
    change Real.logb 2 (P.card : ℝ) ≤ 2*ε*r + G*L at hbits
    have hlk := lineEnumeration_log_card_le hN hk
    change Real.logb 2 (P.card : ℝ) ≤ ((K+padding : ℕ) : ℝ) + 1 at hlk
    push_cast at hlk
    have hdim := hv r
    change (K : ℝ) ≤ (2 : ℕ) * (r : ℝ) + V*L at hdim
    have hK := H.1
    change (K : ℝ) ≤ _ at hK
    have hmin := lineEnumeration_rate_minimum (D := (tr : ℝ)-obs) (K := (K : ℝ))
      (logN := Real.logb 2 (P.card : ℝ)) (r := (r : ℝ)) (ε := ε) (η := η)
      (E := (U+G)*L) (c := (padding : ℝ)+1) (d := V*L)
      (by positivity) (by positivity) (by positivity)
      (by
        have hh := mul_nonneg hG hL0
        dsimp only [L] at hh ⊢
        nlinarith only [htr, hU, hh])
      (by linarith only [hlk]) (by simpa only [Nat.cast_ofNat] using hdim) hK
      (by nlinarith only [hbits, mul_nonneg hU hL0])
    let dist₀ := dist (lineParameters u (a*x+b-u*x)) (lineParameters a b)
    have hrad : dyadicRadius r ≤ dist₀ := by
      have h := dyadicRadius_antitone (show 2 ≤ r by omega)
      have eqr : dyadicRadius 2 = 1/4 := by norm_num [dyadicRadius]
      exact h.trans (by rw [eqr]; exact hdistlow.le)
    have hpen := H.2 u (a*x+b-u*x) (by ring) hrad (by linarith only [hdisthi])
    have hlog : -Real.logb 2 dist₀ ≤ 2 := by
      have pp : (1/4 : ℝ) = dyadicRadius 2 := by norm_num [dyadicRadius]
      have e : Real.logb 2 (dyadicRadius 2) = -2 := by
        rw [← pp, show (1/4 : ℝ) = (2⁻¹ : ℝ)^2 by norm_num, Real.logb_pow, Real.logb_inv,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        norm_num
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2) (dyadicRadius_pos 2)
        (show dyadicRadius 2 ≤ dist₀ by rw [← pp]; exact hdistlow.le)
      linarith only [h,e]
    have hcomp : δ*((r : ℝ) - (-Real.logb 2 dist₀)) ≤ (1-η+ε)*r+B*L := by
      dsimp only [dist₀,L]
      linarith only [hpen,hb r]
    have hh := lineEnumeration_rate_bound (Nat.cast_nonneg r) hε.le hη.le hδ hlog (mul_nonneg hB hL0) hmin hcomp
    have hcf := mul_le_mul_of_nonneg_left hL (show 0 ≤ (padding : ℝ)+1+4+sm by positivity)
    dsimp [C]
    nlinarith only [hh, hcf, (Nat.cast_nonneg sm : (0 : ℝ) ≤ sm)]
  · have hh : (tr : ℝ) ≤ obs + sm := by exact_mod_cast hsm A r (le_of_not_ge hr)
    have hcs : (sm : ℝ) ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg padding (α := ℝ)]
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hh' := mul_le_mul_of_nonneg_left hL hC
    have hεr : 0 ≤ (4*ε/δ)*(r : ℝ) := by positivity
    linarith only [hh,hcs,hh',hεr]

end Kolmogorov.PointToSet
