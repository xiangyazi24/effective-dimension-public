/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28DistanceCondition
import EffectiveDimension.Projections.OptimalHausdorffClosure
import EffectiveDimension.Projections.RetainRow
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Distance recovery under a fractional circle separation bound

Cholak et al., arXiv:2509.05211v2, Theorem 11, equations (37)–(39).
The cap description stays fixed under the pin oracle. The distance
decoder costs three times the separation error divided by the slope.
-/

namespace Kolmogorov.PointToSet.Cholak

open scoped ENNReal Computability

private theorem log_absorbed (c : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → pinned28Log c r ≤ e * r := by
  obtain ⟨N, hN⟩ := pinnedLemma31LogAbsorption_proved |c| |c| e
    (abs_nonneg _) (abs_nonneg _) he
  refine ⟨N, fun r hr => ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (capLogScale_nonneg r))
    (le_abs_self _)).trans (hN r hr)

/-- The cap, mixed chain rule and slope decoder convert the universal
competitor bound of Lemma 9 to the two-band distance estimate in Theorem 11. -/
theorem cholak_distance_of_separation (A : Set ℕ) (x y : PlanePoint)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hret : PinnedConditionC4 A x y)
    (ε η : ℚ) (he : 0 < ε) (hη : 0 ≤ η) :
    ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → t < r → (η : ℝ) * r ≤ pinned28PointK A y r →
      StullCircleSeparationSlope A x y r t σ ε η (advisedCapAdvice 2 (by decide) A y η r) →
      pinned28DistanceK A x y t + (η : ℝ) * r - pinned28PointK A y t -
        (10 + 3 / σ) * (ε : ℝ) * r ≤ pinned28DistanceK A x y r := by
  let J := oracleJoin A (pointOracle x)
  have hAJ : charOracle A ≤ᵀ charOracle J := oracle_joins _ _
  have he' : (0 : ℝ) < ε := by exact_mod_cast he
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  obtain ⟨a, _, ha⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨b, _, hb⟩ := advisedCap_retention_at 2 (by decide) A J hAJ y
  obtain ⟨c, _, R, hc⟩ := hret
  obtain ⟨d, _, hd⟩ := stull_pinnedLemma12_slope A x
  obtain ⟨S, hs⟩ := hd ε he
  obtain ⟨f, hf⟩ := advisedPrecisionComplexity_le_coarse_add_conditional 2 (by decide) J
  obtain ⟨g, hg⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 J
  obtain ⟨i, hi⟩ := hausdorffRet_precision_bound (euclideanPresentation 2) hAJ
  obtain ⟨k, hk⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    1 2 (by decide) (by decide) J
  obtain ⟨p, _, hp⟩ := pinned28DistanceConditionMap_proved A x y
  obtain ⟨q, _, hq⟩ := pinned28ScalarSelfInformation_le J (euclideanOne (dist x y))
  let Z := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) + g + i + k
  obtain ⟨N₀, h₀⟩ := log_absorbed a (show 0 < (ε : ℝ) / 2 by positivity)
  obtain ⟨N₁, h₁⟩ := log_absorbed b he'
  obtain ⟨N₂, h₂⟩ := log_absorbed c he'
  obtain ⟨N₃, h₃⟩ := log_absorbed d (mul_pos he' hσ)
  obtain ⟨N₄, h₄⟩ := log_absorbed f he'
  obtain ⟨N₅, h₅⟩ := log_absorbed p he'
  obtain ⟨N₆, h₆⟩ := log_absorbed q he'
  obtain ⟨N₇, h₇⟩ := log_absorbed Z he'
  refine ⟨R + S + N₀ + N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + N₇, ?_⟩
  intro r t hr htr hsat hsep
  let w := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
  have hprof := (ha (η : ℝ) hη' r).2 r le_rfl
  change |(advisedPrecisionComplexityNat 2 A y r w : ℝ) -
    min ((η : ℝ) * r) (pinned28PointK A y r)| ≤ pinned28Log a r at hprof
  rw [min_eq_left hsat] at hprof
  obtain ⟨hpl, hpu⟩ := abs_le.mp hprof
  have hseed : (advisedPrecisionComplexityNat 2 A y r w : ℝ) ≤
      ((η : ℝ) + (ε : ℝ) / 2) * r := by linarith only [hpu, h₀ r (by omega)]
  have hdecode := (hs σ y η w r t hσ hσ1 hη (by omega) htr hseed hsep).2
  have hret' := hc r (by omega)
  have hNI : pinned28PointK A y r - (ε : ℝ) * r ≤ pinned28PointK J y r := by
    change pinned28PointK A y r ≤ pinned28PointK J y r + _ + _ at hret'
    have h := h₂ r (by omega)
    unfold pinned28Log at h
    linarith only [hret', h]
  have hB := hb (η : ℝ) (ε : ℝ) hη' r hNI
  change (advisedPrecisionComplexityNat 2 A y r w : ℝ) - (ε : ℝ) * r -
    b * Real.logb 2 ((r : ℝ) + 2) - b ≤ (advisedPrecisionComplexityNat 2 J y r w : ℝ) at hB
  have hchain := hf w y r t htr.le
  have hcoarse : (advisedPrecisionComplexityNat 2 J y t w : ℝ) ≤
      pinned28PointK A y t + g + i := by
    have hg' := hg w y t
    have hi' := hi y (dyadicRadius t) (dyadicRadius_pos t)
    unfold pinned28PointK
    exact_mod_cast (by omega : advisedPrecisionComplexityNat 2 J y t w ≤
      precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius t) + g + i)
  let ρ := euclideanOne (dist x y)
  have hF : (advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
      J ρ y r t w : ℝ) ≤ pinned28DistanceOnPoint A x y r t + k := by
    unfold pinned28DistanceOnPoint
    exact_mod_cast hk w ρ y r t
  have hD : (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) J y y r t w : ℝ)
      ≤ (advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide) J ρ y r t w : ℝ) +
      ((oracleComplexity ∅ (stullParameterWord ε η) : ℝ) + 3 * (ε : ℝ) * r / σ +
        pinned28Log d r / σ) := hdecode
  have hdist := hp r t htr
  have hself := hq t r htr.le
  change pinned28DistanceSelf A x y r t ≤ pinned28DistanceK A x y r -
    pinned28DistanceK A x y t + q * Real.logb 2 ((r : ℝ) + 2) + q at hself
  have herrD : pinned28Log d r / σ ≤ (ε : ℝ) * r := (div_le_iff₀ hσ).mpr
    (by linarith only [h₃ r (by omega)])
  have hZ : Z ≤ (ε : ℝ) * r :=
    (le_add_of_nonneg_left (mul_nonneg (show 0 ≤ Z by dsimp [Z]; positivity)
      (capLogScale_nonneg r))).trans (h₇ r (by omega))
  have hdiv : 3 * (ε : ℝ) * (r : ℝ) / σ = (3 / σ) * ε * r := by ring
  rw [hdiv] at hD
  have hBerr := h₁ r (by omega)
  have hFerr := h₄ r (by omega)
  have hPerr := h₅ r (by omega)
  have hQerr := h₆ r (by omega)
  have hAerr := h₀ r (by omega)
  dsimp only [pinned28Log, Z] at hpl hBerr hFerr hPerr hQerr hAerr hdist hZ
  change (advisedPrecisionComplexityNat 2 J y r w : ℝ) ≤
    (advisedPrecisionComplexityNat 2 J y t w : ℝ) +
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) J y y r t w : ℝ) +
    f * Real.logb 2 ((r : ℝ) + 2) + f at hchain
  linarith only [hpl, hB, hchain, hcoarse, hF, hD, hdist, hself, herrD, hZ,
    hBerr, hFerr, hPerr, hQerr, hAerr, mul_nonneg he'.le (Nat.cast_nonneg (α := ℝ) r)]

end Kolmogorov.PointToSet.Cholak
