/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFibreRecenteredCoding
import EffectiveDimension.Projections.UniformBootstrapPremises
import EffectiveDimension.Projections.UniformLocalEstimates
import EffectiveDimension.Projections.UniformNormalDecoder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional fibre information on yellow and teal intervals

The finite-condition fibre estimate retains a cap budget and a
lower bound on every exact-fibre competitor. The normal information
theorem requires conditional information of the direction before it
can give that competitor bound. The scalar yellow and teal predicates
alone do not supply these hypotheses.

Stull, Theorem 13, Section 3.4, equations (3.4)–(3.6).
Lutz–Stull (2018), MFCS Lemmas 8–9.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

/-- Nonnegativity of binary logarithmic precision overhead.
Lutz–Lutz (2018), Theorem 3. -/
private theorem stullLocalLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- The first dyadic annulus is disjoint from the strict coarse
ball. Stull, Theorem 13, Section 3.4, competitor geometry. -/
theorem stullProjection_outerAnnulus_disjoint
    (z w : PlanePoint) (a : ℕ)
    (hnear : dist z w < dyadicRadius a) :
    ¬ dyadicRadius a ≤ dist z w :=
  not_le_of_gt hnear

/-- Any annular competitor inside the strict coarse ball has an
annulus index greater than the coarse precision.
Stull, Theorem 13, Section 3.4. -/
theorem stullProjection_competitor_annulus_strict
    (z w : PlanePoint) (a s : ℕ)
    (hnear : dist z w < dyadicRadius a)
    (hlow : dyadicRadius s ≤ dist z w) :
    a < s := by
  by_contra hnot
  have hsa : s ≤ a := Nat.le_of_not_gt hnot
  have hrad : dyadicRadius a ≤ dyadicRadius s :=
    dyadicRadius_antitone hsa
  exact (stullProjection_outerAnnulus_disjoint z w a hnear)
    (hrad.trans hlow)

/-- Combining cap removal (3.4) with the advised local bound (3.5)
gives a four-precision information estimate whose constant is
chosen before cap levels, scales and unit directions.
Stull, Theorem 13, Section 3.4. -/
theorem stullProjection_fibreInformation_of_competitors
    (A : Set ℕ) (z : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ (η : ℚ), 0 ≤ η →
          ∀ (a r : ℕ), 1 ≤ a → a ≤ r → N ≤ r →
          ∀ e : PlanePoint, ‖e‖ = 1 →
            (advisedPrecisionComplexityNat 2 A z r
              (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
                ((η : ℝ) + (θ : ℝ) / 2) * (r : ℝ) →
            AdvisedFibreCompetitorCondition A z e η θ r a →
            (fibreConditionalComplexityNat A z e r a : ℝ) ≤
              3 * (θ : ℝ) * (r : ℝ) +
                fibreParameterComplexity A θ η +
                max 0
                  ((precisionComplexityNat
                    (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) -
                    (η : ℝ) * (r : ℝ)) +
                C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨D, hD, N, hN, hEstimates⟩ :=
    advisedFibreLocalEstimatesUniform A z θ hθ
  refine ⟨2 * D, by positivity, N, hN, ?_⟩
  intro η hη a r ha har hNr e he hCap hCompetitor
  obtain ⟨hRemoval, hAdvised⟩ :=
    hEstimates η hη a r ha har hNr
      e he hCap hCompetitor
  linarith only [hRemoval, hAdvised]

/-- Yellow profile growth turns the target cap level into the
yellow excess charge for the four-precision fibre information.
The cap budget, competitor condition and parameter description
remain explicit. Stull, Theorem 13, Section 3.4, (3.6);
Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem stullProjection_fibreYellow_of_competitors
    (A : Set ℕ) (z : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ (η : ℚ), 0 ≤ η →
          ∀ (a r : ℕ), 1 ≤ a → N ≤ r →
            PinnedDistanceYellowInterval
              (pinnedDistancePrecisionProfile A z) a r →
            (η : ℝ) * (r : ℝ) =
              pinnedDistancePrecisionProfile A z a +
                ((r : ℝ) - (a : ℝ)) -
                  3 * (θ : ℝ) * (r : ℝ) →
          ∀ e : PlanePoint, ‖e‖ = 1 →
            (advisedPrecisionComplexityNat 2 A z r
              (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
                ((η : ℝ) + (θ : ℝ) / 2) * (r : ℝ) →
            AdvisedFibreCompetitorCondition A z e η θ r a →
            (fibreConditionalComplexityNat A z e r a : ℝ) ≤
              (conditionalPrecisionComplexityNat
                2 2 (by decide) (by decide) A z z r a : ℝ) -
                ((r : ℝ) - (a : ℝ)) +
                6 * (θ : ℝ) * (r : ℝ) +
                fibreParameterComplexity A θ η +
                C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨D, hD, N, hN, hInformation⟩ :=
    stullProjection_fibreInformation_of_competitors
      A z θ hθ
  obtain ⟨cChain, hChain⟩ :=
    precisionComplexity_le_coarse_add_conditional
      2 (by decide) A
  let C : ℝ := D + |cChain|
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, N, hN, ?_⟩
  intro η hη a r ha hNr hYellow hTarget
    e he hCap hCompetitor
  have har : a ≤ r := hYellow.1
  have hEnd := hYellow.2 r har le_rfl
  have hθReal : (0 : ℝ) ≤ (θ : ℝ) := by
    exact_mod_cast (le_of_lt hθ)
  have hrReal : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hθr : 0 ≤ (θ : ℝ) * (r : ℝ) :=
    mul_nonneg hθReal hrReal
  have hSurplus :
      0 ≤ pinnedDistancePrecisionProfile A z r -
        (η : ℝ) * (r : ℝ) := by
    linarith only [hEnd, hTarget, hθr]
  have hAt :
      (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        3 * (θ : ℝ) * (r : ℝ) +
          fibreParameterComplexity A θ η +
          max 0
            (pinnedDistancePrecisionProfile A z r -
              (η : ℝ) * (r : ℝ)) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
    simpa only [pinnedDistancePrecisionProfile] using
      hInformation η hη a r ha har hNr e he hCap hCompetitor
  rw [max_eq_right hSurplus] at hAt
  have hSelf :
      pinnedDistancePrecisionProfile A z r -
        pinnedDistancePrecisionProfile A z a ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A z z r a : ℝ) +
          cChain := by
    have h := hChain z r a
    dsimp only [pinnedDistancePrecisionProfile]
    linarith only [h]
  have hCoeff : D ≤ C := by
    dsimp only [C]
    linarith [abs_nonneg cChain]
  have hScale :
      D * Real.logb 2 ((r : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCoeff (stullLocalLog_nonneg r)
  have hConst : D + cChain ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cChain]
  linarith only [hAt, hSelf, hTarget, hScale, hConst]

/-- The teal cap target yields a six-theta four-precision fibre
bound when the cap budget and competitor estimate are provided.
The teal predicate alone is not the competitor estimate.
Stull, Theorem 13, Section 3.4, teal row (3.6). -/
theorem stullProjection_fibreTeal_of_competitors
    (A : Set ℕ) (z : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ (η : ℚ), 0 ≤ η →
          ∀ (a r : ℕ), 1 ≤ a → N ≤ r →
            PinnedDistanceTealInterval
              (pinnedDistancePrecisionProfile A z) a r →
            (η : ℝ) * (r : ℝ) =
              pinnedDistancePrecisionProfile A z r -
                3 * (θ : ℝ) * (r : ℝ) →
          ∀ e : PlanePoint, ‖e‖ = 1 →
            (advisedPrecisionComplexityNat 2 A z r
              (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
                ((η : ℝ) + (θ : ℝ) / 2) * (r : ℝ) →
            AdvisedFibreCompetitorCondition A z e η θ r a →
            (fibreConditionalComplexityNat A z e r a : ℝ) ≤
              6 * (θ : ℝ) * (r : ℝ) +
                fibreParameterComplexity A θ η +
                C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, N, hN, hInformation⟩ :=
    stullProjection_fibreInformation_of_competitors
      A z θ hθ
  refine ⟨C, hC, N, hN, ?_⟩
  intro η hη a r ha hNr hTeal hTarget
    e he hCap hCompetitor
  have har : a ≤ r := hTeal.1
  have hθReal : (0 : ℝ) ≤ (θ : ℝ) := by
    exact_mod_cast (le_of_lt hθ)
  have hrReal : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hθr : 0 ≤ (θ : ℝ) * (r : ℝ) :=
    mul_nonneg hθReal hrReal
  have hSurplus :
      0 ≤ pinnedDistancePrecisionProfile A z r -
        (η : ℝ) * (r : ℝ) := by
    linarith only [hTarget, hθr]
  have hAt :
      (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        3 * (θ : ℝ) * (r : ℝ) +
          fibreParameterComplexity A θ η +
          max 0
            (pinnedDistancePrecisionProfile A z r -
              (η : ℝ) * (r : ℝ)) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
    simpa only [pinnedDistancePrecisionProfile] using
      hInformation η hη a r ha har hNr e he hCap hCompetitor
  rw [max_eq_right hSurplus] at hAt
  linarith only [hAt, hTarget]

/-- Yellow growth is sufficient for the numerical competitor lower
bound once cap and normal-direction information have supplied the
sum of a saturated profile and an annular rank, up to E.
Stull, Theorem 13, Section 3.4, equation (3.5). -/
theorem stullProjection_yellow_competitor_arithmetic
    (F : ℕ → ℝ) (a s r : ℕ) (η θ E : ℝ)
    (hYellow : PinnedDistanceYellowInterval F a r)
    (has : a ≤ s) (hsr : s ≤ r)
    (hTarget :
      η * (r : ℝ) = F a + ((r : ℝ) - (a : ℝ)) -
        3 * θ * (r : ℝ))
    (hθr : 0 ≤ θ * (r : ℝ))
    (hE : E ≤ θ * (r : ℝ)) :
    η * (r : ℝ) +
        min (θ * (r : ℝ))
          (((r - s : ℕ) : ℝ) - θ * (r : ℝ)) ≤
      min (F s) (η * (r : ℝ)) +
        ((r - s : ℕ) : ℝ) - E := by
  have hYellowAt := hYellow.2 s has hsr
  have hSub :
      ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) :=
    Nat.cast_sub hsr
  rw [hSub]
  by_cases hSat : F s ≤ η * (r : ℝ)
  · rw [min_eq_left hSat]
    have hMin :
        min (θ * (r : ℝ))
            (((r : ℝ) - (s : ℝ)) - θ * (r : ℝ)) ≤
          θ * (r : ℝ) :=
      min_le_left _ _
    linarith only [hYellowAt, hTarget, hθr, hE, hMin]
  · have hSat' : η * (r : ℝ) ≤ F s :=
      le_of_lt (lt_of_not_ge hSat)
    rw [min_eq_right hSat']
    have hMin :
        min (θ * (r : ℝ))
            (((r : ℝ) - (s : ℝ)) - θ * (r : ℝ)) ≤
          ((r : ℝ) - (s : ℝ)) - θ * (r : ℝ) :=
      min_le_right _ _
    linarith only [hE, hMin]

end

end Kolmogorov.PointToSet
