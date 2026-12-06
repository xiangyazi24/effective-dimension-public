/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFibreLemma
import EffectiveDimension.Projections.UniformFibreRecenteredCoding
import EffectiveDimension.Projections.UniformFibreCapRemoval
import EffectiveDimension.Projections.UniformFirstHitRank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of a planar projection fibre

Stull, *Pinned Distance Sets Using Effective Dimension*,
arXiv:2207.12501v2, Section 2.4, Lemma 9, pp. 6–7.

The printed fibre separation condition yields a dyadic annular
lower bound. The first-hit rank calculation gives the factor
three for two-coordinate recovery.

The local decoder supplied by the existing project proves a
cap-conditioned four-precision estimate. That conclusion uses
additional hypotheses, and does not itself imply the printed
mixed-precision conditional inequality of Lemma 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability RealInnerProductSpace

/-- The original, cap-dependent uniform exact-fibre witness and
annular rank bound. The fixed coarse enclosure is not needed.
Lutz–Stull (2018), MFCS Lemma 8; Stull (2022), Lemma 9. -/
theorem pinnedProjectionFibreRankBound
    (B A : Set ℕ) (z : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (η ε δ : ℝ) (hη : 0 ≤ η)
    (hηdim :
      ENNReal.ofReal η <
        (staticPointDimensions (euclideanPresentation 2) B z).1)
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : PlanePoint), ‖e‖ = 1 →
      ∀ (r : ℕ) (t : ℚ) (y : BitString),
        4 ≤ r →
        |(t : ℝ) - projectionScalar e z| < dyadicRadius r →
        AdvisedFibreCondition B e z η ε δ r
          (advisedCapAdvice 2 (by norm_num) B z η r) →
        y ∈ projectionIncidenceFirstHit B A e q₀ M
          (advisedCapAdvice 2 (by norm_num) B z η r)
          (projectionIncidenceSearchWord
            q₀ (projectionDirectionApprox e r) t 0 0 r)
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r)) →
        ∃ w : PlanePoint,
          projectionScalar e w = projectionScalar e z ∧
          ‖w - rationalEuclideanPoint
            (rationalEuclideanVectorDecode 2 y)‖ ≤
              (3 * (M : ℝ)) * dyadicRadius r ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ r →
            dyadicRadius k ≤ dist z w →
            dist z w < dyadicRadius (k - 1) →
            δ * ((r - k : ℕ) : ℝ) ≤
              ε * (r : ℝ) +
                C * Real.logb 2 ((r : ℝ) + 2) + C :=
  advisedFibre_rank_bound_uniform
    B A z q₀ M η ε δ hη hηdim hM

/-- Precision-r point complexity, given independent rational
centres for the direction at precision r and the point at t.
Stull (2022), Lemma 9, left-hand conditional term. -/
noncomputable def pinnedProjectionPointTriplePrecision
    (A : Set ℕ) (z e : PlanePoint) (r t : ℕ) : ℕ :=
  (⨆ j : ℕ,
    ⨆ (_hj : dist ((euclideanPresentation 2).ι j) e < dyadicRadius r),
    ⨆ k : ℕ,
    ⨆ (_hk : dist ((euclideanPresentation 2).ι k) z < dyadicRadius t),
    ⨅ i : ℕ,
    ⨅ (_hi : dist ((euclideanPresentation 2).ι i) z < dyadicRadius r),
      (oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 2 j))
          (natBits (euclideanCanonicalIndex 2 k))) : ENat)).toNat

/-- Precision-r projection complexity, given independent direction
and point condition centres at precisions r and t.
Stull (2022), Lemma 9, right-hand conditional term. -/
noncomputable def pinnedProjectionScalarTriplePrecision
    (A : Set ℕ) (z e : PlanePoint) (r t : ℕ) : ℕ :=
  (⨆ j : ℕ,
    ⨆ (_hj : dist ((euclideanPresentation 2).ι j) e < dyadicRadius r),
    ⨆ k : ℕ,
    ⨆ (_hk : dist ((euclideanPresentation 2).ι k) z < dyadicRadius t),
    ⨅ i : ℕ,
    ⨅ (_hi :
      dist ((euclideanPresentation 1).ι i)
        (euclideanOne (projectionScalar e z)) < dyadicRadius r),
      (oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 1 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 2 j))
          (natBits (euclideanCanonicalIndex 2 k))) : ENat)).toNat

/-- Every distinct exact-fibre competitor in the coarse ball has
the printed ordinary-complexity lower bound, including the real
separation exponent s = -log₂(dist z w) ≤ r.
Stull (2022), Lemma 9(ii), p. 6. -/
def PinnedProjectionFibreSeparation
    (z e : PlanePoint) (η ε : ℚ) (r t : ℕ) : Prop :=
  ∀ w : PlanePoint,
    w ≠ z →
    dist z w < dyadicRadius t →
    projectionScalar e w = projectionScalar e z →
    -(Real.logb 2 (dist z w)) ≤ (r : ℝ) →
    (η : ℝ) * (r : ℝ) +
      min ((ε : ℝ) * (r : ℝ))
        ((r : ℝ) + Real.logb 2 (dist z w) -
          (ε : ℝ) * (r : ℝ)) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (∅ : Set ℕ) w (dyadicRadius r) : ℝ)

/-- The printed statement with its two precision-complexity
hypotheses and a logarithmic coefficient selected before the
arbitrary oracle and precision parameters. This proposition is
not established by the cap-dependent local estimates below.
Stull (2022), Lemma 9, pp. 6–7. -/
def PinnedProjectionLemma
    (z e : PlanePoint) (η ε : ℚ) : Prop :=
  ‖e‖ = 1 → 0 ≤ η → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Set ℕ) (r t : ℕ),
        (precisionComplexityNat (euclideanPresentation 2)
          (∅ : Set ℕ) z (dyadicRadius r) : ℝ) ≤
          ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) →
        PinnedProjectionFibreSeparation z e η ε r t →
        (pinnedProjectionPointTriplePrecision A z e r t : ℝ) ≤
          (pinnedProjectionScalarTriplePrecision A z e r t : ℝ) +
            3 * (ε : ℝ) * (r : ℝ) +
            fibreParameterComplexity (∅ : Set ℕ) ε η +
            C * Real.logb 2 ((r : ℝ) + 2) + C

/-- A dyadic radius has base-two logarithm equal to minus its
precision exponent. Stull (2022), Lemma 9. -/
private theorem pinnedProjection_logb_dyadicRadius (s : ℕ) :
    Real.logb 2 (dyadicRadius s) = -(s : ℝ) := by
  simp [dyadicRadius, Real.logb_pow, Real.logb_inv]

/-- The real logarithmic competitor lower bound from the printed
Lemma 9 implies its integer-annulus form, without a dimension cap
or a coarse-centre hypothesis. Stull (2022), Lemma 9(ii). -/
theorem pinnedProjection_fibre_annular_lower
    (z e : PlanePoint) (η ε : ℚ) (r t : ℕ)
    (hsep : PinnedProjectionFibreSeparation z e η ε r t)
    (w : PlanePoint) (s : ℕ)
    (hne : w ≠ z)
    (hnear : dist z w < dyadicRadius t)
    (hproj : projectionScalar e w = projectionScalar e z)
    (_hs : 1 ≤ s) (hsr : s ≤ r)
    (hlow : dyadicRadius s ≤ dist z w)
    (_hhigh : dist z w < dyadicRadius (s - 1)) :
    (η : ℝ) * (r : ℝ) +
      min ((ε : ℝ) * (r : ℝ))
        (((r - s : ℕ) : ℝ) - (ε : ℝ) * (r : ℝ)) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (∅ : Set ℕ) w (dyadicRadius r) : ℝ) := by
  have hLogLower : -(s : ℝ) ≤ Real.logb 2 (dist z w) := by
    have h := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (dyadicRadius_pos s) hlow
    simpa only [pinnedProjection_logb_dyadicRadius] using h
  have hsReal : (s : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hsr
  have hScope : -(Real.logb 2 (dist z w)) ≤ (r : ℝ) := by
    linarith only [hLogLower, hsReal]
  have hSub : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := by
    exact Nat.cast_sub hsr
  have hRight :
      ((r - s : ℕ) : ℝ) - (ε : ℝ) * (r : ℝ) ≤
        (r : ℝ) + Real.logb 2 (dist z w) -
          (ε : ℝ) * (r : ℝ) := by
    rw [hSub]
    linarith only [hLogLower]
  have hMin :
      min ((ε : ℝ) * (r : ℝ))
        (((r - s : ℕ) : ℝ) - (ε : ℝ) * (r : ℝ)) ≤
      min ((ε : ℝ) * (r : ℝ))
        ((r : ℝ) + Real.logb 2 (dist z w) -
          (ε : ℝ) * (r : ℝ)) :=
    min_le_min le_rfl hRight
  have hSep := hsep w hne hnear hproj hScope
  linarith only [hMin, hSep]

/-- From a short accepted program and the printed competitor
bound, the annulus has at most three-times-slack cost after
recovering two planar coordinates.
Stull (2022), Lemma 9; Lutz–Stull, projection Lemma 3.1. -/
theorem pinnedProjection_twoCoordinate_rank
    (η θ : ℝ)
    (r s : ℕ) (E K : ℝ)
    (hsmall : E < (θ / 2) * (r : ℝ))
    (hUpper : K ≤ η * (r : ℝ) +
      (θ / 2) * (r : ℝ))
    (hLower :
      η * (r : ℝ) +
        min (θ * (r : ℝ))
          (((r - s : ℕ) : ℝ) - θ * (r : ℝ)) ≤ K + E) :
    2 * ((r - s : ℕ) : ℝ) ≤
      3 * θ * (r : ℝ) + 2 * E := by
  have hMin :
      min (θ * (r : ℝ))
        (((r - s : ℕ) : ℝ) - θ * (r : ℝ)) ≤
          (θ / 2) * (r : ℝ) + E := by
    linarith only [hUpper, hLower]
  have hRank :=
    advisedFibre_separation_from_competitor
      θ r s E hsmall hMin
  nlinarith only [hRank]

/-- The local decoding estimate with the finite cap word retained
in the condition. The same oracle is used in the first-hit search,
competitor hypothesis, and conditional complexity.
Stull (2022), Section 3.3, equation (3.5).
The printed Lemma 9 requires fewer hypotheses. -/
theorem pinnedProjection_advised_local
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
              (advisedFibreConditionalComplexityNat A z e r a
                (advisedCapAdvice 2 (by norm_num)
                  A z (η : ℝ) r) : ℝ) ≤
                3 * (θ : ℝ) * (r : ℝ) +
                  fibreParameterComplexity A θ η +
                  C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, N, hN, hLocal⟩ :=
    advisedFibreLocalEstimatesUniform A z θ hθ
  refine ⟨C, hC, N, hN, ?_⟩
  intro η hη a r ha har hNr e he hCap hComp
  exact (hLocal η hη a r ha har hNr e he hCap hComp).2

/-- The finite-cap removal term and the local decoder together
bound the unadvised conditional complexity by three-times-slack
plus the excess of the original precision complexity over ηr.
Stull (2022), Section 3.3, equations (3.4)–(3.5).
The cap-dependent hypotheses are additional to printed Lemma 9. -/
theorem pinnedProjection_local_with_cap_cost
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
                    ((precisionComplexityNat (euclideanPresentation 2) A z
                      (dyadicRadius r) : ℝ) -
                        (η : ℝ) * (r : ℝ)) +
                  C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, N, hN, hLocal⟩ :=
    advisedFibreLocalEstimatesUniform A z θ hθ
  refine ⟨2 * C, by positivity, N, hN, ?_⟩
  intro η hη a r ha har hNr e he hCap hComp
  obtain ⟨hRemoval, hDecoder⟩ :=
    hLocal η hη a r ha har hNr e he hCap hComp
  linarith only [hRemoval, hDecoder]

end Kolmogorov.PointToSet
