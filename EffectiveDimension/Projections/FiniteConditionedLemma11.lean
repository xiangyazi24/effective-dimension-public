/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFibreRecenteredCoding
import EffectiveDimension.Projections.UniformFibreCapRemoval
import EffectiveDimension.Projections.CapConsolidation
import EffectiveDimension.Projections.RetainRow
import EffectiveDimension.Projections.UniformCanonicalComparison
import EffectiveDimension.Projections.UniformNormalDecoder
import EffectiveDimension.Projections.UniformProjectionIntegerDichotomy
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-conditioned projection reconstruction on yellow and teal intervals

Fiedler--Stull, Universal Sets for Projections, Section 3,
Lemmas 11 and 14--17. The results below verify quantitative
pieces of the paper's finite-condition argument, not the complete
printed conclusion. All finite advice remains a string condition
of the same universal machine, not an oracle carrying the point.

## Proof dependencies in the order of the paper

1. Lemma 11's hypothesis is a lower bound on
   K^A_{s,b}(e | x) at every s ≤ b-a, with finite precision b
   on the condition x. MISSING: a packaged theorem that transports
   precisely this finite-condition hypothesis through arbitrary
   joins and cap advice with O(log b) overhead.
   Existing stullProjectionUniform_allPoints assumes a different
   direction-randomness interface and the whole point oracle;
   lutzStull_projection_precision_lower is a global slope theorem,
   not the required affine finite-precision statement.

2. Lemma 7's capping at a rate chosen from the profile:
   advisedCapAdvice_profile_uniform and
   advisedCapAdvice_joint_bounds supply uniform cap profiles;
   advisedCap_retention_at supplies noninterference under oracle
   extension; advisedCap_condition_preservation_uniform supplies
   finite-condition preservation; and
   fibreCapWordRemoval_fourPrecision_uniform removes the advice.
   MISSING: a source-level rational approximation to the
   paper's b-dependent cap rate and its nonnegative/boundary
   cases without a loss larger than O((log b)^2).

3. Lemma 15, competitor incompressibility on an exact fibre:
   planar_normal_row_uniform supplies an annular inequality
   with a finite condition string; conditionalPrecisionComplexityNat
   and advisedConditionalPrecisionComplexityNat represent the
   finite-coordinate complexity of e conditioned on x.
   MISSING: the implication from the printed direction hypothesis
   to the required competitor bound uniformly for every annulus,
   with cap retained and with the printed logarithmic loss.
   The coarse/fine geometry of printed Lemma 15 must not be
   replaced by a stronger assertion unsupported by the code.

4. Lemma 14, finite-conditioned enumeration on an exact fibre:
   projectionIncidenceBaseFirstHit_description_uniform and
   advisedFibreLocalEstimatesUniform provide search/code
   ingredients; fibreConditionalComplexityNat represents the
   four-precision fibre cost. MISSING: the paper's finite-condition
   Lemma 14 with one rank/complexity constant independent of
   b, a, the tested projection centre, and arbitrary observer
   oracle, and with its minimum of a log-squared escape cost and
   sigma times the annular deficit.

5. Lemmas 16--17, yellow and teal: the chosen cap level cancels
   against the upper chain term. Existing
   advisedPrecisionComplexity_le_coarse_add_conditional and
   advisedCoarse_add_conditional_le_precisionComplexity give
   self-conditioning comparisons. MISSING: the paper's mixed
   four-precision symmetry and recovery with the same independent
   finite centres. In particular, the available theorem
   stullProjection_canonicalLocalInformation_le_fibre bounds
   the canonical information ABOVE the fibre information;
   the reverse inequality needed for Lemma 11 is not present.

6. The arithmetic in Lemma 14 and the log-squared cap
   cancellation in Lemmas 16--17 are established below.
   MISSING: a source theorem producing the hypotheses of the
   yellow and teal cancellation theorems from the printed
   fractional color conditions, with one constant chosen
   before the precision. Without it, the printed Lemma 11
   is not established by this module.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability RealInnerProductSpace

/-- The logarithmic precision parameter used in the finite-conditioned
projection estimates. Fiedler--Stull, Lemma 11. -/
noncomputable def finiteConditionedLog (b : ℕ) : ℝ :=
  Real.logb 2 ((b : ℝ) + 2)

/-- The precision logarithm is at least one at every natural scale.
Fiedler--Stull, Lemmas 14--17, logarithmic budgets. -/
theorem finiteConditionedLog_one_le (b : ℕ) :
    (1 : ℝ) ≤ finiteConditionedLog b := by
  have harg : (2 : ℝ) ≤ (b : ℝ) + 2 := by
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith only [hb]
  unfold finiteConditionedLog
  calc
    (1 : ℝ) = Real.logb 2 2 :=
      (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
    _ ≤ Real.logb 2 ((b : ℝ) + 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2) harg

/-- A linear logarithmic loss is bounded by a squared-logarithmic
loss at the same precision. Fiedler--Stull, Lemma 11. -/
theorem finiteConditionedLog_le_square (b : ℕ) :
    finiteConditionedLog b ≤ (finiteConditionedLog b) ^ 2 := by
  have hL := finiteConditionedLog_one_le b
  have hpos : 0 ≤ finiteConditionedLog b :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1) hL
  have hproduct :
      0 ≤ finiteConditionedLog b * (finiteConditionedLog b - 1) :=
    mul_nonneg hpos (sub_nonneg.mpr hL)
  nlinarith only [hproduct]

/-- Uniform full-precision cap and cap-word length estimates with
quadratic logarithmic overhead. No lower-dimension restriction on
the nonnegative cap level is needed for this pair of properties.
Fiedler--Stull, Lemma 7 and Lemma 16. -/
theorem finiteConditionedCapProfile
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ b : ℕ,
        ((advisedCapAdvice 2 (by norm_num) A x η b).length : ℝ) ≤
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A x
              (dyadicRadius b) : ℝ) - η * (b : ℝ)) +
          C * (finiteConditionedLog b) ^ 2 + C ∧
        (advisedPrecisionComplexityNat 2 A x b
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) ≤
          η * (b : ℝ) +
          C * (finiteConditionedLog b) ^ 2 + C := by
  obtain ⟨C, hC, hProfile⟩ :=
    advisedCapAdvice_profile_uniform 2 (by norm_num) A x
  refine ⟨C, hC, ?_⟩
  intro η hη b
  obtain ⟨hLength, hProfileAll⟩ := hProfile η hη b
  have hUpper := (abs_le.mp (hProfileAll b le_rfl)).2
  have hMin :
      min (η * (b : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius b) : ℝ) ≤ η * (b : ℝ) :=
    min_le_left _ _
  have hScale :=
    mul_le_mul_of_nonneg_left (finiteConditionedLog_le_square b) hC
  constructor
  · dsimp only [finiteConditionedLog] at hScale ⊢
    linarith only [hLength, hScale]
  · dsimp only [finiteConditionedLog] at hScale ⊢
    linarith only [hUpper, hMin, hScale]

/-- A finite cap preserves the complexity of a finitely conditioned
point up to a squared logarithm. The bound is uniform in the cap rate,
output point, and both precision parameters.
Fiedler--Stull, Lemma 7 and Lemma 16; Stull, Lemma 11. -/
theorem finiteConditionedCapPreservation
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η →
      ∀ (y : PlanePoint) (t b : ℕ),
        (conditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num) A y x t b : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num) A y x t b
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) +
          C * (finiteConditionedLog b) ^ 2 + C := by
  obtain ⟨C, hC, hPreserve⟩ :=
    advisedCap_condition_preservation_uniform
      2 2 (by norm_num) (by norm_num) A x
  refine ⟨C, hC, ?_⟩
  intro η hη y t b
  have h := hPreserve η hη y t b
  have hScale :=
    mul_le_mul_of_nonneg_left (finiteConditionedLog_le_square b) hC
  dsimp only [finiteConditionedLog] at hScale ⊢
  linarith only [h, hScale]

/-- An oracle extension retaining the unadvised precision complexity
of x also retains the cap-advised complexity, with squared-logarithmic
overhead. This is conditional on the displayed pointwise oracle
noninterference inequality, not a consequence of direction randomness
alone. Fiedler--Stull, Lemma 7 and Lemma 16. -/
theorem finiteConditionedCapRetention
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B)
    (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η ε : ℝ), 0 ≤ η → ∀ b : ℕ,
        ((precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) - ε * (b : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) B x
              (dyadicRadius b) : ℝ)) →
        (advisedPrecisionComplexityNat 2 B x b
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) ≥
          (advisedPrecisionComplexityNat 2 A x b
            (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) -
            ε * (b : ℝ) -
            C * (finiteConditionedLog b) ^ 2 - C := by
  obtain ⟨C, hC, hRetain⟩ :=
    advisedCap_retention_at 2 (by norm_num) A B hAB x
  refine ⟨C, hC, ?_⟩
  intro η ε hη b hNoninterference
  have h := hRetain η ε hη b hNoninterference
  have hScale :=
    mul_le_mul_of_nonneg_left (finiteConditionedLog_le_square b) hC
  dsimp only [finiteConditionedLog] at hScale ⊢
  linarith only [h, hScale]

/-- Removing finite cap advice increases the four-precision fibre
complexity by at most the positive excess of uncapped complexity
over the cap threshold plus a squared-logarithmic term.
Fiedler--Stull, Lemma 7 and Lemmas 16--17. -/
theorem finiteConditionedFibreCapRemoval
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η →
      ∀ (e : PlanePoint) (b a : ℕ),
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          (advisedFibreConditionalComplexityNat A x e b a
            (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) +
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A x
              (dyadicRadius b) : ℝ) - η * (b : ℝ)) +
          C * (finiteConditionedLog b) ^ 2 + C := by
  obtain ⟨C, hC, hRemoval⟩ :=
    fibreCapWordRemoval_fourPrecision_uniform A x
  refine ⟨C, hC, ?_⟩
  intro η hη e b a
  have h := hRemoval η hη e b a
  have hScale :=
    mul_le_mul_of_nonneg_left (finiteConditionedLog_le_square b) hC
  dsimp only [finiteConditionedLog] at hScale ⊢
  linarith only [h, hScale]

/-- In the finite enumeration of Fiedler--Stull, Lemma 14,
a competitor with an upper complexity budget below the quadratic
escape branch must obey the linear annular branch. Consequently
the deficit b-s is logarithmic. No description of a whole point
oracle enters this arithmetic argument. -/
theorem finiteConditionedAnnularDeficit
    (η σ c₁ c₂ L b s K : ℝ)
    (hσ : 0 < σ)
    (hUpper : K ≤ η * b + (c₁ + 2) * L)
    (hLower :
      η * b +
        min (c₂ * L ^ 2) (σ * (b - s) - c₁ * L) ≤ K)
    (hEscape : (c₁ + 2) * L < c₂ * L ^ 2) :
    b - s ≤ ((2 * c₁ + 2) * L) / σ := by
  have hMin :
      min (c₂ * L ^ 2) (σ * (b - s) - c₁ * L) ≤
        (c₁ + 2) * L := by
    linarith only [hUpper, hLower]
  rcases min_le_iff.mp hMin with hFirst | hSecond
  · exfalso
    linarith only [hEscape, hFirst]
  · apply (le_div_iff₀ hσ).2
    nlinarith only [hSecond]

/-- A cap threshold selected below the ordinary point complexity
makes the positive-part excess exactly the difference between the
complexity and the threshold. Fiedler--Stull, Lemma 16. -/
theorem finiteConditionedCapExcess
    (K threshold : ℝ) (h : threshold ≤ K) :
    max 0 (K - threshold) = K - threshold := by
  exact max_eq_right (sub_nonneg.mpr h)

/-- The algebraic yellow-cap cancellation in Fiedler--Stull, Lemma 16.
A cap rate satisfying the paper's profile equation converts an
unadvised fibre bound into the desired decrement by sigma(b-a),
provided the advised decoder is logarithmic, the ordinary profile
satisfies the finite-condition upper chain inequality, and the
chosen threshold does not exceed K_b(x). The latter premises have
not been obtained here from the printed color condition. -/
theorem finiteConditionedYellowCapCancellation
    (A : Set ℕ) (x : PlanePoint)
    (E H : ℝ) (hE : 0 ≤ E) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ) (hab : a ≤ b)
        (η σ : ℝ), 0 ≤ η →
        (η * (b : ℝ) =
          (precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius a) : ℝ) +
          σ * ((b : ℝ) - (a : ℝ)) -
          2 * (finiteConditionedLog b) ^ 2) →
        (η * (b : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius b) : ℝ)) →
        ((precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius a) : ℝ) +
          (conditionalPrecisionComplexityNat
            2 2 (by norm_num) (by norm_num) A x x b a : ℝ) +
          H * finiteConditionedLog b + H) →
        ((advisedFibreConditionalComplexityNat A x e b a
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) ≤
          E * finiteConditionedLog b + E) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by norm_num) (by norm_num) A x x b a : ℝ) -
            σ * ((b : ℝ) - (a : ℝ)) +
            D * (finiteConditionedLog b) ^ 2 + D := by
  obtain ⟨C, hC, hRemoval⟩ :=
    fibreCapWordRemoval_fourPrecision_uniform A x
  let D : ℝ := C + E + H + 3
  have hD : 0 ≤ D := by
    dsimp only [D]
    linarith only [hC, hE, hH]
  refine ⟨D, hD, ?_⟩
  intro e a b hab η σ hη hThreshold hBelow hChain hAdvised
  let L : ℝ := finiteConditionedLog b
  have hL : 1 ≤ L := finiteConditionedLog_one_le b
  have hLsquare : L ≤ L ^ 2 := finiteConditionedLog_le_square b
  have hLsquareNonneg : 0 ≤ L ^ 2 := sq_nonneg L
  have hCoeffNonneg : 0 ≤ C + E + H := by linarith only [hC, hE, hH]
  have hLscale :
      (C + E + H) * L ≤ (C + E + H) * L ^ 2 :=
    mul_le_mul_of_nonneg_left hLsquare hCoeffNonneg
  have hCoeff : 2 + C + E + H ≤ D := by
    dsimp only [D]
    linarith
  have hScaled :
      (2 + C + E + H) * L ^ 2 ≤ D * L ^ 2 :=
    mul_le_mul_of_nonneg_right hCoeff hLsquareNonneg
  have hConstant : C + E + H ≤ D := by
    dsimp only [D]
    linarith
  have hCap :
      (fibreConditionalComplexityNat A x e b a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A x e b a
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) +
        max 0
          ((precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius b) : ℝ) - η * (b : ℝ)) +
        C * L + C := by
    simpa only [L, finiteConditionedLog] using
      (hRemoval η hη e b a)
  have hExcess :
      max 0
        ((precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) - η * (b : ℝ)) =
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) - η * (b : ℝ) :=
    finiteConditionedCapExcess _ _ hBelow
  rw [hExcess] at hCap
  have hMain :
      (fibreConditionalComplexityNat A x e b a : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num) A x x b a : ℝ) -
          σ * ((b : ℝ) - (a : ℝ)) +
          (2 + C + E + H) * L ^ 2 + (C + E + H) := by
    nlinarith only [hCap, hAdvised, hChain, hThreshold, hLscale]
  dsimp only [L] at hMain hScaled
  linarith only [hMain, hScaled, hConstant]

/-- The analogous teal-cap cancellation in Fiedler--Stull, Lemma 17.
When the selected cap threshold is K_b(x)-2(log b)^2 and the
advised four-precision reconstruction costs O(log b), the
unadvised four-precision fibre information costs O((log b)^2).
The existence and decoding properties of such a cap are
additional premises, not consequences proved from tealness here. -/
theorem finiteConditionedTealCapCancellation
    (A : Set ℕ) (x : PlanePoint)
    (E : ℝ) (hE : 0 ≤ E) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ) (η : ℝ), 0 ≤ η →
        (η * (b : ℝ) =
          (precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius b) : ℝ) -
          2 * (finiteConditionedLog b) ^ 2) →
        ((advisedFibreConditionalComplexityNat A x e b a
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) ≤
          E * finiteConditionedLog b + E) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          D * (finiteConditionedLog b) ^ 2 + D := by
  obtain ⟨C, hC, hRemoval⟩ :=
    fibreCapWordRemoval_fourPrecision_uniform A x
  let D : ℝ := C + E + 3
  have hD : 0 ≤ D := by
    dsimp only [D]
    linarith only [hC, hE]
  refine ⟨D, hD, ?_⟩
  intro e a b η hη hThreshold hAdvised
  let L : ℝ := finiteConditionedLog b
  have hL : 1 ≤ L := finiteConditionedLog_one_le b
  have hLsquare : L ≤ L ^ 2 := finiteConditionedLog_le_square b
  have hLsquareNonneg : 0 ≤ L ^ 2 := sq_nonneg L
  have hCoeffNonneg : 0 ≤ C + E := by linarith only [hC, hE]
  have hLscale :
      (C + E) * L ≤ (C + E) * L ^ 2 :=
    mul_le_mul_of_nonneg_left hLsquare hCoeffNonneg
  have hCoeff : 2 + C + E ≤ D := by
    dsimp only [D]
    linarith
  have hScaled :
      (2 + C + E) * L ^ 2 ≤ D * L ^ 2 :=
    mul_le_mul_of_nonneg_right hCoeff hLsquareNonneg
  have hConstant : C + E ≤ D := by
    dsimp only [D]
    linarith
  have hCap :
      (fibreConditionalComplexityNat A x e b a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A x e b a
          (advisedCapAdvice 2 (by norm_num) A x η b) : ℝ) +
        max 0
          ((precisionComplexityNat (euclideanPresentation 2) A x
            (dyadicRadius b) : ℝ) - η * (b : ℝ)) +
        C * L + C := by
    simpa only [L, finiteConditionedLog] using
      (hRemoval η hη e b a)
  have hDifference :
      (precisionComplexityNat (euclideanPresentation 2) A x
        (dyadicRadius b) : ℝ) - η * (b : ℝ) = 2 * L ^ 2 := by
    dsimp only [L]
    linarith only [hThreshold]
  have hExcess :
      max 0
        ((precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius b) : ℝ) - η * (b : ℝ)) = 2 * L ^ 2 := by
    rw [hDifference]
    exact max_eq_right (by nlinarith only [hLsquareNonneg])
  rw [hExcess] at hCap
  have hMain :
      (fibreConditionalComplexityNat A x e b a : ℝ) ≤
        (2 + C + E) * L ^ 2 + (C + E) := by
    nlinarith only [hCap, hAdvised, hLscale]
  dsimp only [L] at hMain hScaled
  linarith only [hMain, hScaled, hConstant]

end Kolmogorov.PointToSet
