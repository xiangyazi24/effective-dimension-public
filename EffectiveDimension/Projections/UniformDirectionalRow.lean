/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformSummation
import EffectiveDimension.Projections.UniformBootstrapPremises
import EffectiveDimension.Projections.UniformFibreRecenteredCoding
import EffectiveDimension.Projections.UniformNormalDecoder
import EffectiveDimension.Projections.DirectionInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-precision projection summation under partial direction randomness

Stull, Theorem 13, Section 3.3, requires a direction that is
incompressible relative to the oracle joining the source oracle
and the distinguished point through the partition scale.

The canonical summation and real-partition arithmetic are
independent of this incompressibility. The yellow and teal
finite-precision local inequalities must be established only
at those directions to which the theorem applies.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace Computability

noncomputable section

/-- A unit direction has the partial logarithmic randomness
required in Stull, Theorem 13, relative to the fixed join of
the base oracle and the point oracle, at every scale up to t.
The direction is not incorporated into the oracle. -/
noncomputable def StullDirectionRandom
    (A : Set ℕ) (x : PlanePoint) (C t : ℕ)
    (v : PlanePoint) : Prop :=
  ∀ u : ℕ, u ≤ t →
    (u : ℝ) -
      (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)

/-- Partial direction randomness is inherited by any smaller
precision cutoff. Stull, Theorem 13, Section 3.3. -/
theorem StullDirectionRandom.mono
    (A : Set ℕ) (x : PlanePoint) (C s t : ℕ)
    (v : PlanePoint) (hst : s ≤ t)
    (h : StullDirectionRandom A x C t v) :
    StullDirectionRandom A x C s v := by
  intro u hu
  exact h u (hu.trans hst)

/-- Every nonnegative cap rate has a uniform full-precision
budget for sufficiently large precision.
Stull, Lemmas 14--15, cap-profile estimate. -/
theorem stullDirection_cap_budget_uniform
    (A : Set ℕ) (x : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ (η : ℚ), 0 ≤ η →
        ∀ r : ℕ, N ≤ r →
          (advisedPrecisionComplexityNat 2 A x r
            (advisedCapAdvice 2 (by norm_num)
              A x (η : ℝ) r) : ℝ) ≤
            ((η : ℝ) + (θ : ℝ) / 2) * (r : ℝ) := by
  obtain ⟨D, _hD, hProfile⟩ :=
    advisedCapAdvice_profile_uniform 2 (by norm_num) A x
  have hθReal : (0 : ℝ) < (θ : ℝ) := by
    exact_mod_cast hθ
  obtain ⟨N, hN, hSmall⟩ :=
    fibreFirstHit_annular_error_threshold D (θ : ℝ) hθReal
  refine ⟨N, hN, ?_⟩
  intro η hη r hNr
  have hηReal : (0 : ℝ) ≤ (η : ℝ) := by
    exact_mod_cast hη
  have hProfileAt :
      |(advisedPrecisionComplexityNat 2 A x r
        (advisedCapAdvice 2 (by norm_num) A x (η : ℝ) r) : ℝ) -
        min ((η : ℝ) * (r : ℝ))
          (pinnedDistancePrecisionProfile A x r)| ≤
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
    simpa only [pinnedDistancePrecisionProfile]
      using (hProfile (η : ℝ) hηReal r).2 r le_rfl
  have hAbs := (abs_le.mp hProfileAt).2
  have hMin :=
    min_le_left ((η : ℝ) * (r : ℝ))
      (pinnedDistancePrecisionProfile A x r)
  have hSmallAt := hSmall r hNr
  rw [add_mul]
  linarith only [hAbs, hMin, hSmallAt]

/-- For random unit directions, the available fibre-local estimate
supplies both cap removal and the advised reconstruction estimate,
provided its exact-fibre competitor hypothesis holds. One coefficient
and threshold precede all directions and precision indices.
Stull, Theorem 13, equations (3.4)--(3.5). -/
theorem stullDirection_fibre_estimates_of_competitors
    (A : Set ℕ) (x : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ η : ℚ, 0 ≤ η →
          ∀ (a r C t : ℕ), 1 ≤ a → a ≤ r → N ≤ r →
            ∀ e : PlanePoint, ‖e‖ = 1 →
              StullDirectionRandom A x C t e →
              AdvisedFibreCompetitorCondition A x e η θ r a →
              ((fibreConditionalComplexityNat A x e r a : ℝ) ≤
                (advisedFibreConditionalComplexityNat A x e r a
                  (advisedCapAdvice 2 (by norm_num) A x (η : ℝ) r) : ℝ) +
                  max 0
                    ((precisionComplexityNat (euclideanPresentation 2) A x
                      (dyadicRadius r) : ℝ) -
                      (η : ℝ) * (r : ℝ)) +
                  D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
              ((advisedFibreConditionalComplexityNat A x e r a
                  (advisedCapAdvice 2 (by norm_num) A x (η : ℝ) r) : ℝ) ≤
                3 * (θ : ℝ) * (r : ℝ) +
                  fibreParameterComplexity A θ η +
                  D * Real.logb 2 ((r : ℝ) + 2) + D) := by
  obtain ⟨D, hD, N₀, hN₀, hFibre⟩ :=
    (advisedFibreLocalEstimatesUniform A x) θ hθ
  obtain ⟨N₁, hN₁, hCap⟩ :=
    stullDirection_cap_budget_uniform A x θ hθ
  refine ⟨D, hD, max N₀ N₁, ?_, ?_⟩
  · exact hN₀.trans (Nat.le_max_left _ _)
  · intro η hη a r C t ha har hr e he _ hCompetitor
    have hr₀ : N₀ ≤ r :=
      (Nat.le_max_left N₀ N₁).trans hr
    have hr₁ : N₁ ≤ r :=
      (Nat.le_max_right N₀ N₁).trans hr
    have hCapAt := hCap η hη r hr₁
    exact hFibre η hη a r ha har hr₀
      e he hCapAt hCompetitor

/-- The uniform normal-information inequality is valid on every
exact-fibre annulus, and therefore in particular for directions
satisfying the partial randomness hypothesis.
Lutz–Stull (2018), MFCS Lemma 9; Stull, Theorem 13. -/
theorem stullDirection_normal_information_uniform
    (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (C t : ℕ) (e : PlanePoint), ‖e‖ = 1 →
        StullDirectionRandom A x C t e →
        ∀ (σ : BitString) (r k : ℕ),
          1 ≤ k → k + 3 ≤ r →
          ∀ w : PlanePoint,
            projectionScalar e w = projectionScalar e x →
            dyadicRadius k ≤ dist x w →
            dist x w < dyadicRadius (k - 1) →
            (advisedPrecisionComplexityNat 2 A x k σ : ℝ) +
              (advisedConditionalPrecisionComplexityNat
                2 2 (by decide) (by decide)
                A e x (r - k) r σ : ℝ) -
              D * Real.logb 2 ((r : ℝ) + 2) - D ≤
            (advisedPrecisionComplexityNat 2 A w r σ : ℝ) := by
  obtain ⟨D, hD, hRow⟩ := planar_normal_row_uniform A x
  refine ⟨D, hD, ?_⟩
  intro C t e he _ σ r k hk hkr w hproj hlow hhigh
  exact hRow e he σ r k hk hkr w hproj hlow hhigh

/-- The uniform yellow canonical-grid inequality for directions
random through the partition length. This is the yellow finite-
precision obligation of Stull, Lemma 14, with its constant before
all directions, scales, partitions and output codes. -/
def StullDirectionalYellowLocal
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ) (θ : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧
    ∃ N : ℕ,
      ∀ (r t : ℕ) (v : PlanePoint)
        (P : StullPrecisionPartition r t M)
        (bad : ℕ → Bool),
        N ≤ r → ‖v‖ = 1 →
        t ≤ r → r ≤ C * t →
        StullDirectionRandom A x C t v →
        ∀ i : ℕ, i < P.pieces → bad i = true →
          PinnedDistanceYellowInterval
            (pinnedDistancePrecisionProfile A x)
            (P.endpoint i) (P.endpoint (i + 1)) →
          stullProjectionCanonicalLocalInformation A x v
            (P.endpoint (i + 1)) (P.endpoint i) ≤
            (conditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) A x x
              (P.endpoint (i + 1)) (P.endpoint i) : ℝ) -
            ((P.endpoint (i + 1) : ℝ) - (P.endpoint i : ℝ)) +
            7 * θ * (r : ℝ) +
            d * Real.logb 2 ((r : ℝ) + 2) + d

/-- The uniform teal canonical-grid inequality for directions
random through the partition length. This is the teal finite-
precision obligation of Stull, Lemma 15, including the green
intervals treated as teal in Lemma 17. -/
def StullDirectionalTealLocal
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ) (θ : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧
    ∃ N : ℕ,
      ∀ (r t : ℕ) (v : PlanePoint)
        (P : StullPrecisionPartition r t M)
        (bad : ℕ → Bool),
        N ≤ r → ‖v‖ = 1 →
        t ≤ r → r ≤ C * t →
        StullDirectionRandom A x C t v →
        ∀ i : ℕ, i < P.pieces → bad i = false →
          PinnedDistanceTealInterval
            (pinnedDistancePrecisionProfile A x)
            (P.endpoint i) (P.endpoint (i + 1)) →
          stullProjectionCanonicalLocalInformation A x v
            (P.endpoint (i + 1)) (P.endpoint i) ≤
            7 * θ * (r : ℝ) +
              d * Real.logb 2 ((r : ℝ) + 2) + d

/-- Once the yellow and teal finite-condition inequalities are
proved, they combine into one canonical local row with one
coefficient and threshold before the random unit direction.
Stull, Lemmas 14--17 and Theorem 13, equation (3.1). -/
theorem stullProjection_canonicalLocalRow_random
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ)
    (θ : ℝ) (_ : 0 < θ)
    (hYellow : StullDirectionalYellowLocal A x M C θ)
    (hTeal : StullDirectionalTealLocal A x M C θ) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∃ N : ℕ,
        ∀ (r t : ℕ) (v : PlanePoint)
          (P : StullPrecisionPartition r t M)
          (bad : ℕ → Bool),
          N ≤ r → ‖v‖ = 1 →
          t ≤ r → r ≤ C * t →
          StullDirectionRandom A x C t v →
          (∀ i : ℕ, i < P.pieces →
            (bad i = true →
              PinnedDistanceYellowInterval
                (pinnedDistancePrecisionProfile A x)
                (P.endpoint i) (P.endpoint (i + 1))) ∧
            (bad i = false →
              PinnedDistanceTealInterval
                (pinnedDistancePrecisionProfile A x)
                (P.endpoint i) (P.endpoint (i + 1)))) →
          ∀ i : ℕ, i < P.pieces →
            stullProjectionCanonicalLocalInformation A x v
              (P.endpoint (i + 1)) (P.endpoint i) ≤
            stullProjectionBadContribution A x P bad i +
              7 * θ * (r : ℝ) +
              d * Real.logb 2 ((r : ℝ) + 2) + d := by
  obtain ⟨dY, hdY, NY, hY⟩ := hYellow
  obtain ⟨dT, hdT, NT, hT⟩ := hTeal
  let d : ℝ := dY + dT
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith only [hdY, hdT]
  refine ⟨d, hd, max NY NT, ?_⟩
  intro r t v P bad hr hv htr hCr hRandom hColors i hi
  have hrY : NY ≤ r := (Nat.le_max_left NY NT).trans hr
  have hrT : NT ≤ r := (Nat.le_max_right NY NT).trans hr
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr0]
  cases hbad : bad i with
  | true =>
      have hYellowAt := (hColors i hi).1 hbad
      have hBound := hY r t v P bad hrY hv htr hCr hRandom
        i hi hbad hYellowAt
      have hError :
          dY * Real.logb 2 ((r : ℝ) + 2) + dY ≤
            d * Real.logb 2 ((r : ℝ) + 2) + d := by
        have hTail :
            0 ≤ dT * Real.logb 2 ((r : ℝ) + 2) + dT :=
          add_nonneg (mul_nonneg hdT hLog) hdT
        dsimp only [d]
        linarith only [hTail]
      simp only [stullProjectionBadContribution, hbad, ite_true]
      linarith only [hBound, hError]
  | false =>
      have hTealAt := (hColors i hi).2 hbad
      have hBound := hT r t v P bad hrT hv htr hCr hRandom
        i hi hbad hTealAt
      have hError :
          dT * Real.logb 2 ((r : ℝ) + 2) + dT ≤
            d * Real.logb 2 ((r : ℝ) + 2) + d := by
        have hTail :
            0 ≤ dY * Real.logb 2 ((r : ℝ) + 2) + dY :=
          add_nonneg (mul_nonneg hdY hLog) hdY
        dsimp only [d]
        linarith only [hTail]
      simp only [stullProjectionBadContribution, hbad, Bool.false_eq_true, ite_false]
      linarith only [hBound, hError]

/-- The summation over at most M intervals uses the local
yellow/teal row only for unit directions satisfying the
partial randomness hypothesis at the same cutoff t.
The summation constant is selected before every direction.
Stull, Lemma 17 and Theorem 13, equation (3.1). -/
theorem stullProjectionUniformSummation_random
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ)
    (θ : ℝ) (hθ : 0 < θ)
    (hLocal :
      ∃ d : ℝ, 0 ≤ d ∧
        ∃ N : ℕ,
          ∀ (r t : ℕ) (v : PlanePoint)
            (P : StullPrecisionPartition r t M)
            (bad : ℕ → Bool),
            N ≤ r →
            ‖v‖ = 1 →
            t ≤ r → r ≤ C * t →
            StullDirectionRandom A x C t v →
            (∀ i : ℕ, i < P.pieces →
              (bad i = true →
                PinnedDistanceYellowInterval
                  (pinnedDistancePrecisionProfile A x)
                  (P.endpoint i) (P.endpoint (i + 1))) ∧
              (bad i = false →
                PinnedDistanceTealInterval
                  (pinnedDistancePrecisionProfile A x)
                  (P.endpoint i) (P.endpoint (i + 1)))) →
            ∀ i : ℕ, i < P.pieces →
              stullProjectionCanonicalLocalInformation A x v
                (P.endpoint (i + 1)) (P.endpoint i) ≤
              stullProjectionBadContribution A x P bad i +
                7 * θ * (r : ℝ) +
                d * Real.logb 2 ((r : ℝ) + 2) + d) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∃ N : ℕ,
        ∀ (r t : ℕ) (v : PlanePoint)
          (P : StullPrecisionPartition r t M)
          (bad : ℕ → Bool),
          N ≤ r →
          ‖v‖ = 1 →
          t ≤ r → r ≤ C * t →
          StullDirectionRandom A x C t v →
          (∀ i : ℕ, i < P.pieces →
            (bad i = true →
              PinnedDistanceYellowInterval
                (pinnedDistancePrecisionProfile A x)
                (P.endpoint i) (P.endpoint (i + 1))) ∧
            (bad i = false →
              PinnedDistanceTealInterval
                (pinnedDistancePrecisionProfile A x)
                (P.endpoint i) (P.endpoint (i + 1)))) →
          stullProjectionConditionalInformation A x v r ≤
            (∑ i ∈ Finset.range P.pieces,
              stullProjectionBadContribution A x P bad i) +
            7 * (M : ℝ) * θ * (r : ℝ) +
            c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨d, hd, N, hLocalBound⟩ := hLocal
  obtain ⟨cChain, hcChain, hChain⟩ :=
    oracle_conditional_prefix_partition_le A
  obtain ⟨cCoarse, hCoarse⟩ :=
    stullProjectionLocalGrid_conditionCoarsening A
  obtain ⟨cGrid, hGrid⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv
      2 3 (by decide) (by decide) A
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let B : ℝ :=
    (oraclePrefixComplexityNat A
      (stullProjectionOutputCode x 0) ([] : BitString) : ℝ) +
      (cIgnore : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  let c : ℝ :=
    8 + (M : ℝ) * (d + 4) + |B + cGrid| +
      (M : ℝ) * (d + |cCoarse| + cChain) + 1
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, N, ?_⟩
  intro r t v P bad hNr hv htr hCr hRandom hColors
  have hLog :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have harg : (1 : ℝ) ≤ (r : ℝ) + 2 := by
      linarith only [hr]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2) harg
  have hCount : (P.pieces : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast P.count_le
  have hMainGrid :
      stullProjectionConditionalInformation A x v r ≤
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x r)
          (stullProjectionConditionCode x v r) : ℝ) +
        8 * Real.logb 2 ((r : ℝ) + 2) + cGrid := by
    simpa only [stullProjectionConditionalInformation,
      stullProjectionOutputCode, stullProjectionConditionCode] using
      (hGrid x (stullProjectionConditionPoint x v) r).1
  have hStart :
      (oraclePrefixComplexityNat A
        (stullProjectionOutputCode x 0)
        (stullProjectionConditionCode x v r) : ℝ) ≤ B := by
    have hNat := hIgnore (stullProjectionOutputCode x 0)
      (stullProjectionConditionCode x v r)
    have hReal :
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x 0)
          (stullProjectionConditionCode x v r) : ℝ) ≤
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x 0) ([] : BitString) : ℝ) +
          (cIgnore : ℝ) := by
      exact_mod_cast hNat
    exact hReal
  have hPrefix :
      (oraclePrefixComplexityNat A
        (stullProjectionOutputCode x r)
        (stullProjectionConditionCode x v r) : ℝ) ≤
      (oraclePrefixComplexityNat A
        (stullProjectionOutputCode x 0)
        (stullProjectionConditionCode x v r) : ℝ) +
      (∑ i ∈ Finset.range P.pieces,
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x (P.endpoint (i + 1)))
          (pairCode (stullProjectionConditionCode x v r)
            (stullProjectionOutputCode x (P.endpoint i))) : ℝ)) +
      (P.pieces : ℝ) * cChain := by
    have h := hChain (stullProjectionConditionCode x v r)
      (fun i => stullProjectionOutputCode x (P.endpoint i))
      P.pieces
    simpa only [P.left, P.right] using h
  let E : ℝ :=
    7 * θ * (r : ℝ) +
      (d + 4) * Real.logb 2 ((r : ℝ) + 2) +
      d + |cCoarse|
  have hEach (i : ℕ) (hi : i < P.pieces) :
      (oraclePrefixComplexityNat A
        (stullProjectionOutputCode x (P.endpoint (i + 1)))
        (pairCode (stullProjectionConditionCode x v r)
          (stullProjectionOutputCode x (P.endpoint i))) : ℝ) ≤
        stullProjectionBadContribution A x P bad i + E := by
    have hUpper : P.endpoint (i + 1) ≤ r :=
      P.upper (i + 1) (by omega)
    have hCoarseAt := hCoarse x v r
      (P.endpoint i) (P.endpoint (i + 1)) hUpper
    have hLocalAt :=
      hLocalBound r t v P bad hNr hv htr hCr hRandom hColors i hi
    dsimp only [stullProjectionCanonicalLocalInformation] at hCoarseAt
    dsimp only [stullProjectionCanonicalLocalInformation] at hLocalAt
    dsimp only [E]
    rw [add_mul]
    linarith only [hCoarseAt, hLocalAt, le_abs_self cCoarse]
  have hSum :
      (∑ i ∈ Finset.range P.pieces,
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x (P.endpoint (i + 1)))
          (pairCode (stullProjectionConditionCode x v r)
            (stullProjectionOutputCode x (P.endpoint i))) : ℝ)) ≤
      (∑ i ∈ Finset.range P.pieces,
        stullProjectionBadContribution A x P bad i) +
        (P.pieces : ℝ) * E := by
    calc
      (∑ i ∈ Finset.range P.pieces,
        (oraclePrefixComplexityNat A
          (stullProjectionOutputCode x (P.endpoint (i + 1)))
          (pairCode (stullProjectionConditionCode x v r)
            (stullProjectionOutputCode x (P.endpoint i))) : ℝ)) ≤
        (∑ i ∈ Finset.range P.pieces,
          (stullProjectionBadContribution A x P bad i + E)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact hEach i (Finset.mem_range.mp hi)
      _ =
        (∑ i ∈ Finset.range P.pieces,
          stullProjectionBadContribution A x P bad i) +
          (P.pieces : ℝ) * E := by
            simp [Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
  have hRaw :
      stullProjectionConditionalInformation A x v r ≤
        (∑ i ∈ Finset.range P.pieces,
          stullProjectionBadContribution A x P bad i) +
        (P.pieces : ℝ) * (7 * θ * (r : ℝ)) +
        (8 + (P.pieces : ℝ) * (d + 4)) *
          Real.logb 2 ((r : ℝ) + 2) +
        (B + cGrid +
          (P.pieces : ℝ) * (d + |cCoarse| + cChain)) := by
    calc
      stullProjectionConditionalInformation A x v r ≤
          (oraclePrefixComplexityNat A
            (stullProjectionOutputCode x r)
            (stullProjectionConditionCode x v r) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + cGrid :=
        hMainGrid
      _ ≤
          (oraclePrefixComplexityNat A
            (stullProjectionOutputCode x 0)
            (stullProjectionConditionCode x v r) : ℝ) +
          (∑ i ∈ Finset.range P.pieces,
            (oraclePrefixComplexityNat A
              (stullProjectionOutputCode x (P.endpoint (i + 1)))
              (pairCode (stullProjectionConditionCode x v r)
                (stullProjectionOutputCode x (P.endpoint i))) : ℝ)) +
          (P.pieces : ℝ) * cChain +
          8 * Real.logb 2 ((r : ℝ) + 2) + cGrid := by
            linarith only [hPrefix]
      _ ≤
          B +
          (∑ i ∈ Finset.range P.pieces,
            stullProjectionBadContribution A x P bad i) +
          (P.pieces : ℝ) * E +
          (P.pieces : ℝ) * cChain +
          8 * Real.logb 2 ((r : ℝ) + 2) + cGrid := by
            linarith only [hStart, hSum]
      _ =
          (∑ i ∈ Finset.range P.pieces,
            stullProjectionBadContribution A x P bad i) +
          (P.pieces : ℝ) * (7 * θ * (r : ℝ)) +
          (8 + (P.pieces : ℝ) * (d + 4)) *
            Real.logb 2 ((r : ℝ) + 2) +
          (B + cGrid +
            (P.pieces : ℝ) * (d + |cCoarse| + cChain)) := by
            dsimp [E]
            ring
  have hThetaNonneg : 0 ≤ 7 * θ * (r : ℝ) := by
    positivity
  have hThetaScale :
      (P.pieces : ℝ) * (7 * θ * (r : ℝ)) ≤
        (M : ℝ) * (7 * θ * (r : ℝ)) :=
    mul_le_mul_of_nonneg_right hCount hThetaNonneg
  have hCoeffScale :
      (P.pieces : ℝ) * (d + 4) ≤
        (M : ℝ) * (d + 4) :=
    mul_le_mul_of_nonneg_right hCount (by positivity)
  have hConstScale :
      (P.pieces : ℝ) * (d + |cCoarse| + cChain) ≤
        (M : ℝ) * (d + |cCoarse| + cChain) :=
    mul_le_mul_of_nonneg_right hCount (by positivity)
  have hCoeffNonneg :
      0 ≤ (M : ℝ) * (d + |cCoarse| + cChain) := by
    positivity
  have hConstNonneg :
      0 ≤ (M : ℝ) * (d + 4) := by
    positivity
  have hCoefficient :
      8 + (P.pieces : ℝ) * (d + 4) ≤ c := by
    dsimp only [c]
    linarith only [hCoeffScale, hCoeffNonneg,
      abs_nonneg (B + cGrid)]
  have hConstant :
      B + cGrid +
        (P.pieces : ℝ) * (d + |cCoarse| + cChain) ≤ c := by
    dsimp only [c]
    linarith only [hConstScale, hConstNonneg,
      le_abs_self (B + cGrid)]
  have hCoefficientLog :=
    mul_le_mul_of_nonneg_right hCoefficient hLog
  have hTotal :
      stullProjectionConditionalInformation A x v r ≤
        (∑ i ∈ Finset.range P.pieces,
          stullProjectionBadContribution A x P bad i) +
        (M : ℝ) * (7 * θ * (r : ℝ)) +
        c * Real.logb 2 ((r : ℝ) + 2) + c := by
    linarith only [hRaw, hThetaScale, hCoefficientLog, hConstant]
  convert hTotal using 1; ring

/-- The summation bound on a color-assigned partition is
restricted to random unit directions, without strengthening
the hypothesis to all unit directions.
Stull, Lemma 17 and Theorem 13, equation (3.1). -/
theorem stullBootstrap_chain_of_summation_random
    (A : Set ℕ) (x : PlanePoint) (M C : ℕ)
    (θ : ℝ) (hθ : 0 < θ)
    (hLocal :
      ∃ d : ℝ, 0 ≤ d ∧
        ∃ N : ℕ,
          ∀ (r t : ℕ) (v : PlanePoint)
            (P : StullPrecisionPartition r t M)
            (bad : ℕ → Bool),
            N ≤ r →
            ‖v‖ = 1 →
            t ≤ r → r ≤ C * t →
            StullDirectionRandom A x C t v →
            (∀ i : ℕ, i < P.pieces →
              (bad i = true →
                PinnedDistanceYellowInterval
                  (pinnedDistancePrecisionProfile A x)
                  (P.endpoint i) (P.endpoint (i + 1))) ∧
              (bad i = false →
                PinnedDistanceTealInterval
                  (pinnedDistancePrecisionProfile A x)
                  (P.endpoint i) (P.endpoint (i + 1)))) →
            ∀ i : ℕ, i < P.pieces →
              stullProjectionCanonicalLocalInformation A x v
                (P.endpoint (i + 1)) (P.endpoint i) ≤
              stullProjectionBadContribution A x P bad i +
                7 * θ * (r : ℝ) +
                d * Real.logb 2 ((r : ℝ) + 2) + d) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∃ N : ℕ,
        ∀ (r t : ℕ) (P : StullPrecisionPartition r t M)
          (colors : ℕ → StullBootstrapColor),
          N ≤ r →
          t ≤ r → r ≤ C * t →
          StullPrecisionIntervalColors A x P colors →
          ∀ e : PlanePoint, ‖e‖ = 1 →
            StullDirectionRandom A x C t e →
            stullProjectionConditionalInformation A x e r ≤
              (∑ i ∈ Finset.range P.pieces,
                stullProjectionBadContribution A x P
                  (stullPrecisionBadTag colors) i) +
              (7 * (M : ℝ) * θ * (r : ℝ) +
                c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c, hc, N, hSummation⟩ :=
    stullProjectionUniformSummation_random A x M C θ hθ hLocal
  refine ⟨c, hc, N, ?_⟩
  intro r t P colors hr htr hCr hcolors e he hRandom
  have hTags :=
    StullPrecisionIntervalColors.badTag_admissible
      A x P colors hcolors
  have hChain :=
    hSummation r t e P (stullPrecisionBadTag colors)
      hr he htr hCr hRandom hTags
  convert hChain using 1; ring

/-- The bootstrap local-row record is constructed for a direction
satisfying partial randomness rather than requiring a chain bound
for all unit directions. Stull, Theorem 13, equations (3.1)--(3.3). -/
noncomputable def stullBootstrapRows_of_directional_chain
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (hcolors : StullPrecisionIntervalColors A x P colors)
    (η κ γ χ : ℝ) (hγ : 0 ≤ γ)
    (hChain :
      ∀ e : PlanePoint, ‖e‖ = 1 →
        StullDirectionRandom A x C t e →
        stullProjectionConditionalInformation A x e r ≤
          (∑ i ∈ Finset.range P.pieces,
            stullProjectionBadContribution A x P
              (stullPrecisionBadTag colors) i) + χ)
    (hSelf :
      ∀ i : ℕ, i < P.pieces →
        stullProjectionBadContribution A x P
          (stullPrecisionBadTag colors) i ≤
          (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).badContribution i + η)
    (hGrowth :
      ∀ i : ℕ, i < P.pieces →
        (P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).increment i ≤
          2 * (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).length i + κ)
    (e : PlanePoint) (he : ‖e‖ = 1)
    (hRandom : StullDirectionRandom A x C t e) :
    StullBootstrapRows
      (P.toBootstrap (stullPrecisionAffineProfile A x) colors)
      (stullProjectionConditionalInformation A x e r)
      η κ γ χ := by
  let B := P.toBootstrap (stullPrecisionAffineProfile A x) colors
  refine {
    cost := fun i => B.badContribution i + η
    chain := ?_
    yellow := ?_
    teal := ?_
    green := ?_
    growth := ?_
    green_increment := ?_
  }
  · have hSum :
        (∑ i ∈ Finset.range P.pieces,
          stullProjectionBadContribution A x P
            (stullPrecisionBadTag colors) i) ≤
        (∑ i ∈ Finset.range P.pieces,
          (B.badContribution i + η)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hSelf i (Finset.mem_range.mp hi)
    change stullProjectionConditionalInformation A x e r ≤
      (∑ i ∈ Finset.range P.pieces,
        (B.badContribution i + η)) + χ
    exact (hChain e he hRandom).trans (add_le_add hSum le_rfl)
  · intro i hi hc
    change (if B.color i = .yellow then
      B.increment i - B.length i else 0) + η ≤
      B.increment i - B.length i + η
    rw [ite_eq_left hc]
  · intro i hi hc
    change (if B.color i = .yellow then
      B.increment i - B.length i else 0) + η ≤ η
    rw [hc]
    simp
  · intro i hi hc
    change (if B.color i = .yellow then
      B.increment i - B.length i else 0) + η ≤ η
    rw [hc]
    simp
  · intro i hi
    change B.increment i ≤ 2 * B.length i + κ
    exact hGrowth i hi
  · intro i hi hc
    have hi' : i < P.pieces := by
      simpa only [B, StullPrecisionPartition.toBootstrap] using hi
    have hc' : colors i = .green := by
      simpa only [B, StullPrecisionPartition.toBootstrap] using hc
    have heq :=
      StullPrecisionPartition.toBootstrap_green_increment_eq_length
        A x P colors hcolors i hi' hc'
    change |B.increment i - B.length i| ≤ γ
    rw [heq]
    simp only [B, sub_self, abs_zero]
    exact hγ

end

end Kolmogorov.PointToSet
