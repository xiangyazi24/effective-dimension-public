/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Projections.DirectionInformation
import EffectiveDimension.Projections.LineSupported
import EffectiveDimension.Projections.NormalRecovery
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

/-- The direction-uniform, finite-precision projection estimate in
Stull, "Pinned Distance Sets Using Effective Dimension", Theorem 13.
The threshold is chosen before the direction and both precisions.
The restriction t ≤ r excludes the false unbounded-cutoff reading
of the printed statement. -/
noncomputable def StullProjectionUniform
    (A : Set ℕ) (x : PlanePoint) : Prop :=
  (1 : ℝ≥0∞) <
    (staticPointDimensions (euclideanPresentation 2) A x).1 →
  ∀ (δ : ℚ) (C : ℕ), 0 < δ → 0 < C →
    ∃ N : ℕ,
      ∀ (r t : ℕ) (v : PlanePoint),
        N ≤ r →
        t ≤ r →
        r ≤ C * t →
        ‖v‖ = 1 →
        (∀ u : ℕ, u ≤ t →
          (u : ℝ) -
            (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
              (precisionComplexityNat
                (euclideanPresentation 2)
                (oracleJoin A (pointOracle x)) v
                (dyadicRadius u) : ℝ)) →
        (conditionalPrecisionComplexityNat
          2 3 (by decide) (by decide) A x
          (euclideanAppend
            (euclideanOne (projectionScalar v x)) v)
          r r : ℝ) ≤
          (precisionComplexityNat
            (euclideanPresentation 2) A x
            (dyadicRadius r) : ℝ) -
            ((r : ℝ) + (t : ℝ)) / 2 +
              (δ : ℝ) * (r : ℝ)

/-- The C2 lower bound remains valid, up to a logarithmic loss, after
the computable quarter-turn of the radial direction. This is the
finite-precision direction change needed to apply Stull's
Theorem 13; it does not give access to the direction's point oracle.
Stull, Lemma 31, using Lutz–Stull (2018), Lemma 9. -/
def PinnedRadialQuarterTurnRandomness
    (A : Set ℕ) (x y : PlanePoint) : Prop :=
  PinnedConditionC2 A x y →
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ u : ℕ,
        (u : ℝ) -
            (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
          (precisionComplexityNat
            (euclideanPresentation 2)
            (oracleJoin A (pointOracle x))
            (planarRotation (pinnedRadialDirection x y))
            (dyadicRadius u) : ℝ)

/-- A finite condition formed from the witness point and radial
direction can be changed to the scalar-projection and perpendicular
direction condition at logarithmic precision cost. This is the
finite computable condition-map estimate in Stull, Lemma 31. -/
def PinnedLemma31ProjectionConditionMap
    (A : Set ℕ) (x y : PlanePoint) : Prop :=
  projectionScalar (planarRotation (pinnedRadialDirection x y)) x =
      projectionScalar (planarRotation (pinnedRadialDirection x y)) y →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℕ,
        (conditionalPrecisionComplexityNat
          2 4 (by decide) (by decide) A x
          (euclideanAppend y (pinnedRadialDirection x y))
          r r : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 3 (by decide) (by decide) A x
          (euclideanAppend
            (euclideanOne
              (projectionScalar
                (planarRotation (pinnedRadialDirection x y)) x))
            (planarRotation (pinnedRadialDirection x y)))
          r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C

/-- The finite max-min conditional chain inequality needed to add
the radial direction to the condition while retaining the witness
point as output. This is a finite-condition chain rule, not a
chain rule with the exact direction oracle. Stull, Lemma 31,
equations (32) and (37). -/
def PinnedLemma31FiniteConditionalChain
    (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℕ,
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y r r : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (pinnedRadialDirection x y) y r r : ℝ) +
        (conditionalPrecisionComplexityNat
          2 4 (by decide) (by decide) A x
          (euclideanAppend y (pinnedRadialDirection x y))
          r r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C

/-- A unit planar direction has at most one bit per precision,
up to logarithmic overhead, independently of the oracle. This is
the upper estimate needed for the upper half of C5. Stull,
Lemma 31, final finite-symmetry step. -/
def PinnedUnitCirclePrecisionBound
    (A : Set ℕ) (e : PlanePoint) : Prop :=
  ‖e‖ = 1 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℕ,
        (precisionComplexityNat
          (euclideanPresentation 2) A e
          (dyadicRadius r) : ℝ) ≤
          (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C

/-- Logarithmic errors are eventually smaller than any prescribed
positive linear error. This is the elementary asymptotic estimate
used to turn the finite inequalities into the eventual quantifiers
of Stull's condition C5. -/
def PinnedLemma31LogAbsorption : Prop :=
  ∀ (a b ε : ℝ), 0 ≤ a → 0 ≤ b → 0 < ε →
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      a * Real.logb 2 ((r : ℝ) + 2) + b ≤ ε * (r : ℝ)

/-- Under Stull's uniform projection estimate and the explicitly
stated finite-condition estimates, C1, C2 and C4 imply C5.
The only point oracle used in the proof is pointOracle x, in the
existing relativized finite-precision symmetry lemma; the radial
direction is always a finite condition. Stull, Lemma 31,
equations (53)–(56). -/
theorem pinned_condition_C5_of_C1_C2_C4
    (A : Set ℕ) (x y : PlanePoint)
    (hT13 : StullProjectionUniform A x)
    (h1 : PinnedConditionC1 A x)
    (h2 : PinnedConditionC2 A x y)
    (h4 : PinnedConditionC4 A x y)
    (hxy : x ≠ y)
    (hquarter : PinnedRadialQuarterTurnRandomness A x y)
    (hcondition : PinnedLemma31ProjectionConditionMap A x y)
    (hchain : PinnedLemma31FiniteConditionalChain A x y)
    (hunit : PinnedUnitCirclePrecisionBound A
      (pinnedRadialDirection x y))
    (hlog : PinnedLemma31LogAbsorption) :
    PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  let e : PlanePoint := pinnedRadialDirection x y
  let v : PlanePoint := planarRotation e
  have heUnit : ‖e‖ = 1 := pinnedRadialDirection_unit x y hxy
  have hvUnit : ‖v‖ = 1 := by
    dsimp [v]
    rw [planarRotation_norm]
    exact heUnit
  have hnonzero : ‖y - x‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact sub_ne_zero.mpr hxy.symm
  have hdist : dist x y = ‖y - x‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  have hradial : y - x = dist x y • e := by
    rw [hdist]
    dsimp [e, pinnedRadialDirection]
    rw [smul_smul, mul_inv_cancel₀ hnonzero, one_smul]
  have hve : inner ℝ v e = 0 := by
    dsimp [v]
    rw [real_inner_comm]
    exact planarRotation_inner_self e
  have hinner : inner ℝ v (y - x) = 0 := by
    rw [hradial, real_inner_smul_right, hve]
    simp
  have hinner' : inner ℝ v (x - y) = 0 := by
    have hneg : x - y = -(y - x) := by abel
    rw [hneg, inner_neg_right, hinner]
    simp
  have hprojection :
      projectionScalar v x = projectionScalar v y := by
    unfold projectionScalar
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact hinner'
  rcases hquarter h2 with ⟨C, hC, hVrandom⟩
  rcases hcondition hprojection with ⟨M, hM, hMap⟩
  rcases hchain with ⟨H, hH, hChain⟩
  rcases h4 with ⟨C4, hC4, R4, h4⟩
  rcases hunit heUnit with ⟨U, hU, hUnit⟩
  obtain ⟨D, hD, hSym⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_symmetry
      A (oracleJoin A (pointOracle x))
      (oracle_joins A (pointOracle x))
      x y
      (oracle_joins_right A (pointOracle x))
  obtain ⟨cCond, hCond⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat
      2 2 (by decide) (by decide) A
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ :=
    exists_rat_btwn (show (0 : ℝ) < ε / 4 by linarith)
  have hδq : (0 : ℚ) < δ := by
    exact_mod_cast hδ0
  have hCpos : 0 < C := by omega
  obtain ⟨N, hProjection⟩ := hT13 h1 δ C hδq hCpos
  obtain ⟨Rlower, hRlower⟩ :=
    hlog (D + C4 + M + H) (D + C4 + M + H) (ε / 2)
      (by positivity) (by positivity) (by linarith)
  obtain ⟨Rupper, hRupper⟩ :=
    hlog U (U + (cCond : ℝ)) ε hU
      (by positivity) hε
  let R := max N (max R4 (max Rlower Rupper))
  refine ⟨R, ?_⟩
  intro r hr
  have hNR : N ≤ R := by
    dsimp [R]
    exact le_max_left _ _
  have hR4R : R4 ≤ R := by
    dsimp [R]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hRlowerR : Rlower ≤ R := by
    dsimp [R]
    exact (le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hRupperR : Rupper ≤ R := by
    dsimp [R]
    exact (le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hrN : N ≤ r := hNR.trans hr
  have hr4 : R4 ≤ r := hR4R.trans hr
  have hrLower : Rlower ≤ r := hRlowerR.trans hr
  have hrUpper : Rupper ≤ r := hRupperR.trans hr
  have hCr : r ≤ C * r := by
    have hOne : 1 ≤ C := by omega
    simpa using Nat.mul_le_mul_right r hOne
  have hVrandom' :
      ∀ u : ℕ,
        (u : ℝ) -
            (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
          (precisionComplexityNat
            (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) v
            (dyadicRadius u) : ℝ) := by
    intro u
    simpa [e, v] using hVrandom u
  have hProjectionAtR := hProjection r r v hrN le_rfl hCr hvUnit
    (by
      intro u hu
      exact hVrandom' u)
  have hProjectionBound :
      (conditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) A x
        (euclideanAppend (euclideanOne (projectionScalar v x)) v)
        r r : ℝ) ≤
      (precisionComplexityNat
        (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) -
        (r : ℝ) + (δ : ℝ) * (r : ℝ) := by
    have hhalf : ((r : ℝ) + (r : ℝ)) / 2 = (r : ℝ) := by ring
    rw [hhalf] at hProjectionAtR
    exact hProjectionAtR
  have hSymR := hSym r r le_rfl
  have h4R := h4 r hr4
  have hXGivenY :
      (precisionComplexityNat
        (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y r r : ℝ) +
        (D + C4) * Real.logb 2 ((r : ℝ) + 2) + D + C4 := by
    linarith
  have hMapR :
      (conditionalPrecisionComplexityNat
        2 4 (by decide) (by decide) A x
        (euclideanAppend y e) r r : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) A x
        (euclideanAppend
          (euclideanOne (projectionScalar v x)) v)
        r r : ℝ) +
        M * Real.logb 2 ((r : ℝ) + 2) + M := by
    simpa [e, v] using hMap r
  have hChainR :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y r r : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A e y r r : ℝ) +
      (conditionalPrecisionComplexityNat
        2 4 (by decide) (by decide) A x
        (euclideanAppend y e) r r : ℝ) +
        H * Real.logb 2 ((r : ℝ) + 2) + H := by
    simpa [e] using hChain r
  have hlogsplit :
      (D + C4 + M + H) * Real.logb 2 ((r : ℝ) + 2) =
        (D + C4) * Real.logb 2 ((r : ℝ) + 2) +
          M * Real.logb 2 ((r : ℝ) + 2) +
          H * Real.logb 2 ((r : ℝ) + 2) := by ring
  have hLowerBound :
      (r : ℝ) - (δ : ℝ) * (r : ℝ) -
          (D + C4 + M + H) * Real.logb 2 ((r : ℝ) + 2) -
          (D + C4 + M + H) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A e y r r : ℝ) := by
    rw [hlogsplit]
    linarith [hXGivenY, hMapR, hChainR, hProjectionBound]
  have hdeltaR :
      (δ : ℝ) * (r : ℝ) ≤ (ε / 4) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt hδε) (Nat.cast_nonneg r)
  have hAbsLower :
      (δ : ℝ) * (r : ℝ) +
          (D + C4 + M + H) * Real.logb 2 ((r : ℝ) + 2) +
          (D + C4 + M + H) ≤ ε * (r : ℝ) := by
    have hlog := hRlower r hrLower
    nlinarith
  have hAbsUpper :
      U * Real.logb 2 ((r : ℝ) + 2) + U + (cCond : ℝ) ≤
        ε * (r : ℝ) := by
    have hlog := hRupper r hrUpper
    linarith
  have hCondReal :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A e y r r : ℝ) ≤
      (precisionComplexityNat
        (euclideanPresentation 2) A e (dyadicRadius r) : ℝ) +
        (cCond : ℝ) := by
    exact_mod_cast hCond e y r
  have hUpperBound :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A e y r r : ℝ) ≤
        (r : ℝ) + U * Real.logb 2 ((r : ℝ) + 2) + U + (cCond : ℝ) := by
    have hunitr := hUnit r
    linarith
  have hLower :
      (1 - ε) * (r : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A e y r r : ℝ) := by
    linarith [hLowerBound, hAbsLower]
  have hUpper :
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A e y r r : ℝ) ≤
        (1 + ε) * (r : ℝ) := by
    linarith [hUpperBound, hAbsUpper]
  have hAbsolute :
      |(conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A e y r r : ℝ) -
        (r : ℝ)| ≤ ε * (r : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  simpa [e] using hAbsolute

end Kolmogorov.PointToSet
