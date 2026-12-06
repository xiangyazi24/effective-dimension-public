/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryScheduleRank
import EffectiveDimension.Products.InterleavedBinaryComplexity
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Products.ComplementaryStringChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic precision comparison for complementary histories

N. Lutz, Section 6, Lemma 12. The global Kraft information bound
and an ordinary description bound with the visible-bit budget give
the logarithmic word comparison. The point comparison has only
logarithmic additional costs. The ordinary description bound and
coordinate canonicality are explicit hypotheses; this does not assert
their availability for the selected branch.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

noncomputable section

/-- A logarithmic ordinary description above the visible-bit count,
combined with the global Kraft lower bound, gives the sharp finite
word comparison. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryKraftWord_oraclePreservation {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hgood : ∀ r : ℕ, 1 ≤ r →
      complementaryPrecisionRandomBits P r (W.word r) ≤
        oracleComplexity (complementaryJoinedOracle P) (W.word r) +
          (complementaryPrecisionStage P r + 1) + complementaryKraftDeficit r)
    (hdescription : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
        (complementaryPrecisionRandomBits P r (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
        (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨C, hC, hc⟩ := hdescription
  obtain ⟨D, hD, hd⟩ := complementaryKraftVisibleBits_log P W hgood
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro r hr
  have hupper := hc r hr
  have hlower := hd r hr
  linarith only [hupper, hlower]

/-- Transfer the sharp word estimate to the joined-oracle Euclidean
precision comparison. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryKraftPoint_empty_le_joinedPrecision {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hcanonical : ∀ c : Fin n,
      HasCanonicalBinaryExpansion (coherentCoordinateWord P.positive W c))
    (hword : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
        (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P)
        (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨C, hC, hc⟩ := hword
  obtain ⟨D, hD, hd⟩ := coherentInterleavedWord_precisionComplexity_equiv
    n P.positive (∅ : Set ℕ)
  obtain ⟨E, hE, he⟩ := coherentInterleavedWord_precisionComplexity_equiv
    n P.positive (complementaryJoinedOracle P)
  refine ⟨C + D + E, by positivity, ?_⟩
  intro r hr
  have hleft := (hd W hcanonical r).2
  have hright := (he W hcanonical r).1
  have hmiddle := hc r hr
  unfold complementaryConditionalLog at hmiddle ⊢
  linarith only [hleft, hright, hmiddle]

/-- The logarithmic joined-oracle estimate yields the printed
logarithmic conditional precision estimate for a coherent point.
The word estimate and canonicality are hypotheses.
N. Lutz, Section 6, Lemma 12. -/
theorem complementaryKraftPoint_empty_le_conditionalPrecision {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hcanonical : ∀ c : Fin n,
      HasCanonicalBinaryExpansion (coherentCoordinateWord P.positive W c))
    (hword : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (oracleComplexity (∅ : Set ℕ) (W.word r) : ℝ) ≤
        (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (coherentInterleavedPoint P.positive W)
        (complementarySourcePoint P) r r : ℝ) +
        C * complementaryConditionalLog r + C := by
  obtain ⟨C, hC, hc⟩ :=
    complementaryKraftPoint_empty_le_joinedPrecision P W hcanonical hword
  obtain ⟨D, d, hD, hd, hcompare⟩ :=
    euclideanPointOracle_le_conditionalPrecision
      n n P.positive P.positive P.baseOracle (complementarySourcePoint P)
  refine ⟨C + D + d, by positivity, ?_⟩
  intro r hr
  have hpoint := hc r hr
  have hcond :
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P)
        (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (coherentInterleavedPoint P.positive W)
        (complementarySourcePoint P) r r : ℝ) +
        D * complementaryConditionalLog r + d := by
    simpa only [complementaryJoinedOracle, complementaryConditionalLog] using
      hcompare (coherentInterleavedPoint P.positive W) r r le_rfl
  have hlog := complementaryConditionalLog_nonneg r
  have hpad : 0 ≤ d * complementaryConditionalLog r := mul_nonneg hd hlog
  nlinarith only [hpoint, hcond, hD, hpad]

end

end Kolmogorov.PointToSet
