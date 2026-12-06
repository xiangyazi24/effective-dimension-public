/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.SelfSimilar.VariableRatioPointComparison
import EffectiveDimension.SelfSimilar.VariableRatioRankDecoderIn
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-relative point and information comparisons for variable-ratio coding

The point-complexity upper bound is already relative to the representing
oracle. The reverse source-complexity bound follows from the relative rank
decoder for the nearby stopping-word list. Together they give the two-sided
comparison with constants fixed before the address and precision.

Lutz–Mayordomo (2008), Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric
open scoped Topology Computability ENNReal BigOperators

noncomputable section

private theorem variableRatio_log_overhead_le_relative_aux
    (r : ℕ) :
    2 * Real.logb 2 ((r : ℝ) + 2) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + 2 := by
  have hpositive : (0 : ℝ) < (r : ℝ) + 1 := by
    have h := (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))
    linarith only [h]
  have htwice :
      (r : ℝ) + 2 ≤ 2 * ((r : ℝ) + 1) := by
    have h := (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))
    linarith only [h]
  have hlogLe :
      Real.logb 2 ((r : ℝ) + 2) ≤
        Real.logb 2 (2 * ((r : ℝ) + 1)) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by linarith only [hpositive])
      htwice
  have hlogTwo :
      Real.logb 2 (2 * ((r : ℝ) + 1)) =
        Real.logb 2 ((r : ℝ) + 1) + 1 := by
    rw [Real.logb_mul
      (by norm_num : (2 : ℝ) ≠ 0) hpositive.ne']
    rw [Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)]
    ring
  rw [hlogTwo] at hlogLe
  linarith only [hlogLe]

/-- The source-word complexity of a canonical variable-ratio
stopping prefix is bounded by point complexity and a logarithmic
precision overhead, with one constant fixed before all scales.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioStoppingWord_complexity_le_relative
    {n k : ℕ} (_hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (hcomp : ComputableIn {charOracle O} hub) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : KarySequence k) (r : ℕ),
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀.1 (r + scale.l) T)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + C := by
  have hDecoder :
      VariableRatioRankDecoderIn O S A m₀ hm₀.1 scale.l hub :=
    variableRatioRankDecoderIn_of_computable_hub_relative
      O S A hA m₀ hm₀.1 scale.l hub hcomp
  obtain ⟨C, hC, hBound⟩ :=
    variableRatioStoppingWord_complexity_le_of_rank_decoder
      O S A d α m₀ hm₀ g scale hOSC hub hhub hDecoder
  refine ⟨C + 2, by linarith only [hC], ?_⟩
  intro T r
  have hOverhead := variableRatio_log_overhead_le_relative_aux r
  have h := hBound T r
  linarith only [hOverhead, h]

/-- A represented variable-ratio IFS satisfying the open set
condition gives both point/source complexity comparisons relative
to its representing oracle, with both constants fixed before the
address and precision.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioCoding_information_comparisons_relative
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (T : KarySequence k) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) ≤
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀.1 (r + scale.l) T)) : ℝ) + C₁ ∧
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀.1 (r + scale.l) T)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + C₂ := by
  obtain ⟨hub, hHubComp, hHubAcc⟩ :=
    variableRatio_exists_computable_hub O S A g scale hS
  obtain ⟨C₁, hC₁, hFirst⟩ :=
    variableRatioCodingPoint_complexity_le_word
      O S A m₀ hm₀.1 g scale hOSC hub hHubAcc hHubComp
  obtain ⟨C₂, hC₂, hSecond⟩ :=
    variableRatioStoppingWord_complexity_le_relative
      hn O S A hA d α m₀ hm₀ g scale hOSC hub
      hHubAcc hHubComp
  exact ⟨C₁, hC₁, C₂, hC₂,
    fun T r => ⟨hFirst T r, hSecond T r⟩⟩

end

end Kolmogorov.PointToSet
