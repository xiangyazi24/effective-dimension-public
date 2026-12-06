/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioRankDecoder
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.InformationInequalities.Easy.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle complexity comparisons for variable-ratio coding

A fixed finite family of nearby stopping words supplies the
three-input relative decoder for the information lower bound.
Represented generators and a rational hub give the converse
point-to-word estimate with one fixed additive constant.

Lutz–Mayordomo (2008), Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric
open scoped Topology Computability ENNReal BigOperators

noncomputable section

/-- A single relative rank decoder, together with bounded
stopping-cylinder multiplicity, gives the source-word complexity
bound with one constant selected before point and precision.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioStoppingWord_complexity_le_of_rank_decoder
    {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (hDecoder : VariableRatioRankDecoderIn O S A
      m₀ hm₀.1 scale.l hub) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : KarySequence k) (r : ℕ),
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀.1 (r + scale.l) T)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Γ, hΓ, hRank⟩ :=
    variableRatioCanonicalPrefix_rank_uniform
      S A d α m₀ hm₀ g scale hOSC hub hhub
  obtain ⟨F, hF, hFspec⟩ := hDecoder
  obtain ⟨cTuple, hTuple⟩ :=
    oracle_tuple_bounds_composition O 3 F hF
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound O
  let cRank : ℕ :=
    (Finset.range Γ).sup (oracleNatComplexity O)
  have hRankCost (e : ℕ) (he : e < Γ) :
      oracleNatComplexity O e ≤ cRank := by
    exact Finset.le_sup (Finset.mem_range.mpr he)
  let C : ℝ := |cLog| + (cTuple : ℝ) + (cRank : ℝ) + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro T r
  let x : VariableRatioSpace n := variableCodingMap S T
  let w : List (Fin k) :=
    canonicalApproxPrefix S.ratios A
      m₀ hm₀.1 (r + scale.l) T
  obtain ⟨i, hi, hPrec⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation n) O x (dyadicRadius r)
      (dyadicRadius_pos r)
  let q : Fin n → ℚ :=
    (@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hq : dist (rationalEuclideanPoint q) x <
      dyadicRadius r := by
    simpa only [q, euclideanPresentation_center_rationalVector] using hi
  obtain ⟨e, he, hDec⟩ := hRank T r q hq
  have hDecMem :
      wordBits (Fin k) w ∈
        F [natBits i, natBits r, natBits e] := by
    apply hFspec i r e w
    simpa only [w, q] using hDec
  have hKtuple :=
    hTuple [natBits i, natBits r, natBits e]
      (wordBits (Fin k) w) (by simp) hDecMem
  have hKtuple' :
      oracleComplexity O (wordBits (Fin k) w) ≤
        oracleNatComplexity O i +
          oracleNatComplexity O r +
          oracleNatComplexity O e + cTuple := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, oracleNatComplexity,
      Nat.add_assoc] using hKtuple
  have hPrecNat :
      precisionComplexityNat (euclideanPresentation n) O
        x (dyadicRadius r) = oracleNatComplexity O i := by
    unfold precisionComplexityNat
    rw [hPrec]
    exact ENat.toNat_natCast _
  have hTupleReal :
      (oracleComplexity O (wordBits (Fin k) w) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) O
          x (dyadicRadius r) : ℝ) +
          (oracleNatComplexity O r : ℝ) +
          (oracleNatComplexity O e : ℝ) + (cTuple : ℝ) := by
    rw [hPrecNat]
    exact_mod_cast hKtuple'
  have hLogMono :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
  have hLogR :
      (oracleNatComplexity O r : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) + cLog := by
    have hh := hLog r
    linarith only [hh, hLogMono]
  have hRankReal :
      (oracleNatComplexity O e : ℝ) ≤ (cRank : ℝ) := by
    exact_mod_cast hRankCost e he
  change
    (oracleComplexity O (wordBits (Fin k) w) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) O
        x (dyadicRadius r) : ℝ) +
      2 * Real.logb 2 ((r : ℝ) + 2) + C
  dsimp only [C]
  linarith only [hTupleReal, hLogR, hRankReal, le_abs_self cLog]

/-- The natural-number overhead involving log₂(r+2)
differs from 2 log₂(r+1) by at most two bits.
Lutz–Mayordomo (2008), Theorem 4.6, self-delimiting precision. -/
private theorem variableRatio_log_overhead_le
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
precision overhead, with a single constant before all scales.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioStoppingWord_complexity_le
    {n k : ℕ} (_hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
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
  have hDecoder :=
    variableRatioRankDecoderIn_of_computable_hub
      O S A hA m₀ hm₀.1 scale.l hub hcomp
  obtain ⟨C, hC, hBound⟩ :=
    variableRatioStoppingWord_complexity_le_of_rank_decoder
      O S A d α m₀ hm₀ g scale hOSC hub hhub hDecoder
  refine ⟨C + 2, by linarith only [hC], ?_⟩
  intro T r
  have hOverhead := variableRatio_log_overhead_le r
  have h := hBound T r
  linarith only [hOverhead, h]

end

end Kolmogorov.PointToSet
