/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryConditionalComplexity
import EffectiveDimension.Products.BlockSwap
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Products.IncompressibleBlocks
import EffectiveDimension.Products.InterleavedBinaryComplexity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension consequences of the complementary conditional estimates

The squared-logarithmic error of the word estimate vanishes after
normalization by the precision, which gives the lower-dimension chain of
Corollary 13. A finite two-orientation point-chain calculation with the
finite block transposition supplies the comparison used before the limit
argument for Corollary 14.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, Corollaries 13 and 14.
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

private theorem complementarySquaredLog_error_tendsto_zero (C : ℝ) :
    Tendsto (fun r : ℕ =>
      ENNReal.ofReal
        ((C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ)))
      atTop (nhds (0 : ℝ≥0∞)) := by
  have hshift :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsquare :
      Tendsto (fun r : ℕ =>
        complementaryConditionalLog r ^ 2 / (r : ℝ))
        atTop (nhds (0 : ℝ)) := by
    have h :=
      (Real.tendsto_pow_logb_div_mul_add_atTop
        (b := (2 : ℝ)) 1 (-2) 2 (by norm_num)).comp hshift
    refine h.congr (fun r => ?_)
    simp only [complementaryConditionalLog, Function.comp_apply, one_mul]
    rw [show (r : ℝ) + 2 + -2 = (r : ℝ) by ring]
  have hconstant := tendsto_const_div_atTop_nhds_zero_nat C
  have hreal := (hsquare.const_mul C).add hconstant
  simp only [mul_zero, add_zero] at hreal
  have hratio :
      Tendsto (fun r : ℕ =>
        (C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ))
        atTop (nhds (0 : ℝ)) := by
    refine hreal.congr (fun r => ?_)
    ring
  simpa using ENNReal.tendsto_ofReal hratio

private theorem complementarySquaredLog_normalized_cost
    (p q r : ℕ) (C : ℝ) (hr : 0 < r)
    (h : (p : ℝ) ≤ (q : ℝ) +
      C * complementaryConditionalLog r ^ 2 + C) :
    ENNReal.ofReal ((p : ℝ) / (r : ℝ)) ≤
      ENNReal.ofReal ((q : ℝ) / (r : ℝ)) +
        ENNReal.ofReal
          ((C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiv :
      (p : ℝ) / (r : ℝ) ≤
        (q : ℝ) / (r : ℝ) +
          (C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ) := by
    calc
      (p : ℝ) / (r : ℝ) ≤
          ((q : ℝ) + C * complementaryConditionalLog r ^ 2 + C) /
            (r : ℝ) := div_le_div_of_nonneg_right h hrpos.le
      _ = (q : ℝ) / (r : ℝ) +
          (C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ) := by ring
  calc
    ENNReal.ofReal ((p : ℝ) / (r : ℝ)) ≤
        ENNReal.ofReal
          ((q : ℝ) / (r : ℝ) +
            (C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((q : ℝ) / (r : ℝ)) +
        ENNReal.ofReal
          ((C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ)) :=
      ENNReal.ofReal_add_le
/-- A uniform squared-logarithmic comparison of dyadic precision
costs transfers lower effective point dimension, even when the two
costs use different fixed oracles. N. Lutz, Section 6, passage from
estimate (A) to Corollary 13. -/
theorem euclideanLowerDimension_le_of_squaredLogPrecision
    (d e : ℕ) (A B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin e))
    (C : ℝ)
    (h : ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation d) A
        z (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation e) B
        w (dyadicRadius r) : ℝ) +
        C * complementaryConditionalLog r ^ 2 + C) :
    (staticPointDimensions (euclideanPresentation d) A z).1 ≤
      (staticPointDimensions (euclideanPresentation e) B w).1 := by
  have hpos : ∀ r : ℕ, 0 < dyadicRadius r := dyadicRadius_pos
  have hzero : Tendsto dyadicRadius atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hleft := dimension_along_scales
    (euclideanPresentation d) A z dyadicRadius hpos hzero
      tendsto_log_dyadicRadius_succ_div
  have hright := dimension_along_scales
    (euclideanPresentation e) B w dyadicRadius hpos hzero
      tendsto_log_dyadicRadius_succ_div
  have herror := complementarySquaredLog_error_tendsto_zero C
  have hbound : ∀ᶠ r : ℕ in atTop,
      normalizedPrecisionComplexity (euclideanPresentation d)
        A z (dyadicRadius r) ≤
      normalizedPrecisionComplexity (euclideanPresentation e)
        B w (dyadicRadius r) +
        ENNReal.ofReal
          ((C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation d) A z r hr,
      normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
        (euclideanPresentation e) B w r hr]
    exact complementarySquaredLog_normalized_cost _ _ r C hr (h r hr)
  rw [hleft, hright]
  calc
    liminf (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation d)
          A z (dyadicRadius r)) atTop ≤
      liminf (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation e)
          B w (dyadicRadius r) +
          ENNReal.ofReal
            ((C * complementaryConditionalLog r ^ 2 + C) /
              (r : ℝ))) atTop :=
      liminf_le_liminf hbound (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun r : ℕ =>
        normalizedPrecisionComplexity (euclideanPresentation e)
          B w (dyadicRadius r)) atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero herror _

private theorem precisionComplexityNat_mono_turing_dyadic
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (A B : Set ℕ)
    (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ (x : X) (r : ℕ),
      precisionComplexityNat P B x (dyadicRadius r) ≤
        precisionComplexityNat P A x (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  refine ⟨c, ?_⟩
  intro x r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained P A x (dyadicRadius r)
      (dyadicRadius_pos r)
  have hcenter :
      precisionComplexity P B x (dyadicRadius r) ≤
        (oracleNatComplexity B i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hcenterNat :
      precisionComplexityNat P B x (dyadicRadius r) ≤
        oracleNatComplexity B i := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat hcenter (ENat.natCast_ne_top _)).trans_eq
      (ENat.toNat_natCast _)
  have horacle : oracleNatComplexity B i ≤ oracleNatComplexity A i + c := by
    simpa only [oracleNatComplexity] using hc (natBits i)
  have hprecision :
      precisionComplexityNat P A x (dyadicRadius r) =
        oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  calc
    precisionComplexityNat P B x (dyadicRadius r) ≤
        oracleNatComplexity B i := hcenterNat
    _ ≤ oracleNatComplexity A i + c := horacle
    _ = precisionComplexityNat P A x (dyadicRadius r) + c := by
      rw [hprecision]

private theorem emptyOracle_turing_le (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : PartrecIn {charOracle A}
      (fun _ : ℕ => Part.some (0 : ℕ)) :=
    (Computable.const (0 : ℕ)).partrec.partrecIn
  exact h.of_eq (fun k => by simp [charOracle])

/-- The lower dimensions of the complementary point satisfy the
oracle chain from the empty oracle through the joined point oracle
to the base oracle. N. Lutz, Section 6, Corollary 13. -/
theorem complementaryPoint_lowerDimension_chain {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ)
      (complementaryPoint P)).1 ≤
      (staticPointDimensions (euclideanPresentation n)
        (complementaryJoinedOracle P) (complementaryPoint P)).1 ∧
    (staticPointDimensions (euclideanPresentation n)
      (complementaryJoinedOracle P) (complementaryPoint P)).1 ≤
      (staticPointDimensions (euclideanPresentation n)
        P.baseOracle (complementaryPoint P)).1 := by
  obtain ⟨C, hC, hPoint⟩ :=
    complementaryPoint_empty_le_joinedPrecision P
  have hEmptyJoined :=
    euclideanLowerDimension_le_of_squaredLogPrecision
      n n (∅ : Set ℕ) (complementaryJoinedOracle P)
      (complementaryPoint P) (complementaryPoint P) C hPoint
  obtain ⟨c, hMono⟩ :=
    precisionComplexityNat_mono_turing_dyadic
      (euclideanPresentation n) P.baseOracle
      (complementaryJoinedOracle P)
      (euclideanPointOracle_join_base P.baseOracle n
        (complementarySourcePoint P))
  let D : ℝ := (c : ℝ) + 1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJoinedBase :
      ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n)
        (complementaryJoinedOracle P) (complementaryPoint P)
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        P.baseOracle (complementaryPoint P) (dyadicRadius r) : ℝ) +
        D * complementaryConditionalLog r ^ 2 + D := by
    intro r hr
    have hMonoReal :
        (precisionComplexityNat (euclideanPresentation n)
          (complementaryJoinedOracle P) (complementaryPoint P)
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n)
          P.baseOracle (complementaryPoint P) (dyadicRadius r) : ℝ) +
          (c : ℝ) := by
      exact_mod_cast hMono (complementaryPoint P) r
    have hSq : 0 ≤ complementaryConditionalLog r ^ 2 := sq_nonneg _
    dsimp only [D]
    nlinarith
  have hJoinedBaseDimension :=
    euclideanLowerDimension_le_of_squaredLogPrecision
      n n (complementaryJoinedOracle P) P.baseOracle
      (complementaryPoint P) (complementaryPoint P) D hJoinedBase
  exact ⟨hEmptyJoined, hJoinedBaseDimension⟩

/-- The ordinary lower dimension of the complementary point is no
greater than its base-oracle lower conditional dimension given the
selected source point. N. Lutz, Section 6, Corollary 13. -/
theorem complementaryPoint_lowerDimension_le_conditional {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ)
      (complementaryPoint P)).1 ≤
    euclideanConditionalLowerDimension n n P.positive P.positive
      P.baseOracle (complementaryPoint P) (complementarySourcePoint P) := by
  have hchain := complementaryPoint_lowerDimension_chain P
  have horacle := euclideanPointOracle_le_conditionalDimension
    n n P.positive P.positive P.baseOracle
    (complementarySourcePoint P) (complementaryPoint P)
  have hjoined :
      (staticPointDimensions (euclideanPresentation n)
        (complementaryJoinedOracle P) (complementaryPoint P)).1 ≤
      euclideanConditionalLowerDimension n n P.positive P.positive
        P.baseOracle (complementaryPoint P)
          (complementarySourcePoint P) := by
    simpa only [complementaryJoinedOracle] using horacle
  exact hchain.1.trans hjoined

/-- The source point's base-oracle precision information not supplied
by the complementary point is bounded by one uniform squared-logarithmic
error. This is the finite comparison used before the limit step of
N. Lutz, Section 6, Corollary 14. -/
theorem complementarySource_conditionalInformation_bound {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
        r r : ℝ) + C * complementaryConditionalLog r ^ 2 + C := by
  obtain ⟨Cpreserve, hCpreserve, hPreserve⟩ :=
    complementaryPoint_empty_le_conditionalPrecision P
  obtain ⟨cMono, hMono⟩ :=
    precisionComplexityNat_mono_turing_dyadic
      (euclideanPresentation n) (∅ : Set ℕ) P.baseOracle
      (emptyOracle_turing_le P.baseOracle)
  obtain ⟨cYX, hYX⟩ := euclideanPointChain
    n n P.positive P.positive P.baseOracle
    (complementaryPoint P) (complementarySourcePoint P)
  obtain ⟨cXY, hXY⟩ := euclideanPointChain
    n n P.positive P.positive P.baseOracle
    (complementarySourcePoint P) (complementaryPoint P)
  obtain ⟨Cswap, hCswap, hSwap⟩ :=
    euclideanAppend_swap_precision_log n n P.baseOracle
  let C : ℝ := Cpreserve + 88 + |cYX| + |cXY| +
    Cswap + (cMono : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hChainYX := (hYX r).2
  have hSwapAt := hSwap (complementaryPoint P)
    (complementarySourcePoint P) r
  have hChainXY := (hXY r).1
  have hMonoReal :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P) (dyadicRadius r) : ℝ) + (cMono : ℝ) := by
    exact_mod_cast hMono (complementaryPoint P) r
  have hPreserveAt := hPreserve r hr
  have hChainYX' :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
          r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementaryPoint P) (complementarySourcePoint P))
        (dyadicRadius r) : ℝ) +
        18 * complementaryConditionalLog r + cYX := by
    simpa only [complementaryConditionalLog] using hChainYX
  have hSwapForward :
      (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementaryPoint P) (complementarySourcePoint P))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
        (dyadicRadius r) : ℝ) +
        8 * complementaryConditionalLog r + Cswap := by
    simpa only [complementaryConditionalLog] using hSwapAt.1
  have hChainXY' :
      (precisionComplexityNat (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementaryPoint P) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
          r r : ℝ) +
        18 * complementaryConditionalLog r + cXY := by
    simpa only [complementaryConditionalLog] using hChainXY
  have hChains :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
          r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementaryPoint P) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
          r r : ℝ) +
        44 * complementaryConditionalLog r + cYX + cXY + Cswap := by
    linarith only [hChainYX', hSwapForward, hChainXY']
  have hPointBound :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementaryPoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementaryPoint P) (complementarySourcePoint P)
        r r : ℝ) +
        Cpreserve * complementaryConditionalLog r ^ 2 +
        Cpreserve + (cMono : ℝ) := by
    linarith only [hMonoReal, hPreserveAt]
  have hRaw :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
        r r : ℝ) +
        Cpreserve * complementaryConditionalLog r ^ 2 +
        44 * complementaryConditionalLog r +
        Cpreserve + (cMono : ℝ) + cYX + cXY + Cswap := by
    linarith only [hChains, hPointBound]
  have hYXConst : cYX ≤ |cYX| := le_abs_self cYX
  have hXYConst : cXY ≤ |cXY| := le_abs_self cXY
  have hRawAbs :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
        r r : ℝ) +
        Cpreserve * complementaryConditionalLog r ^ 2 +
        44 * complementaryConditionalLog r +
        Cpreserve + (cMono : ℝ) + |cYX| + |cXY| + Cswap := by
    linarith only [hRaw, hYXConst, hXYConst]
  have hLinear := complementaryConditionalLog_le_square_add_one r
  have hLogCost :
      44 * complementaryConditionalLog r ≤
        44 * complementaryConditionalLog r ^ 2 + 44 := by
    calc
      44 * complementaryConditionalLog r ≤
          44 * (complementaryConditionalLog r ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hLinear (by norm_num)
      _ = 44 * complementaryConditionalLog r ^ 2 + 44 := by ring
  have hMonoNonneg : (0 : ℝ) ≤ (cMono : ℝ) := Nat.cast_nonneg _
  have hCoeff : Cpreserve + 44 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cYX, abs_nonneg cXY, hCswap, hMonoNonneg]
  have hConst :
      Cpreserve + 44 + (cMono : ℝ) + |cYX| + |cXY| + Cswap ≤ C := by
    dsimp only [C]
    linarith
  have hScaled := mul_le_mul_of_nonneg_right hCoeff
    (sq_nonneg (complementaryConditionalLog r))
  change _ ≤ _ + C * complementaryConditionalLog r ^ 2 + C
  linarith only [hRawAbs, hLogCost, hScaled, hConst]

end

end Kolmogorov.PointToSet
