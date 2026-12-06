/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.DilutedRealRelative

/-!
# Precision complexity across a zero run

For the lower bound in Stull (2022), Lemma 11(2), a run of zeros
in a fresh region is significant: a rational center described by
the prefix at the beginning of that run still approximates the
point to the precision at its end.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators Computability

/-- Stull (2022), Lemma 11(2): a run of zeros after precision `p`
allows a description at the later precision `r` using at most the
literal prefix at precision `p`, with its self-delimiting length header.
The constant is independent of the stream and of both precisions. -/
theorem stullZeroRun_precision_upper (B : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (w : ℕ → Bool) (p r : ℕ),
      HasCanonicalBinaryExpansion w → p ≤ r →
      (∀ n, p ≤ n → n < r → w n = false) →
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) ≤
        (p : ℝ) + 2 * Real.logb 2 ((p : ℝ) + 2) + D := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log B
  obtain ⟨k, hk⟩ := oracle_output_map_le B
    binaryPrefixToGridCode binaryPrefixToGridCode_computable
  refine ⟨|c| + (k : ℝ), by positivity, ?_⟩
  intro w p r hw hpr hzero
  have hfloor :
      realDyadicFloor (binaryReal w) r = realDyadicFloor (binaryReal w) p := by
    rw [binaryReal_realDyadicFloor_sum w hw r, binaryReal_realDyadicFloor_sum w hw p]
    symm
    apply Finset.sum_subset (Finset.range_mono hpr)
    intro i hir hip
    have hpi : p ≤ i := Nat.le_of_not_gt (fun h => hip (Finset.mem_range.mpr h))
    simp [hzero i hpi (Finset.mem_range.mp hir)]
  have hvalue : bitsValue (binaryPrefix w r) = bitsValue (binaryPrefix w p) := by
    rw [← binaryReal_realDyadicFloor w hw r, ← binaryReal_realDyadicFloor w hw p]
    exact hfloor
  have hnear := binaryPrefix_rational_near w hw r
  rw [hvalue] at hnear
  have hcost : precisionComplexityNat (euclideanPresentation 1) B
      (euclideanOne (binaryReal w)) (dyadicRadius r) ≤
      oracleComplexity B (binaryPrefixToGridCode (binaryPrefix w p)) :=
    euclideanPrecisionComplexity_le_rationalVectorCode B 1
      (euclideanOne (binaryReal w)) r
      (fun _ => bitsValue (binaryPrefix w p)) hnear
  have hmap : oracleComplexity B (binaryPrefixToGridCode (binaryPrefix w p)) ≤
      oracleComplexity B (binaryPrefix w p) + k := by
    simpa only [oracleComplexity] using hk (binaryPrefix w p) []
  have hbound : (precisionComplexityNat (euclideanPresentation 1) B
      (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity B (binaryPrefix w p) : ℝ) + (k : ℝ) := by
    exact_mod_cast hcost.trans hmap
  have hlit := hc (binaryPrefix w p)
  rw [binaryPrefix_length] at hlit
  have hlog : Real.logb 2 ((p : ℝ) + 1) ≤ Real.logb 2 ((p : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  linarith only [hbound, hlit, hlog, le_abs_self c]

end Kolmogorov.PointToSet
