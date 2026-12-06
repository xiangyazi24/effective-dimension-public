/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.IncompressibleBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite string chain estimates for complementary complexity

Oracle-relative string chain estimates convert between concatenations,
pair codes and conditional prefix descriptions. A logarithmic word-length
bound controls the chain overhead, and a uniform logarithmic description
is available for zero words.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, finite coding used in Lemma 12.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

noncomputable section

/-- The logarithm log₂(r+2) of the precision, the unit of the logarithmic
error terms in N. Lutz, Section 6, Lemma 12. -/
def complementaryConditionalLog (r : ℕ) : ℝ :=
  Real.logb 2 ((r : ℝ) + 2)
/-- The complementary precision logarithm is nonnegative.
N. Lutz, Section 6, logarithmic error accounting. -/
theorem complementaryConditionalLog_nonneg (r : ℕ) :
    0 ≤ complementaryConditionalLog r := by
  unfold complementaryConditionalLog
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]
/-- The complementary precision logarithm is monotone in the precision.
N. Lutz, Section 6, logarithmic error accounting. -/
theorem complementaryConditionalLog_mono
    {r s : ℕ} (hrs : r ≤ s) :
    complementaryConditionalLog r ≤ complementaryConditionalLog s := by
  unfold complementaryConditionalLog
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  exact_mod_cast Nat.add_le_add_right hrs 2
/-- The logarithmic precision error is at most its square plus one,
as used in N. Lutz, Section 6, Lemma 12. -/
theorem complementaryConditionalLog_le_square_add_one (r : ℕ) :
    complementaryConditionalLog r ≤
      complementaryConditionalLog r ^ 2 + 1 := by
  nlinarith [sq_nonneg (complementaryConditionalLog r - 1)]
private def complementarySplitAtEncoded (s : BitString) : BitString :=
  let w := decodeFirst s
  let k := decodeBits (decodeSecond s)
  pairCode (w.take k) (w.drop k)
private theorem complementarySplitAtEncoded_computable :
    Computable complementarySplitAtEncoded := by
  have hword := decodeFirst_computable
  have hcut := decodeBits_computable.comp decodeSecond_computable
  have htake := Primrec.list_take.to_comp.comp hcut hword
  have hdrop := Primrec.list_drop.to_comp.comp hcut hword
  have h := pairCode_computable.comp (htake.pair hdrop)
  exact h.of_eq (fun _ => rfl)
@[simp] private theorem complementarySplitAtEncoded_append
    (u v : BitString) :
    complementarySplitAtEncoded
      (pairCode (u ++ v) (natBits u.length)) = pairCode u v := by
  have hdecode : decodeBits (natBits u.length) = u.length :=
    decodeBits_natBits u.length
  simp only [complementarySplitAtEncoded, decodeFirst_pairCode,
    decodeSecond_pairCode, hdecode, List.take_left, List.drop_left]
private def complementaryZeroWordEncoded (s : BitString) : BitString :=
  List.replicate (decodeBits s) false
private theorem complementaryZeroWordEncoded_computable :
    Computable complementaryZeroWordEncoded := by
  have h :=
    (Primrec.list_replicate.comp primrec_decodeBits
      (Primrec.const false)).to_comp
  exact h.of_eq (fun _ => rfl)
@[simp] private theorem complementaryZeroWordEncoded_natBits (t : ℕ) :
    complementaryZeroWordEncoded (natBits t) =
      List.replicate t false := by
  have hdecode : decodeBits (natBits t) = t := decodeBits_natBits t
  simp only [complementaryZeroWordEncoded, hdecode]
/-- Concatenating a finite suffix costs its conditional prefix complexity,
up to a uniform additive constant. N. Lutz, Section 6, finite string chain rule. -/
theorem oracleComplexity_concat_chain_upper (A : Set ℕ) :
    ∃ c : ℝ, ∀ u v : BitString,
      (oracleComplexity A (u ++ v) : ℝ) ≤
        (oracleComplexity A u : ℝ) +
          (oraclePrefixComplexityNat A v u : ℝ) + c := by
  obtain ⟨cPair, hPair⟩ :=
    oraclePrefixComplexityNat_concat_le_pair A
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_quantitative A
  refine ⟨(cPair : ℝ) + cChain, ?_⟩
  intro u v
  have hPairReal :
      (oracleComplexity A (u ++ v) : ℝ) ≤
        (oracleComplexity A (pairCode u v) : ℝ) + (cPair : ℝ) := by
    have h := hPair [] u v
    exact_mod_cast h
  have hChainReal := (hChain u v).1
  linarith only [hPairReal, hChainReal]
/-- Recovering the two components of a concatenation from an encoded split
point costs only a logarithmic length term. N. Lutz, Section 6, finite coding. -/
theorem oracleComplexity_split_concat (A : Set ℕ) :
    ∃ c : ℝ, ∀ u v : BitString,
      (oracleComplexity A (pairCode u v) : ℝ) ≤
        (oracleComplexity A (u ++ v) : ℝ) +
          2 * Real.logb 2 ((u.length : ℝ) + 1) + c := by
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le A complementarySplitAtEncoded
      complementarySplitAtEncoded_computable
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_quantitative A
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  refine ⟨((cMap + cIgnore : ℕ) : ℝ) + cChain + cNat, ?_⟩
  intro u v
  have hMapReal :
      (oracleComplexity A (pairCode u v) : ℝ) ≤
        (oracleComplexity A
          (pairCode (u ++ v) (natBits u.length)) : ℝ) +
          (cMap : ℝ) := by
    have h := hMap (pairCode (u ++ v) (natBits u.length)) []
    rw [complementarySplitAtEncoded_append] at h
    exact_mod_cast h
  have hChainReal := (hChain (u ++ v) (natBits u.length)).1
  have hIgnoreReal :
      (oraclePrefixComplexityNat A (natBits u.length) (u ++ v) : ℝ) ≤
        (oracleNatComplexity A u.length : ℝ) + (cIgnore : ℝ) := by
    have h := hIgnore (natBits u.length) (u ++ v)
    exact_mod_cast h
  have hNatReal := hNat u.length
  push_cast
  linarith only [hMapReal, hChainReal, hIgnoreReal, hNatReal]
/-- The logarithm of oracle plain complexity is bounded by the logarithm
of the word length up to one uniform constant. N. Lutz, Section 6, coding costs. -/
theorem oracleComplexity_log_le_length_log (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BitString,
      Real.logb 2 ((oracleComplexity A u : ℝ) + 1) ≤
        Real.logb 2 ((u.length : ℝ) + 2) + C := by
  obtain ⟨cLiteral, hLiteral⟩ := oracleComplexity_le_length_add_log A
  let a : ℝ := 4 + 2 / Real.log 2 + |cLiteral|
  let C : ℝ := |Real.logb 2 a|
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : 0 ≤ 2 / Real.log 2 := div_nonneg (by norm_num) hlogTwo.le
  have ha : 0 < a := by
    dsimp only [a]
    linarith only [hdiv, abs_nonneg cLiteral]
  have hC : 0 ≤ C := abs_nonneg _
  refine ⟨C, hC, ?_⟩
  intro u
  have hlen : (0 : ℝ) ≤ (u.length : ℝ) := Nat.cast_nonneg _
  have hLogLen :
      Real.logb 2 ((u.length : ℝ) + 1) ≤
        (u.length : ℝ) / Real.log 2 := by
    rw [Real.logb]
    have hraw := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < (u.length : ℝ) + 1)
    have hraw' : Real.log ((u.length : ℝ) + 1) ≤ (u.length : ℝ) := by
      linarith only [hraw]
    exact div_le_div_of_nonneg_right hraw' hlogTwo.le
  have hCoeff : 1 + 2 / Real.log 2 ≤ a := by
    dsimp only [a]
    linarith only [abs_nonneg cLiteral]
  have hConst : cLiteral + 1 ≤ 2 * a := by
    dsimp only [a]
    linarith only [le_abs_self cLiteral, abs_nonneg cLiteral, hdiv]
  have hCoeffMul := mul_le_mul_of_nonneg_right hCoeff hlen
  have hLogScaled :
      2 * Real.logb 2 ((u.length : ℝ) + 1) ≤
        (2 / Real.log 2) * (u.length : ℝ) := by
    calc
      _ ≤ 2 * ((u.length : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hLogLen (by norm_num)
      _ = _ := by ring
  have hLiteralAt := hLiteral u
  have hSize :
      (oracleComplexity A u : ℝ) + 1 ≤
        a * ((u.length : ℝ) + 2) := by
    calc
      _ ≤ (u.length : ℝ) +
          (2 / Real.log 2) * (u.length : ℝ) + cLiteral + 1 := by
        linarith only [hLiteralAt, hLogScaled]
      _ = (1 + 2 / Real.log 2) * (u.length : ℝ) + (cLiteral + 1) := by ring
      _ ≤ a * (u.length : ℝ) + 2 * a := add_le_add hCoeffMul hConst
      _ = _ := by ring
  have hMono :
      Real.logb 2 ((oracleComplexity A u : ℝ) + 1) ≤
        Real.logb 2 (a * ((u.length : ℝ) + 2)) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hSize
  have hProduct :
      Real.logb 2 (a * ((u.length : ℝ) + 2)) =
        Real.logb 2 a + Real.logb 2 ((u.length : ℝ) + 2) := by
    rw [Real.logb_mul (ne_of_gt ha)
      (by positivity : (u.length : ℝ) + 2 ≠ 0)]
  rw [hProduct] at hMono
  dsimp only [C]
  linarith only [hMono, le_abs_self (Real.logb 2 a)]
/-- The reverse finite-string chain estimate for concatenation has only a
logarithmic total-length overhead. N. Lutz, Section 6, finite string chain rule. -/
theorem oracleComplexity_concat_chain_lower (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : BitString,
      (oracleComplexity A u : ℝ) +
          (oraclePrefixComplexityNat A v u : ℝ) ≤
        (oracleComplexity A (u ++ v) : ℝ) +
          C * Real.logb 2 (((u ++ v).length : ℝ) + 2) + C := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative A
  obtain ⟨cSplit, hSplit⟩ := oracleComplexity_split_concat A
  obtain ⟨Ccomplexity, hCcomplexity, hComplexity⟩ :=
    oracleComplexity_log_le_length_log A
  let C : ℝ := 4 + 2 * Ccomplexity + |cChain + cSplit|
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hCcomplexity, abs_nonneg (cChain + cSplit)]
  refine ⟨C, hC, ?_⟩
  intro u v
  let L : ℝ := Real.logb 2 (((u ++ v).length : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hlen : (0 : ℝ) ≤ ((u ++ v).length : ℝ) := Nat.cast_nonneg _
    linarith only [hlen]
  have hLogLength :
      Real.logb 2 ((u.length : ℝ) + 1) ≤ L := by
    dsimp only [L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have h : u.length + 1 ≤ (u ++ v).length + 2 := by
      simp only [List.length_append]
      omega
    exact_mod_cast h
  have hLogComplexityLength :
      Real.logb 2 ((u.length : ℝ) + 2) ≤ L := by
    dsimp only [L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have h : u.length + 2 ≤ (u ++ v).length + 2 := by
      simp only [List.length_append]
      omega
    exact_mod_cast h
  have hChainAt := (hChain u v).2
  have hSplitAt := hSplit u v
  have hComplexityAt := hComplexity u
  have hCombined :
      (oracleComplexity A u : ℝ) +
          (oraclePrefixComplexityNat A v u : ℝ) ≤
        (oracleComplexity A (u ++ v) : ℝ) + 4 * L +
          2 * Ccomplexity + cChain + cSplit := by
    linarith only [hChainAt, hSplitAt, hComplexityAt,
      hLogLength, hLogComplexityLength]
  have hCoeff : (4 : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hCcomplexity, abs_nonneg (cChain + cSplit)]
  have hConst : 2 * Ccomplexity + cChain + cSplit ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self (cChain + cSplit)]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (oracleComplexity A u : ℝ) +
        (oraclePrefixComplexityNat A v u : ℝ) ≤
      (oracleComplexity A (u ++ v) : ℝ) + C * L + C
  linarith only [hCombined, hScaled, hConst]
/-- A finite zero word has conditional prefix complexity logarithmic in its
length, uniformly in the condition. N. Lutz, Section 6, zero-block accounting. -/
theorem zeroWord_conditional_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (context : BitString) (t : ℕ),
      (oraclePrefixComplexityNat (∅ : Set ℕ)
        (List.replicate t false) context : ℝ) ≤
        C * complementaryConditionalLog t + C := by
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le (∅ : Set ℕ) complementaryZeroWordEncoded
      complementaryZeroWordEncoded_computable
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le (∅ : Set ℕ)
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound (∅ : Set ℕ)
  let C : ℝ := 2 + |(cNat : ℝ)| + ((cMap + cIgnore : ℕ) : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    rw [Nat.cast_add]
    have hMapNonneg : (0 : ℝ) ≤ (cMap : ℝ) := Nat.cast_nonneg _
    have hIgnoreNonneg : (0 : ℝ) ≤ (cIgnore : ℝ) := Nat.cast_nonneg _
    linarith only [abs_nonneg (cNat : ℝ), hMapNonneg, hIgnoreNonneg]
  refine ⟨C, hC, ?_⟩
  intro context t
  have hMapReal :
      (oraclePrefixComplexityNat (∅ : Set ℕ)
        (List.replicate t false) context : ℝ) ≤
      (oraclePrefixComplexityNat (∅ : Set ℕ) (natBits t) context : ℝ) +
        (cMap : ℝ) := by
    have h := hMap (natBits t) context
    rw [complementaryZeroWordEncoded_natBits] at h
    exact_mod_cast h
  have hIgnoreReal :
      (oraclePrefixComplexityNat (∅ : Set ℕ) (natBits t) context : ℝ) ≤
        (oracleNatComplexity (∅ : Set ℕ) t : ℝ) + (cIgnore : ℝ) := by
    have h := hIgnore (natBits t) context
    exact_mod_cast h
  have hNatAt := hNat t
  have hLog :
      Real.logb 2 ((t : ℝ) + 1) ≤ complementaryConditionalLog t := by
    unfold complementaryConditionalLog
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    linarith
  have hCoeff : (2 : ℝ) ≤ C := by
    dsimp only [C]
    push_cast
    linarith only [abs_nonneg (cNat : ℝ), (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ)),
      (Nat.cast_nonneg cIgnore : (0 : ℝ) ≤ (cIgnore : ℝ))]
  have hConst :
      (cNat : ℝ) + (cMap : ℝ) + (cIgnore : ℝ) ≤ C := by
    dsimp only [C]
    rw [Nat.cast_add]
    linarith only [le_abs_self (cNat : ℝ)]
  have hLogScaled :
      2 * Real.logb 2 ((t : ℝ) + 1) ≤
        2 * complementaryConditionalLog t :=
    mul_le_mul_of_nonneg_left hLog (by norm_num)
  have hScaled := mul_le_mul_of_nonneg_right hCoeff
    (complementaryConditionalLog_nonneg t)
  linarith only [hMapReal, hIgnoreReal, hNatAt, hLogScaled,
    hScaled, hConst]

end

end Kolmogorov.PointToSet
