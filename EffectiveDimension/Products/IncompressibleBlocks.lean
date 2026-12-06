/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import EffectiveDimension.Oracle.LiteralLength
import KolmogorovMathlib.Complexity.Incompressibility
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional incompressibility of finite binary blocks

The conditional prefix complexity of a finite binary word controls the
complexity of every initial segment of that word. The difference between
the full length and a prefix length can be supplied literally, paying
only a logarithmic self-delimiting overhead. A counting argument then
selects one word of any prescribed length that is incompressible in
an arbitrary finite context, simultaneously at all its prefixes.

The estimates use the oracle-relative conditional string chain rule and
are uniform over all words and finite contexts once the oracle is fixed.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, equation (31) and Lemma 11.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

/-- Decode a pair of finite binary words and concatenate the entries.
The operation is used in the finite block coding of N. Lutz,
Section 6, equation (31). -/
private def concatenateDecodedPair (s : BitString) : BitString :=
  decodeFirst s ++ decodeSecond s

/-- Decoding and concatenating two finite binary words is computable.
N. Lutz, Section 6, finite-word information coding. -/
private theorem concatenateDecodedPair_computable :
    Computable concatenateDecodedPair := by
  have happend : Computable₂
      (fun (u v : BitString) => u ++ v) :=
    Primrec.list_append.to_comp
  have h := happend.comp decodeFirst_computable decodeSecond_computable
  exact h.of_eq (fun _ => rfl)

/-- Concatenation recovers the original entries of a pair code.
N. Lutz, Section 6, finite-word information coding. -/
private theorem concatenateDecodedPair_pair (u v : BitString) :
    concatenateDecodedPair (pairCode u v) = u ++ v := by
  simp only [concatenateDecodedPair, decodeFirst_pairCode,
    decodeSecond_pairCode]

/-- A single oracle-dependent constant bounds the conditional complexity
of a concatenation by that of an encoded pair. The constant does not
depend on the condition or either finite word.
N. Lutz, Section 6, equation (31); Lutz–Lutz (2018), string coding. -/
theorem oraclePrefixComplexityNat_concat_le_pair (B : Set ℕ) :
    ∃ c : ℕ, ∀ context u v : BitString,
      oraclePrefixComplexityNat B (u ++ v) context ≤
        oraclePrefixComplexityNat B (pairCode u v) context + c := by
  obtain ⟨c, hc⟩ :=
    oracle_output_map_le B concatenateDecodedPair
      concatenateDecodedPair_computable
  refine ⟨c, ?_⟩
  intro context u v
  have h := hc (pairCode u v) context
  rw [concatenateDecodedPair_pair] at h
  exact h

/-- The oracle-relative prefix chain rule, expressed using the
natural-valued conditional complexity rather than extended naturals.
The context of the second word contains the first word and the exact
complexity of the first word; the chain constant is uniform.
Lutz–Lutz (2018), conditional string chain rule;
N. Lutz, Section 6, equation (31). -/
theorem oraclePrefixComplexityNat_pair_chain_upper (B : Set ℕ) :
    ∃ c : ℕ, ∀ context u v : BitString,
      oraclePrefixComplexityNat B (pairCode u v) context ≤
        oraclePrefixComplexityNat B u context +
          oraclePrefixComplexityNat B v
            (Kolmogorov.prefixCondComplexityContext context u
              (oraclePrefixComplexityNat B u context)) + c := by
  obtain ⟨c, hc⟩ := oracle_chain_upper B
  refine ⟨c, ?_⟩
  intro context u v
  have h := hc context u v
  have hcontext :
      (oraclePrefixComplexity B u context).toNat =
        oraclePrefixComplexityNat B u context := rfl
  rw [hcontext] at h
  have hCast :
      (oraclePrefixComplexityNat B (pairCode u v) context : ENat) ≤
        (oraclePrefixComplexityNat B u context : ENat) +
          (oraclePrefixComplexityNat B v
            (Kolmogorov.prefixCondComplexityContext context u
              (oraclePrefixComplexityNat B u context)) : ENat) +
          (c : ENat) := by
    rw [oraclePrefixComplexity_coe B (pairCode u v) context,
      oraclePrefixComplexity_coe B u context,
      oraclePrefixComplexity_coe B v
        (Kolmogorov.prefixCondComplexityContext context u
          (oraclePrefixComplexityNat B u context))]
    exact h
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hCast)

/-- Combining pair decoding and the conditional prefix chain rule
gives an upper bound for concatenation, uniformly in both pieces
and the original context.
N. Lutz, Section 6, equation (31);
Lutz–Lutz (2018), conditional string chain rule. -/
theorem oraclePrefixComplexityNat_concat_chain_upper (B : Set ℕ) :
    ∃ c : ℕ, ∀ context u v : BitString,
      oraclePrefixComplexityNat B (u ++ v) context ≤
        oraclePrefixComplexityNat B u context +
          oraclePrefixComplexityNat B v
            (Kolmogorov.prefixCondComplexityContext context u
              (oraclePrefixComplexityNat B u context)) + c := by
  obtain ⟨cMap, hMap⟩ :=
    oraclePrefixComplexityNat_concat_le_pair B
  obtain ⟨cChain, hChain⟩ :=
    oraclePrefixComplexityNat_pair_chain_upper B
  refine ⟨cMap + cChain, ?_⟩
  intro context u v
  have hLeft := hMap context u v
  have hRight := hChain context u v
  omega

/-- The logarithmic size of a suffix is bounded by the logarithmic
size of the entire concatenation, with an offset valid at length zero.
N. Lutz, Section 6, the self-delimiting block-length cost. -/
private theorem conditionalBlock_log_suffix_le
    (u v : BitString) :
    Real.logb 2 ((v.length : ℝ) + 1) ≤
      Real.logb 2 (((u ++ v).length : ℝ) + 2) := by
  have hNat : v.length + 1 ≤ (u ++ v).length + 2 := by
    simp only [List.length_append]
    omega
  have hReal :
      (v.length : ℝ) + 1 ≤
        ((u ++ v).length : ℝ) + 2 := by
    exact_mod_cast hNat
  exact Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (v.length : ℝ) + 1)
    hReal

/-- The last word of a conditional prefix chain can be described
literally, independently of the preceding word and original context.
The length header is absorbed by the logarithm of the total length.
N. Lutz, Section 6, equation (31);
Lutz–Lutz (2018), literal conditional coding. -/
theorem oraclePrefixComplexityNat_chain_literal (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ context u v : BitString,
        (oraclePrefixComplexityNat B v
          (Kolmogorov.prefixCondComplexityContext context u
            (oraclePrefixComplexityNat B u context)) : ℝ) ≤
          (v.length : ℝ) +
            C * Real.logb 2 (((u ++ v).length : ℝ) + 2) + C := by
  obtain ⟨cLiteral, hLiteral⟩ :=
    oraclePrefixComplexityNat_le_length_add_log B
  let C : ℝ := 2 + |cLiteral|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro context u v
  let L : ℝ := Real.logb 2 (((u ++ v).length : ℝ) + 2)
  have hLog : 0 ≤ L := by
    dsimp [L]
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    have hNat :
        (0 : ℝ) ≤ ((u ++ v).length : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hNat]
  have hSmaller :
      Real.logb 2 ((v.length : ℝ) + 1) ≤ L := by
    exact conditionalBlock_log_suffix_le u v
  have hLiteralAt :
      (oraclePrefixComplexityNat B v
        (Kolmogorov.prefixCondComplexityContext context u
          (oraclePrefixComplexityNat B u context)) : ℝ) ≤
        (v.length : ℝ) +
          2 * Real.logb 2 ((v.length : ℝ) + 1) + cLiteral := by
    exact hLiteral v
      (Kolmogorov.prefixCondComplexityContext context u
        (oraclePrefixComplexityNat B u context))
  have hCoeff : (2 : ℝ) ≤ C := by
    dsimp [C]
    have hAbs : 0 ≤ |cLiteral| := abs_nonneg cLiteral
    linarith only [hAbs]
  have hConst : cLiteral ≤ C := by
    dsimp [C]
    have hAbs := le_abs_self cLiteral
    linarith only [hAbs]
  have hLogScaled :
      2 * Real.logb 2 ((v.length : ℝ) + 1) ≤ 2 * L :=
    mul_le_mul_of_nonneg_left hSmaller (by norm_num)
  have hCoeffScaled : 2 * L ≤ C * L :=
    mul_le_mul_of_nonneg_right hCoeff hLog
  change
    (oraclePrefixComplexityNat B v
      (Kolmogorov.prefixCondComplexityContext context u
        (oraclePrefixComplexityNat B u context)) : ℝ) ≤
      (v.length : ℝ) + C * L + C
  linarith only [hLiteralAt, hLogScaled, hCoeffScaled, hConst]

/-- A concatenated word has a prefix description consisting of a
conditional description of the first piece and literal bits of the
second piece, with a logarithmic overhead and one constant uniform
in the original context and both pieces.
N. Lutz, Section 6, equation (31); Lutz–Lutz (2018), chain coding. -/
theorem oraclePrefixComplexityNat_concat_literal (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ context u v : BitString,
        (oraclePrefixComplexityNat B (u ++ v) context : ℝ) ≤
          (oraclePrefixComplexityNat B u context : ℝ) +
            (v.length : ℝ) +
            C * Real.logb 2 (((u ++ v).length : ℝ) + 2) + C := by
  obtain ⟨cChain, hChain⟩ :=
    oraclePrefixComplexityNat_concat_chain_upper B
  obtain ⟨C₀, hC₀, hLiteral⟩ :=
    oraclePrefixComplexityNat_chain_literal B
  let C : ℝ := C₀ + (cChain : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg hC₀ (Nat.cast_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro context u v
  let L : ℝ := Real.logb 2 (((u ++ v).length : ℝ) + 2)
  have hNat : (0 : ℝ) ≤ ((u ++ v).length : ℝ) :=
    Nat.cast_nonneg _
  have hLog : 0 ≤ L := by
    dsimp [L]
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    linarith only [hNat]
  have hChainReal :
      (oraclePrefixComplexityNat B (u ++ v) context : ℝ) ≤
        (oraclePrefixComplexityNat B u context : ℝ) +
          (oraclePrefixComplexityNat B v
            (Kolmogorov.prefixCondComplexityContext context u
              (oraclePrefixComplexityNat B u context)) : ℝ) +
          (cChain : ℝ) := by
    exact_mod_cast hChain context u v
  have hLiteralAt :
      (oraclePrefixComplexityNat B v
        (Kolmogorov.prefixCondComplexityContext context u
          (oraclePrefixComplexityNat B u context)) : ℝ) ≤
        (v.length : ℝ) + C₀ * L + C₀ := by
    exact hLiteral context u v
  have hTerm : 0 ≤ (cChain : ℝ) * L :=
    mul_nonneg (Nat.cast_nonneg _) hLog
  have hExpand :
      C * L + C =
        C₀ * L + C₀ + (cChain : ℝ) +
          (cChain : ℝ) * L := by
    dsimp [C]
    ring
  change
    (oraclePrefixComplexityNat B (u ++ v) context : ℝ) ≤
      (oraclePrefixComplexityNat B u context : ℝ) +
        (v.length : ℝ) + C * L + C
  linarith only [hChainReal, hLiteralAt, hTerm, hExpand]

/-- Describing the remainder of a finite word literally bounds
the total conditional complexity by that of any prefix plus
the number of remaining bits and a logarithmic overhead.
The constant is fixed before all contexts, words and prefix lengths.
N. Lutz, Section 6, equation (31), finite prefix loss. -/
theorem oraclePrefixComplexityNat_prefix_extension_bound
    (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (context v : BitString) (t : ℕ), t ≤ v.length →
        (oraclePrefixComplexityNat B v context : ℝ) ≤
          (oraclePrefixComplexityNat B (v.take t) context : ℝ) +
            ((v.length : ℝ) - (t : ℝ)) +
            C * Real.logb 2 ((v.length : ℝ) + 2) + C := by
  obtain ⟨C, hC, hConcat⟩ :=
    oraclePrefixComplexityNat_concat_literal B
  refine ⟨C, hC, ?_⟩
  intro context v t ht
  have hAppend : v.take t ++ v.drop t = v :=
    List.take_append_drop t v
  have hDropNat : (v.drop t).length = v.length - t := by
    simp
  have hDropReal :
      ((v.drop t).length : ℝ) =
        (v.length : ℝ) - (t : ℝ) := by
    rw [hDropNat, Nat.cast_sub ht]
  have hBound := hConcat context (v.take t) (v.drop t)
  rw [hAppend] at hBound
  rw [hDropReal] at hBound
  exact hBound

/-- A lower bound for the complexity of a complete word gives
a lower bound for each of its prefixes, after paying its possible
complexity deficiency and a uniform logarithmic coding cost.
N. Lutz, Section 6, equation (31) and Lemma 11. -/
theorem oraclePrefixComplexityNat_prefix_loss (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (context v : BitString) (t : ℕ), t ≤ v.length →
        (t : ℝ) -
            C * Real.logb 2 ((v.length : ℝ) + 2) - C ≤
          (oraclePrefixComplexityNat B (v.take t) context : ℝ) +
            ((v.length : ℝ) -
              (oraclePrefixComplexityNat B v context : ℝ)) := by
  obtain ⟨C, hC, hExtension⟩ :=
    oraclePrefixComplexityNat_prefix_extension_bound B
  refine ⟨C, hC, ?_⟩
  intro context v t ht
  have hBound := hExtension context v t ht
  linarith only [hBound]

/-- At every prescribed length, there is a finite word with
conditional prefix complexity at least its length, for any
oracle and any finite condition.
N. Lutz, Section 6, equation (31); incompressibility counting. -/
theorem exists_oracle_incompressible_word
    (B : Set ℕ) (context : BitString) (ell : ℕ) :
    ∃ v : BitString,
      v.length = ell ∧
      ell ≤ oraclePrefixComplexityNat B v context := by
  obtain ⟨v, hvLength, hvComplexity⟩ :=
    Kolmogorov.exists_incompressible_string
      (optimalOraclePrefix B) context ell
  have hCast :
      (ell : ENat) ≤
        (oraclePrefixComplexityNat B v context : ENat) := by
    rw [oraclePrefixComplexity_coe B v context]
    exact hvComplexity
  refine ⟨v, hvLength, ?_⟩
  exact ENat.natCast_le_natCast.mp hCast

/-- Every oracle and finite condition admit a block of any prescribed length
whose conditional prefix complexity is at least its length, while every
prefix of the same block has only a uniform logarithmic deficiency.
N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, equation (31) and Lemma 11. -/
theorem exists_oracle_incompressible_block (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (context : BitString) (ell : ℕ),
        ∃ v : BitString,
          v.length = ell ∧
          ell ≤ oraclePrefixComplexityNat B v context ∧
          ∀ t : ℕ, t ≤ ell →
            (t : ℝ) -
                C * Real.logb 2 ((ell : ℝ) + 2) - C ≤
              (oraclePrefixComplexityNat B (v.take t) context : ℝ) := by
  obtain ⟨C, hC, hPrefix⟩ :=
    oraclePrefixComplexityNat_prefix_loss B
  refine ⟨C, hC, ?_⟩
  intro context ell
  obtain ⟨v, hvLength, hvComplexity⟩ :=
    exists_oracle_incompressible_word B context ell
  refine ⟨v, hvLength, hvComplexity, ?_⟩
  intro t ht
  have htLength : t ≤ v.length := by
    simpa only [hvLength] using ht
  have hPrefixAt := hPrefix context v t htLength
  rw [hvLength] at hPrefixAt
  have hComplexityReal :
      (ell : ℝ) ≤
        (oraclePrefixComplexityNat B v context : ℝ) := by
    exact_mod_cast hvComplexity
  linarith only [hPrefixAt, hComplexityReal]

end Kolmogorov.PointToSet
