/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedComplexity

/-!
# Conditional string chain rules with a fixed oracle

The staged conditional prefix chain inequalities are expressed in an
arbitrary finite-string context. Removing or restoring the staged
complexity value uses computable context transformations; the resulting
constants depend on the fixed oracle but not on the strings.

See Lutz–Stull (2020), Lemma 2.6.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- The natural-number form of the upper conditional prefix chain rule
in an arbitrary condition. See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedOracleChainUpperNat (A : Set ℕ) :
    ∃ a : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexityNat A (pairCode v u) z ≤
        oraclePrefixComplexityNat A v z +
          oraclePrefixComplexityNat A u
            (Kolmogorov.prefixCondComplexityContext z v
              (oraclePrefixComplexityNat A v z)) + a := by
  obtain ⟨a, ha⟩ := oracle_chain_upper A
  refine ⟨a, ?_⟩
  intro z v u
  have h :
      (oraclePrefixComplexityNat A (pairCode v u) z : ENat) ≤
        (oraclePrefixComplexityNat A v z : ENat) +
        (oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexityNat A v z)) : ENat) +
          (a : ENat) := by
    rw [oraclePrefixComplexity_coe A (pairCode v u) z,
      oraclePrefixComplexity_coe A v z,
      oraclePrefixComplexity_coe A u
        (Kolmogorov.prefixCondComplexityContext z v
          (oraclePrefixComplexityNat A v z))]
    exact ha z v u
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using h)

/-- The natural-number form of the lower conditional prefix chain rule
in an arbitrary condition. See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedOracleChainLowerNat (A : Set ℕ) :
    ∃ b : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexityNat A v z +
        oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexityNat A v z)) ≤
        oraclePrefixComplexityNat A (pairCode v u) z + b := by
  obtain ⟨b, hb⟩ := oracle_chain_lower A
  refine ⟨b, ?_⟩
  intro z v u
  let k := oraclePrefixComplexityNat A v z
  have hk : (k : ENat) = oraclePrefixComplexity A v z :=
    oraclePrefixComplexity_coe A v z
  have h := hb z v u k hk
  have hcast :
      ((k + oraclePrefixComplexityNat A u
        (Kolmogorov.prefixCondComplexityContext z v k) : ℕ) : ENat) ≤
        ((oraclePrefixComplexityNat A (pairCode v u) z + b : ℕ) : ENat) := by
    calc
      ((k + oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v k) : ℕ) : ENat) =
          (k : ENat) + oraclePrefixComplexity A u
            (Kolmogorov.prefixCondComplexityContext z v k) := by
        simp only [Nat.cast_add, oraclePrefixComplexity_coe]
      _ ≤ oraclePrefixComplexity A (pairCode v u) z + (b : ENat) := h
      _ = ((oraclePrefixComplexityNat A (pairCode v u) z + b : ℕ) : ENat) := by
        simp only [Nat.cast_add, oraclePrefixComplexity_coe]
  exact ENat.natCast_le_natCast.mp hcast

/-- A computable pairing of two computable string transformations
is computable. See the effective string coding in
Lutz–Stull (2020), Lemma 2.6. -/
private theorem computablePairCode
    {α : Type*} [Primcodable α]
    (f g : α → BitString)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a : α => pairCode (f a) (g a)) := by
  have hargs : Computable (fun a : α => (f a, g a)) :=
    hf.pair hg
  have hout := pairCode_computable.comp hargs
  exact hout

/-- A computable triple of conditional-data transformations produces
a computable staged prefix context. See Lutz–Stull (2020),
Lemma 2.6. -/
private theorem computableStagedContext
    {α : Type*} [Primcodable α]
    (f g : α → BitString) (h : α → ℕ)
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a : α =>
      Kolmogorov.prefixCondComplexityContext (f a) (g a) (h a)) := by
  have hpair : Computable (fun a : α => (f a, g a)) :=
    hf.pair hg
  have hargs : Computable (fun a : α => ((f a, g a), h a)) :=
    hpair.pair hh
  have hout := Kolmogorov.prefixCondComplexityContext_computable.comp hargs
  exact hout

/-- The condition obtained by deleting the staged complexity value
from prefixCondComplexityContext is computable. See Lutz–Stull
(2020), Lemma 2.6. -/
private def advisedContextWithoutLength (w : BitString) : BitString :=
  pairCode (decodeFirst w) (decodeFirst (decodeSecond w))

/-- Removing the staged complexity value from a conditional context
is a computable operation. See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedContextWithoutLength_computable :
    Computable advisedContextWithoutLength := by
  have hsecond : Computable
      (fun w : BitString => decodeFirst (decodeSecond w)) :=
    decodeFirst_computable.comp decodeSecond_computable
  have hresult := computablePairCode
    decodeFirst (fun w : BitString => decodeFirst (decodeSecond w))
    decodeFirst_computable hsecond
  exact hresult

/-- The condition containing both the original context and the
self-delimiting complexity value computes the staged context.
See Lutz–Stull (2020), Lemma 2.6. -/
private def advisedContextWithLength (w : BitString) : BitString :=
  Kolmogorov.prefixCondComplexityContext
    (decodeFirst (decodeFirst w))
    (decodeSecond (decodeFirst w))
    (decodeBits (decodeSecond w))

/-- Reconstructing a staged conditional context from its three
self-delimiting fields is computable. See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedContextWithLength_computable :
    Computable advisedContextWithLength := by
  have hfirst : Computable
      (fun w : BitString => decodeFirst (decodeFirst w)) :=
    decodeFirst_computable.comp decodeFirst_computable
  have hsecond : Computable
      (fun w : BitString => decodeSecond (decodeFirst w)) :=
    decodeSecond_computable.comp decodeFirst_computable
  have hthird : Computable
      (fun w : BitString => decodeBits (decodeSecond w)) :=
    decodeBits_computable.comp decodeSecond_computable
  have hresult := computableStagedContext
    (fun w : BitString => decodeFirst (decodeFirst w))
    (fun w : BitString => decodeSecond (decodeFirst w))
    (fun w : BitString => decodeBits (decodeSecond w))
    hfirst hsecond hthird
  exact hresult

/-- Removing the self-delimiting complexity value from a staged
conditional context leaves the original context and first string.
See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedContextWithoutLength_stage
    (z v : BitString) (k : ℕ) :
    advisedContextWithoutLength
      (Kolmogorov.prefixCondComplexityContext z v k) =
        pairCode z v := by
  simp [advisedContextWithoutLength,
    Kolmogorov.prefixCondComplexityContext,
    decodeFirst_pairCode, decodeSecond_pairCode]

/-- The context made from the original condition, first string, and
self-delimiting complexity value reconstructs the staged context.
See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedContextWithLength_pair
    (z v : BitString) (k : ℕ) :
    advisedContextWithLength (pairCode (pairCode z v) (natBits k)) =
      Kolmogorov.prefixCondComplexityContext z v k := by
  have hk : decodeBits (natBits k) = k := by
    simp [natBits]
  simp [advisedContextWithLength,
    Kolmogorov.prefixCondComplexityContext,
    decodeFirst_pairCode, decodeSecond_pairCode, hk]

/-- Recovering a finite advice string from a conditional program costs
at most the complexity of that advice, with a constant independent of
all three strings. This is stronger than the logarithmic-overhead
form in Lutz–Stull (2020), Lemma 3.3. -/
theorem oracle_recover_advice
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (σ u v : BitString),
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (pairCode v σ) +
          oraclePrefixComplexityNat A σ v + c := by
  obtain ⟨a, hup⟩ := advisedOracleChainUpperNat A
  obtain ⟨cproj, hproj⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cstage, hstage⟩ :=
    oracle_condition_map_le A advisedContextWithoutLength
      advisedContextWithoutLength_computable
  refine ⟨a + cproj + cstage, ?_⟩
  intro σ u v
  let k := oraclePrefixComplexityNat A σ v
  let stage := Kolmogorov.prefixCondComplexityContext v σ k
  have hpair :
      oraclePrefixComplexityNat A (pairCode σ u) v ≤
        k + oraclePrefixComplexityNat A u stage + a := by
    simpa only [k, stage] using hup v σ u
  have hstage' :
      oraclePrefixComplexityNat A u stage ≤
        oraclePrefixComplexityNat A u (pairCode v σ) + cstage := by
    simpa only [stage, advisedContextWithoutLength_stage] using
      hstage u stage
  have hproj' :
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A (pairCode σ u) v + cproj := by
    simpa only [decodeSecond_pairCode] using
      hproj (pairCode σ u) v
  omega

/-- The natural-number upper string chain rule in an arbitrary context.
See Lutz–Stull (2020), Lemma 2.6. -/
private theorem oracle_string_chain_in_context_upper_nat
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z v u : BitString),
      oraclePrefixComplexityNat A (pairCode v u) z ≤
        oraclePrefixComplexityNat A v z +
          oraclePrefixComplexityNat A u (pairCode z v) + c := by
  obtain ⟨a, hup⟩ := advisedOracleChainUpperNat A
  obtain ⟨cfrom, hfrom⟩ :=
    oracle_condition_map_le A advisedContextWithoutLength
      advisedContextWithoutLength_computable
  refine ⟨a + cfrom, ?_⟩
  intro z v u
  let k := oraclePrefixComplexityNat A v z
  let stage := Kolmogorov.prefixCondComplexityContext z v k
  have hupper :
      oraclePrefixComplexityNat A (pairCode v u) z ≤
        k + oraclePrefixComplexityNat A u stage + a := by
    simpa only [k, stage] using hup z v u
  have hfrom' :
      oraclePrefixComplexityNat A u stage ≤
        oraclePrefixComplexityNat A u (pairCode z v) + cfrom := by
    simpa only [stage, advisedContextWithoutLength_stage] using
      hfrom u stage
  omega

/-- The natural-number lower string chain rule in an arbitrary context,
with the complexity of the first string paid as a separate term.
See Lutz–Stull (2020), Lemma 2.6. -/
private theorem oracle_string_chain_in_context_lower_nat
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z v u : BitString),
      oraclePrefixComplexityNat A v z +
          oraclePrefixComplexityNat A u (pairCode z v) ≤
        oraclePrefixComplexityNat A (pairCode v u) z +
          oracleNatComplexity A (oraclePrefixComplexityNat A v z) + c := by
  obtain ⟨blo, hlo⟩ := advisedOracleChainLowerNat A
  obtain ⟨crem, hrem⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cto, hto⟩ :=
    oracle_condition_map_le A advisedContextWithLength
      advisedContextWithLength_computable
  refine ⟨blo + crem + cto, ?_⟩
  intro z v u
  let k := oraclePrefixComplexityNat A v z
  let stage := Kolmogorov.prefixCondComplexityContext z v k
  have hlower :
      k + oraclePrefixComplexityNat A u stage ≤
        oraclePrefixComplexityNat A (pairCode v u) z + blo := by
    simpa only [k, stage] using hlo z v u
  have hremove :
      oraclePrefixComplexityNat A u (pairCode z v) ≤
        oraclePrefixComplexityNat A u
          (pairCode (pairCode z v) (natBits k)) +
        oracleNatComplexity A k + crem := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hrem u (pairCode z v) (natBits k)
  have hto' :
      oraclePrefixComplexityNat A u
          (pairCode (pairCode z v) (natBits k)) ≤
        oraclePrefixComplexityNat A u stage + cto := by
    simpa only [advisedContextWithLength_pair] using
      hto u (pairCode (pairCode z v) (natBits k))
  have hbound :
      k + oraclePrefixComplexityNat A u (pairCode z v) ≤
        oraclePrefixComplexityNat A (pairCode v u) z +
          oracleNatComplexity A k + (blo + crem + cto) := by
    omega
  simpa only [k] using hbound

/-- The two-sided conditional string chain rule in an arbitrary
condition: the second string is conditioned on the pair of the original
condition and the first string. The lower error is twice the logarithm
of the first conditional complexity. See Lutz–Stull (2020), Lemma 2.6. -/
theorem oracle_string_chain_in_context (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z v u : BitString),
      ((oraclePrefixComplexityNat A (pairCode v u) z : ℝ) ≤
        (oraclePrefixComplexityNat A v z : ℝ) +
          (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) + c) ∧
      ((oraclePrefixComplexityNat A v z : ℝ) +
        (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) ≤
          (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) +
            2 * Real.logb 2
              ((oraclePrefixComplexityNat A v z : ℝ) + 1) + c) := by
  obtain ⟨cup, hup⟩ := oracle_string_chain_in_context_upper_nat A
  obtain ⟨clo, hlo⟩ := oracle_string_chain_in_context_lower_nat A
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  let c : ℝ := ((cup + clo : ℕ) : ℝ) + max clog 0
  refine ⟨c, ?_⟩
  intro z v u
  let k := oraclePrefixComplexityNat A v z
  have hupperNat :=
    hup z v u
  have hlowerNat :=
    hlo z v u
  have hupperReal :
      (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) ≤
        (oraclePrefixComplexityNat A v z : ℝ) +
          (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) +
          (cup : ℝ) := by
    exact_mod_cast hupperNat
  have hlowerReal :
      (oraclePrefixComplexityNat A v z : ℝ) +
          (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) +
          (oracleNatComplexity A k : ℝ) + (clo : ℝ) := by
    exact_mod_cast hlowerNat
  have hlog' :
      (oracleNatComplexity A k : ℝ) ≤
        2 * Real.logb 2 ((k : ℝ) + 1) + clog :=
    hlog k
  have hconstUpper : (cup : ℝ) ≤ c := by
    dsimp [c]
    push_cast
    have hlo0 : (0 : ℝ) ≤ (clo : ℝ) := Nat.cast_nonneg _
    linarith [le_max_right clog 0]
  have hconstLower : (clo : ℝ) + clog ≤ c := by
    dsimp [c]
    push_cast
    have hup0 : (0 : ℝ) ≤ (cup : ℝ) := Nat.cast_nonneg _
    linarith [le_max_left clog 0]
  constructor
  · calc
      (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) ≤
          (oraclePrefixComplexityNat A v z : ℝ) +
            (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) +
            (cup : ℝ) := hupperReal
      _ ≤
          (oraclePrefixComplexityNat A v z : ℝ) +
            (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) + c := by
        linarith [hconstUpper]
  · calc
      (oraclePrefixComplexityNat A v z : ℝ) +
          (oraclePrefixComplexityNat A u (pairCode z v) : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) +
          (oracleNatComplexity A k : ℝ) + (clo : ℝ) := hlowerReal
      _ ≤
          (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) +
            2 * Real.logb 2 ((oraclePrefixComplexityNat A v z : ℝ) + 1) +
            ((clo : ℝ) + clog) := by
        dsimp only [k] at hlog'
        linarith [hlog']
      _ ≤
          (oraclePrefixComplexityNat A (pairCode v u) z : ℝ) +
            2 * Real.logb 2 ((oraclePrefixComplexityNat A v z : ℝ) + 1) + c := by
        linarith [hconstLower]

end Kolmogorov.PointToSet
