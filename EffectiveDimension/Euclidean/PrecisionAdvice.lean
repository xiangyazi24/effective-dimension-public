/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import KolmogorovMathlib.Prefix.OptimalExistence
import KolmogorovMathlib.Prefix.Properties.StableAliasesSUVTheorem

/-! # Precision headers and finite binary advice

Encode the two precision parameters by one natural-number header. A literal payload of
length `m` costs at most `m + 2 log₂(m+1) + O(1)` beyond the complexity of the header.
The output and conditional transfer inequalities do not choose an approximant or
assert any geometric reconstruction; a client supplies a computable reconstruction.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A paired precision header followed by binary reconstruction advice. -/
def precisionAdvice (base increment : ℕ) (payload : BitString) : BitString :=
  pairCode (natBits (Nat.pair base increment)) payload

/-- Recover the two precision parameters and the payload. -/
def decodePrecisionAdvice (w : BitString) : (ℕ × ℕ) × BitString :=
  (Nat.unpair (decodeBits (decodeFirst w)), decodeSecond w)

/-- Decoding the precision parameters and the payload from advice is computable. -/
theorem decodePrecisionAdvice_computable : Computable decodePrecisionAdvice :=
  (Computable.unpair.comp (decodeBits_computable.comp decodeFirst_computable)).pair
    decodeSecond_computable

/-- Decoding the advice built from two precision parameters and a payload returns exactly
those parameters and that payload. -/
@[simp] theorem decodePrecisionAdvice_precisionAdvice
    (base increment : ℕ) (payload : BitString) :
    decodePrecisionAdvice (precisionAdvice base increment payload) =
    ((base, increment), payload) := by
  simp only [decodePrecisionAdvice, precisionAdvice, decodeFirst_pairCode, decodeSecond_pairCode]
  have h : decodeBits (natBits (Nat.pair base increment)) = Nat.pair base increment :=
    decodeBits_natBits _
  rw [h, Nat.unpair_pair]

/-- Use any ordinary optimal prefix machine as an admissible oracle machine.
This gives the literal-length bound with no new decoder. -/
private theorem oracleLiteralLengthBound (A : Set ℕ) :
    ∃ c : ℕ, ∀ w y : BitString,
      oraclePrefixComplexityNat A w y ≤
        w.length + 2 * (Nat.bits w.length).length + c := by
  obtain ⟨U, hU⟩ := exists_isOptimalPrefixConditional
  have hpart : PartrecIn {charOracle A} U := hU.1.1.partrecIn
  have hdec : IsDecompressorIn (charOracle A) U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mpr hpart
  obtain ⟨c₀, hc₀⟩ := (exists_optimalOraclePrefix_spec A).2.2 U hdec hU.1.2
  obtain ⟨c₁, hc₁⟩ := KPPlain_le_length_add_log U hU
  obtain ⟨c₂, hc₂⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  refine ⟨c₀ + c₁ + c₂, fun w y => ?_⟩
  have hb : (oraclePrefixComplexityNat A w [] : ENat) ≤
      ((w.length + 2 * (Nat.bits w.length).length + (c₀ + c₁) : ℕ) : ENat) := by
    rw [oraclePrefixComplexity_coe]
    calc
      oraclePrefixComplexity A w [] ≤ KPPlain U w + (c₀ : ENat) := hc₀ w []
      _ ≤ _ := by
        have := add_le_add_right (hc₁ w) (c₀ : ENat)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc, add_comm,
          add_left_comm] using this
  have hb' := ENat.natCast_le_natCast.mp hb
  have hy := hc₂ w y
  omega

/-- The exact pair-header complexity, with the coefficient 2 in the log term. -/
theorem oracle_precisionAdvice_le (A : Set ℕ) :
    ∃ C : ℝ, ∀ (base increment : ℕ) (payload : BitString),
      (oracleComplexity A (precisionAdvice base increment payload) : ℝ) ≤
        (oracleNatComplexity A (Nat.pair base increment) : ℝ) +
          (payload.length : ℝ) + 2 * Real.logb 2 ((payload.length : ℝ) + 1) + C := by
  obtain ⟨c₀, hc₀⟩ := oracle_string_chain_quantitative A
  obtain ⟨c₁, hc₁⟩ := oracleLiteralLengthBound A
  refine ⟨c₀ + c₁ + 2, ?_⟩
  intro base increment payload
  have hpair := (hc₀ (natBits (Nat.pair base increment)) payload).1
  have hcast :
      (oraclePrefixComplexityNat A payload (natBits (Nat.pair base increment)) : ℝ) ≤
        (payload.length : ℝ) + 2 * ((Nat.bits payload.length).length : ℝ) + c₁ := by
    exact_mod_cast hc₁ payload (natBits (Nat.pair base increment))
  have hlog := length_bits_le_logb_add_one payload.length
  change (oracleComplexity A (precisionAdvice base increment payload) : ℝ) ≤
    (oracleComplexity A (natBits (Nat.pair base increment)) : ℝ) +
      (payload.length : ℝ) + 2 * Real.logb 2 ((payload.length : ℝ) + 1) + (c₀ + c₁ + 2)
  unfold precisionAdvice
  linarith

/-- Producing the computably reconstructed string from the advice costs only
the header, the literal payload allowance and a fixed constant. -/
theorem oracle_precisionAdvice_output_le (A : Set ℕ)
    (f : (ℕ × ℕ) × BitString → BitString) (hf : Computable f) :
    ∃ C : ℝ, ∀ (base increment : ℕ) (payload ctx : BitString),
      (oraclePrefixComplexityNat A (f ((base, increment), payload)) ctx : ℝ) ≤
        (oracleNatComplexity A (Nat.pair base increment) : ℝ) +
          (payload.length : ℝ) + 2 * Real.logb 2 ((payload.length : ℝ) + 1) + C := by
  obtain ⟨c, hc⟩ := oracle_precisionAdvice_le A
  obtain ⟨d, hd⟩ := oracle_output_map_le A (f ∘ decodePrecisionAdvice)
    (hf.comp decodePrecisionAdvice_computable)
  obtain ⟨e, he⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  refine ⟨c + d + e, ?_⟩
  intro base increment payload ctx
  let w := precisionAdvice base increment payload
  have hm : oraclePrefixComplexityNat A (f ((base, increment), payload)) ctx ≤
      oracleComplexity A w + d + e := by
    have h₁ := he (f ((base, increment), payload)) ctx
    have h₂ : oraclePrefixComplexityNat A (f ((base, increment), payload)) [] ≤
        oracleComplexity A w + d := by
      simpa only [w, Function.comp_def, oracleComplexity, decodePrecisionAdvice_precisionAdvice] using hd w []
    omega
  have hcast : (oraclePrefixComplexityNat A (f ((base, increment), payload)) ctx : ℝ) ≤
      (oracleComplexity A w : ℝ) + d + e := by exact_mod_cast hm
  have hb := hc base increment payload
  change (oracleComplexity A w : ℝ) ≤ _ at hb
  linarith

/-- Removing the advice after computable condition reconstruction costs only
the exact paired header complexity, literal payload allowance and a constant.
The old condition `v` is still available to the reconstruction. -/
theorem oracle_precisionAdvice_remove_condition_le (A : Set ℕ)
    (f : BitString → ((ℕ × ℕ) × BitString) → BitString)
    (hf : Computable (fun p : BitString × ((ℕ × ℕ) × BitString) => f p.1 p.2)) :
    ∃ C : ℝ, ∀ (base increment : ℕ) (payload u v : BitString),
      (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oraclePrefixComplexityNat A u (f v ((base, increment), payload)) : ℝ) +
          (oracleNatComplexity A (Nat.pair base increment) : ℝ) +
          (payload.length : ℝ) + 2 * Real.logb 2 ((payload.length : ℝ) + 1) + C := by
  let g : BitString → BitString :=
    fun z => f (decodeFirst z) (decodePrecisionAdvice (decodeSecond z))
  have hg : Computable g :=
    hf.comp (decodeFirst_computable.pair
      (decodePrecisionAdvice_computable.comp decodeSecond_computable))
  obtain ⟨c, hc⟩ := oracle_precisionAdvice_le A
  obtain ⟨d, hd⟩ := oracle_condition_map_le A g hg
  obtain ⟨e, he⟩ := oracle_conditional_remove_short_info A
  refine ⟨c + d + e, ?_⟩
  intro base increment payload u v
  let w := precisionAdvice base increment payload
  have hm : oraclePrefixComplexityNat A u v ≤
      oraclePrefixComplexityNat A u (f v ((base, increment), payload)) +
        oracleComplexity A w + d + e := by
    have h₁ := he u v w
    have h₂ : oraclePrefixComplexityNat A u (pairCode v w) ≤
        oraclePrefixComplexityNat A u (f v ((base, increment), payload)) + d := by
      simpa only [g, w, decodeFirst_pairCode, decodeSecond_pairCode, decodePrecisionAdvice_precisionAdvice] using hd u (pairCode v w)
    omega
  have hcast : (oraclePrefixComplexityNat A u v : ℝ) ≤
      (oraclePrefixComplexityNat A u (f v ((base, increment), payload)) : ℝ) +
        (oracleComplexity A w : ℝ) + d + e := by exact_mod_cast hm
  have hb := hc base increment payload
  change (oracleComplexity A w : ℝ) ≤ _ at hb
  linarith

/-- Computable postprocessing may also read the unchanged condition. -/
theorem oracle_output_context_map_le (A : Set ℕ)
    (f : BitString → BitString → BitString)
    (hf : Computable (fun z : BitString × BitString => f z.1 z.2)) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat A (f x y) y ≤
        oraclePrefixComplexityNat A x y + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pr => (U pr).map (fun w => f w pr.2)
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mp hU.1
  have hpost : ComputableIn₂ {charOracle A}
      (fun (pr : BitString × BitString) (w : BitString) => f w pr.2) :=
    (hf.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).computableIn.to₂
  have hDpart : PartrecIn {charOracle A} D := hUpart.map hpost
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn (charOracle A) D).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro y p hp q hq hpre
    change (U (p, y)).Dom at hp
    change (U (q, y)).Dom at hq
    exact hU.2.1 y hp hq hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, fun x y => ?_⟩
  have hKP : KP U (f x y) y ≤ KP U x y + (c : ENat) := by
    calc
      KP U (f x y) y ≤ KP D (f x y) y + (c : ENat) := hc (f x y) y
      _ ≤ KP U x y + (c : ENat) := by
        gcongr
        apply sInf_le_sInf
        rintro n ⟨p, ⟨hp, hx⟩, rfl⟩
        exact ⟨p, ⟨hp, congrArg (fun w => f w y) hx⟩, rfl⟩
  have hNat :
      (oraclePrefixComplexityNat A (f x y) y : ENat) ≤
        (oraclePrefixComplexityNat A x y : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe A (f x y) y,
      oraclePrefixComplexity_coe A x y]
    change KP U (f x y) y ≤ KP U x y + (c : ENat)
    exact hKP
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hNat)


/-- Refine an existing output using the advice and the unchanged condition.
Only the original conditional complexity and the advice are charged. -/
theorem oracle_precisionAdvice_refine_output_le (A : Set ℕ)
    (f : BitString → BitString → ((ℕ × ℕ) × BitString) → BitString)
    (hf : Computable (fun p : BitString × BitString × ((ℕ × ℕ) × BitString) =>
      f p.1 p.2.1 p.2.2)) :
    ∃ C : ℝ, ∀ (base increment : ℕ) (payload x v : BitString),
      (oraclePrefixComplexityNat A (f x v ((base, increment), payload)) v : ℝ) ≤
        (oraclePrefixComplexityNat A x v : ℝ) +
          (oracleNatComplexity A (Nat.pair base increment) : ℝ) +
          (payload.length : ℝ) + 2 * Real.logb 2 ((payload.length : ℝ) + 1) + C := by
  let g : BitString → BitString → BitString :=
    fun x z => f x (decodeFirst z) (decodePrecisionAdvice (decodeSecond z))
  have hg : Computable (fun p : BitString × BitString => g p.1 p.2) :=
    hf.comp (Computable.fst.pair ((decodeFirst_computable.comp Computable.snd).pair
      (decodePrecisionAdvice_computable.comp (decodeSecond_computable.comp Computable.snd))))
  obtain ⟨c, hc⟩ := oracle_precisionAdvice_le A
  obtain ⟨d, hd⟩ := oracle_output_context_map_le A g hg
  obtain ⟨e, he⟩ := oracle_conditional_remove_short_info A
  obtain ⟨b, hb⟩ := oracle_condition_map_le A decodeFirst decodeFirst_computable
  refine ⟨c + d + e + b, ?_⟩
  intro base increment payload x v
  let w := precisionAdvice base increment payload
  let u := f x v ((base, increment), payload)
  have hm : oraclePrefixComplexityNat A u v ≤
      oraclePrefixComplexityNat A x v + oracleComplexity A w + d + e + b := by
    have h₁ := he u v w
    have h₂ : oraclePrefixComplexityNat A u (pairCode v w) ≤
        oraclePrefixComplexityNat A x (pairCode v w) + d := by
      simpa only [g, w, u, decodeFirst_pairCode, decodeSecond_pairCode,
        decodePrecisionAdvice_precisionAdvice] using hd x (pairCode v w)
    have h₃ : oraclePrefixComplexityNat A x (pairCode v w) ≤
        oraclePrefixComplexityNat A x v + b := by
      simpa only [decodeFirst_pairCode] using hb x (pairCode v w)
    omega
  have hcast : (oraclePrefixComplexityNat A u v : ℝ) ≤
      (oraclePrefixComplexityNat A x v : ℝ) + (oracleComplexity A w : ℝ) + d + e + b := by
    exact_mod_cast hm
  have hw := hc base increment payload
  change (oracleComplexity A w : ℝ) ≤ _ at hw
  change (oraclePrefixComplexityNat A u v : ℝ) ≤ _
  linarith

end Kolmogorov.PointToSet
