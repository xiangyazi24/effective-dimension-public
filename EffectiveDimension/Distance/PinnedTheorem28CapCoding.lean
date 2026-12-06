/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapParameter
import EffectiveDimension.Oracle.LiteralLength

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private def capParameterDecoder (ε : ℚ) (w : BitString) : BitString :=
  stullParameterWord ε ((decodeBits (decodeFirst w) : ℚ) /
    ((decodeBits (decodeSecond w) + 1 : ℕ) : ℚ))

private theorem capParameterDecoder_computable (ε : ℚ) :
    Computable (capParameterDecoder ε) := by
  let N (w : BitString) : ℤ := decodeBits (decodeFirst w)
  let D (w : BitString) : ℕ := decodeBits (decodeSecond w) + 1
  have hN : Computable N := ComputableReals.primrec_natCastInt.to_comp.comp
    (decodeBits_computable.comp decodeFirst_computable)
  have hD : Computable D := Computable.succ.comp
    (decodeBits_computable.comp decodeSecond_computable)
  have hq : Computable (fun w : BitString => (N w : ℚ) / (D w : ℚ)) :=
    computable_of_num_den hN hD (fun w => by dsimp [D]; omega) (fun _ => rfl)
  have hc (i : Fin 2) : Computable (fun w : BitString =>
      (![ε, (N w : ℚ) / (D w : ℚ)] : Fin 2 → ℚ) i) := by
    fin_cases i
    · simpa using (Computable.const ε : Computable (fun _ : BitString => ε))
    · simpa using hq
  have hv := Computable.vector_ofFn hc
  have h := Primrec.vector_get'.to_comp.comp hv
  have hf : Computable (fun w : BitString =>
      (![ε, (N w : ℚ) / (D w : ℚ)] : Fin 2 → ℚ)) :=
    h.of_eq (fun w => by funext i; simp only [List.Vector.get_ofFn])
  exact ((stullVectorCode_computable 2).comp hf).of_eq (fun w => by
    simp only [capParameterDecoder, stullParameterWord, N, D, Int.cast_natCast])

private theorem capCoding_log_le_nat (r : ℕ) : Real.logb 2 ((r : ℝ) + 1) ≤ (r : ℝ) + 1 := by
  have hpow (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hone : 1 ≤ 2^n := Nat.one_le_two_pow
      omega
  have hle : (r : ℝ) + 1 ≤ (2 : ℝ)^(r+1) := by exact_mod_cast hpow (r+1)
  calc
    _ ≤ Real.logb 2 ((2 : ℝ)^(r+1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    _ = (r : ℝ) + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

/-- The rounding code is logarithmic in r, even for a noncomputable real d:
the decoder receives the two binary integers, not an approximation of d. -/
theorem pinned28CapParameter_codeBound (d : ℝ) (ε : ℚ)
    (hd : 1 < d) (hε : ε < 1 / 40) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 0 < r →
      (oracleComplexity ∅ (stullParameterWord ε (pinned28CapParameter d ε r)) : ℝ) ≤
        pinned28Log C r := by
  let a := ((d + 1) / 2) - 4 * (ε : ℝ)
  have hε' : (ε : ℝ) < 1 / 40 := by
    have h : (ε : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr hε
    norm_num at h ⊢
    exact h
  have ha : 0 ≤ a := by dsimp [a]; linarith
  let L := Real.logb 2 ((⌈a⌉₊ : ℝ) + 1)
  have hLn : 0 ≤ L := by
    apply Real.logb_nonneg (by norm_num)
    have hn := Nat.cast_nonneg (α := ℝ) ⌈a⌉₊
    linarith
  obtain ⟨cM,hM⟩ := oracle_output_map_le ∅ (capParameterDecoder ε)
    (capParameterDecoder_computable ε)
  obtain ⟨cL,hL⟩ := oracleComplexity_le_length_add_log (∅ : Set ℕ)
  let C := 9 + (2 + L) * 6 + |cL| + (cM : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r hr
  let m : ℕ := ⌊a * (r : ℝ)⌋₊
  let w := pairCode (Nat.bits m) (Nat.bits (r-1))
  have hdecode : capParameterDecoder ε w = stullParameterWord ε (pinned28CapParameter d ε r) := by
    simp only [capParameterDecoder, w, decodeFirst_pairCode, decodeSecond_pairCode,
      decodeBits_natBits, Nat.sub_add_cancel (show 1 ≤ r by omega)]
    rfl
  have hmul : (m : ℝ) ≤ (⌈a⌉₊ : ℝ) * (r : ℝ) := by
    have hlow : (m : ℝ) ≤ a * (r : ℝ) := Nat.floor_le
      (mul_nonneg ha (Nat.cast_nonneg _))
    exact hlow.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg _))
  have hm : Real.logb 2 ((m : ℝ) + 1) ≤ L + Real.logb 2 ((r : ℝ) + 2) := by
    have h₁ : 0 ≤ (⌈a⌉₊ : ℝ) := Nat.cast_nonneg _
    have h₂ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    have hb : (m : ℝ) + 1 ≤ ((⌈a⌉₊ : ℝ) + 1) * ((r : ℝ) + 2) := by
      nlinarith only [hmul, h₁, h₂]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (m : ℝ) + 1 by positivity) hb
    rwa [Real.logb_mul (by positivity : ((⌈a⌉₊ : ℝ) + 1) ≠ 0)
      (by positivity : ((r : ℝ) + 2) ≠ 0)] at hlog
  have hrlog : Real.logb 2 (((r-1 : ℕ) : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast (show (r-1 : ℕ)+1 ≤ r+2 by omega))
  have hw : (w.length : ℝ) ≤ 3 * Real.logb 2 ((r : ℝ) + 2) + 2 * L + 4 := by
    dsimp [w]
    rw [length_pairCode]
    push_cast
    linarith only [length_bits_le_logb_add_one m, length_bits_le_logb_add_one (r-1),
      hm, hrlog]
  have hM' : (oracleComplexity ∅ (stullParameterWord ε (pinned28CapParameter d ε r)) : ℝ) ≤
      (oracleComplexity ∅ w : ℝ) + (cM : ℝ) := by
    rw [← hdecode]
    exact_mod_cast hM w []
  have hW := hL w
  have hlw := capCoding_log_le_nat w.length
  have hLr : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcoef : 9 ≤ C := by dsimp [C]; linarith [abs_nonneg cL, Nat.cast_nonneg (α := ℝ) cM]
  have hprod := mul_le_mul_of_nonneg_right hcoef hLr
  unfold pinned28Log
  dsimp [C] at hprod ⊢
  linarith only [hM', hW, hlw, hw, hprod, le_abs_self cL]

end

end Kolmogorov.PointToSet
