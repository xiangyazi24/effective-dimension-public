/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Kolmogorov.PointToSet

noncomputable section

/-- Five numeric metadata fields followed by an undoubled literal payload. -/
def localPayload (r a s budget beta : ℕ) (raw : BitString) : BitString :=
  pairCode (pairCode (natBits r) (pairCode (natBits a)
    (pairCode (natBits s) (pairCode (natBits budget) (natBits beta))))) raw

private theorem localLog_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ)+2) := by
  exact Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

private theorem localLog_le (r : ℕ) : Real.logb 2 ((r : ℝ)+2) ≤ (r : ℝ)+2 := by
  have h : (r : ℝ)+2 ≤ (2 : ℝ)^(r+2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := r+2)).le
  calc
    _ ≤ Real.logb 2 ((2 : ℝ)^(r+2)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h
    _ = _ := by
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)]
      push_cast
      ring

private theorem localLog_product_bound (r : ℕ) (B : ℝ) (hB : 0 < B)
    {y : ℝ} (hy : 0 < y) (h : y ≤ B*((r : ℝ)+2)) :
    Real.logb 2 y ≤ Real.logb 2 B + Real.logb 2 ((r : ℝ)+2) := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2) hy h
  rw [Real.logb_mul hB.ne' (by positivity)] at hl
  exact hl

private theorem field_length (B : ℝ) (hB : 1 ≤ B) (r n : ℕ)
    (h : (n : ℝ) ≤ B*((r : ℝ)+2)) :
    ((natBits n).length : ℝ) ≤ Real.logb 2 ((r : ℝ)+2) + Real.logb 2 (B+1) + 1 := by
  have h' : (n : ℝ)+1 ≤ (B+1)*((r : ℝ)+2) := by
    have h0 := Nat.cast_nonneg (α := ℝ) r
    linarith
  have hlog := localLog_product_bound r (B+1) (by linarith) (by positivity) h'
  have hb := length_bits_le_logb_add_one n
  simpa only [natBits] using (show ((Nat.bits n).length : ℝ) ≤ _ by linarith only [hb,hlog])

private theorem localPayload_length
    (B : ℝ) (hB : 1 ≤ B) (r a s budget beta : ℕ) (raw : BitString)
    (ha : a ≤ r) (hs : s ≤ r)
    (hbudget : (budget : ℝ) ≤ B*((r : ℝ)+2))
    (hbeta : (beta : ℝ) ≤ B*((r : ℝ)+2)) :
    ((localPayload r a s budget beta raw).length : ℝ) ≤
      (raw.length : ℝ) + 18*Real.logb 2 ((r : ℝ)+2) +
        (18*(Real.logb 2 (B+1)+1)+9) := by
  have hr : (r : ℝ) ≤ B*((r : ℝ)+2) := by
    have hm := mul_le_mul_of_nonneg_right hB (show 0 ≤ (r : ℝ)+2 by positivity)
    linarith
  have har : (a : ℝ) ≤ r := by exact_mod_cast ha
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hf := field_length B hB r
  have h₁ := hf r hr
  have h₂ := hf a (har.trans hr)
  have h₃ := hf s (hsr.trans hr)
  have h₄ := hf budget hbudget
  have h₅ := hf beta hbeta
  simp only [localPayload,length_pairCode]
  push_cast
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Query metadata is logarithmic; the literal offset is charged exactly once. -/
theorem localPayload_cost (A : Set ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r a s budget beta : ℕ) (raw cond : BitString),
      a ≤ r → s ≤ r →
      (budget : ℝ) ≤ B*((r : ℝ)+2) →
      (beta : ℝ) ≤ B*((r : ℝ)+2) →
      (raw.length : ℝ) ≤ B*((r : ℝ)+2) →
      (oraclePrefixComplexityNat A (localPayload r a s budget beta raw) cond : ℝ) ≤
        (raw.length : ℝ) + D*Real.logb 2 ((r : ℝ)+2)+D := by
  obtain ⟨c,hLit⟩ := oraclePrefixComplexityNat_le_length_add_log A
  let H : ℝ := 18*(Real.logb 2 (B+1)+1)+9
  have hH : 0 ≤ H := by
    dsimp [H]
    have h₀ := Real.logb_nonneg (by norm_num : (1 : ℝ)<2) (show 1 ≤ B+1 by linarith)
    linarith
  let V := B+18+H+1
  have hV : 1 ≤ V := by dsimp [V]; linarith
  let D := 20+H+|c|+2*Real.logb 2 V
  have hD : 0 ≤ D := by
    dsimp [D]
    have h₀ := Real.logb_nonneg (by norm_num : (1 : ℝ)<2) hV
    positivity
  refine ⟨D,hD,?_⟩
  intro r a s budget beta raw cond ha hs hb hbe hr
  let u := localPayload r a s budget beta raw
  have hlen := localPayload_length B hB r a s budget beta raw ha hs hb hbe
  have hlog_le := localLog_le r
  have hlog_nonneg := localLog_nonneg r
  have hline : (u.length : ℝ)+1 ≤ V*((r : ℝ)+2) := by
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ)+2 by have := Nat.cast_nonneg (α := ℝ) r; linarith)
      (add_nonneg hH zero_le_one)
    dsimp only [u,V]
    dsimp only [H] at hh
    dsimp only [H]
    nlinarith only [hh,hlen,hlog_le,hr]
  have hlog := localLog_product_bound r V (by linarith) (by positivity) hline
  have hcost := hLit u cond
  have hsc : 20 ≤ D := by
    dsimp only [D]
    have h₀ := Real.logb_nonneg (by norm_num : (1 : ℝ)<2) hV
    linarith only [hH,abs_nonneg c,h₀]
  have hscaled := mul_le_mul_of_nonneg_right hsc hlog_nonneg
  have hbase : H+2*Real.logb 2 V+c ≤ D := by
    dsimp only [D]
    linarith only [le_abs_self c]
  dsimp only [u] at hlog hcost
  dsimp only [H] at hbase
  linarith only [hlen,hlog,hcost,hscaled,hbase]


end

end Kolmogorov.PointToSet
