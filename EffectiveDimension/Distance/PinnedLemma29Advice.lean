/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29ProjectionCenters
import EffectiveDimension.Euclidean.ConditionalInputMap

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

def pinnedChordAdvice (r s a : ℕ) (active sign : Bool) : BitString :=
  natBits (Nat.pair r (Nat.pair s (Nat.pair a
    (Nat.pair (if active then 1 else 0) (if sign then 1 else 0)))))

private theorem chordPair_lt {a b W : ℕ} (ha : a < W) (hb : b < W) :
    Nat.pair a b < W ^ 2 := by
  apply (Nat.pair_lt_max_add_one_sq a b).trans_le
  apply Nat.pow_le_pow_left
  omega

private theorem chordAdviceNumber_lt (r s a B : ℕ) (active sign : Bool)
    (hs : s ≤ r) (ha : a < B) :
    decodeBits (pinnedChordAdvice r s a active sign) <
      ((r + ((B + 2) ^ 2) ^ 2 + 2) ^ 2) ^ 2 := by
  let W := (B + 2) ^ 2
  let i : ℕ := if active then 1 else 0
  let j : ℕ := if sign then 1 else 0
  have h0 : B + 2 ≤ W := Nat.le_pow (by norm_num)
  have hi : i < B + 2 := by
    cases active <;> simp [i]
  have hj : j < B + 2 := by
    cases sign <;> simp [j]
  have hp := chordPair_lt hi hj
  have hq : Nat.pair a (Nat.pair i j) < W ^ 2 :=
    chordPair_lt (by omega) hp
  let Q := r + W ^ 2 + 2
  have hsQ : s < Q := by dsimp [Q]; omega
  have hzQ : Nat.pair a (Nat.pair i j) < Q := by dsimp [Q]; omega
  have hw := chordPair_lt hsQ hzQ
  have hQ2 : Q ≤ Q ^ 2 := Nat.le_pow (by norm_num)
  have hrQ2 : r < Q ^ 2 := by dsimp [Q] at hQ2 ⊢; omega
  have ht := chordPair_lt hrQ2 hw
  simpa only [pinnedChordAdvice, natBits, decodeBits_natBits, i, j, Q, W] using ht

/-- The correction label is bounded independently of the precision and
points. Both precision parameters, the label, and two flags therefore
cost only logarithmically many bits. -/
theorem pinnedChordAdvice_cost (A : Set ℕ) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r s a : ℕ) (active sign : Bool),
      s ≤ r → a < B →
      (oracleComplexity A (pinnedChordAdvice r s a active sign) : ℝ) ≤
        8 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := oracleNatComplexity_log_bound A
  let Q : ℝ := ((((B + 2) ^ 2) ^ 2 + 2 : ℕ) : ℝ)
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : 1 ≤ ((B + 2) ^ 2) ^ 2 + 2)
  refine ⟨|c| + 8 * Real.logb 2 Q,
    add_nonneg (abs_nonneg c) (mul_nonneg (by norm_num)
      (Real.logb_nonneg (by norm_num) hQ)), ?_⟩
  intro r s a active sign hs ha
  let n := decodeBits (pinnedChordAdvice r s a active sign)
  have hbits : natBits n = pinnedChordAdvice r s a active sign := by
    simp [n, pinnedChordAdvice, natBits, decodeBits_natBits]
  have hNat := hc n
  change (oracleComplexity A (natBits n) : ℝ) ≤ _ at hNat
  rw [hbits] at hNat
  have hn := chordAdviceNumber_lt r s a B active sign hs ha
  have hBound : (n : ℝ) + 1 ≤ (((r : ℝ) + Q) ^ 2) ^ 2 := by
    have hn' : n + 1 ≤ ((r + ((B + 2) ^ 2) ^ 2 + 2) ^ 2) ^ 2 := Nat.succ_le_of_lt hn
    dsimp [Q]
    push_cast
    exact_mod_cast hn'
  have hlog₁ : Real.logb 2 ((n : ℝ) + 1) ≤
      Real.logb 2 ((((r : ℝ) + Q) ^ 2) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hBound
  rw [Real.logb_pow, Real.logb_pow] at hlog₁
  have hmul : (r : ℝ) + Q ≤ ((r : ℝ) + 2) * Q := by
    have h := mul_nonneg (show 0 ≤ (r : ℝ) by positivity) (sub_nonneg.mpr hQ)
    nlinarith only [h, hQ]
  have hlog₂ : Real.logb 2 ((r : ℝ) + Q) ≤
      Real.logb 2 ((r : ℝ) + 2) + Real.logb 2 Q := by
    have hpos : 0 < (r : ℝ) + Q := by
      have := Nat.cast_nonneg (α := ℝ) r
      linarith only [hQ, this]
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hmul
    rw [Real.logb_mul (by positivity) (by linarith only [hQ])] at hh
    exact hh
  push_cast at hlog₁
  linarith only [hNat, hlog₁, hlog₂, le_abs_self c]

private abbrev ChordFields := (((ℕ × ℕ) × ℕ) × Bool) × Bool

private def chordFields (n : ℕ) : ChordFields :=
  let p := Nat.unpair n
  let f := Nat.unpair p.2
  let g := Nat.unpair f.2
  let h := Nat.unpair g.2
  ((((p.1, f.1), g.1), h.2 == 1), h.1 == 1)

private theorem chordFields_computable : Computable chordFields := by
  have hp : Computable Nat.unpair := Primrec.unpair.to_comp
  have hf := hp.comp (Computable.snd.comp hp)
  have hg := hp.comp (Computable.snd.comp hf)
  have hh := hp.comp (Computable.snd.comp hg)
  have htest := (Primrec.beq (α := ℕ)).to_comp
  have hactive := htest.comp (Computable.fst.comp hh) (Computable.const 1)
  have hsign := htest.comp (Computable.snd.comp hh) (Computable.const 1)
  exact (((((Computable.fst.comp hp).pair (Computable.fst.comp hf)).pair
    (Computable.fst.comp hg)).pair hsign).pair hactive).of_eq (fun _ => rfl)

private def chordContextWithFields (v : (BitString × ChordFields) × BitString) :
    BitString :=
  let c := v.1.1
  let p := v.1.2
  let q := pinnedChordJointCandidate p.1.1.1.1 c p.2 p.1.2
  pairCode (rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 q)
    (p.1.1.1.2 + 3) p.1.1.2) v.2

private theorem chordContextWithFields_computable : Computable chordContextWithFields := by
  let T := (BitString × ChordFields) × BitString
  have hv : Computable (fun v : T => v.1) := Computable.fst
  have hctx := Computable.fst.comp hv
  have hp : Computable (fun v : T => v.1.2) := Computable.snd.comp hv
  have h₁ := Computable.fst.comp hp
  have h₁₁ := Computable.fst.comp h₁
  have h₁₁₁ := Computable.fst.comp h₁₁
  have hr := Computable.fst.comp h₁₁₁
  have hs := Primrec.nat_add.to_comp.comp (Computable.snd.comp h₁₁₁) (Computable.const 3)
  have ha := Computable.snd.comp h₁₁
  have hactive := Computable.snd.comp hp
  have hsign := Computable.snd.comp h₁
  have hCandidate := pinnedChordJointCandidate_computable.comp
    (((hr.pair hctx).pair hsign).pair hactive)
  have hcode := (rationalEuclideanVectorCode_computable 3).comp hCandidate
  have hAdjusted := (rationalConditionalNearbyCode_computable 3).comp
    ((hcode.pair hs).pair ha)
  exact (pairCode_computable.comp (hAdjusted.pair Computable.snd)).of_eq (fun _ => rfl)

/-- Decode a corrected projection centre and preserve the finite advice. -/
def pinnedChordSecondContext (w : BitString) : BitString :=
  let first := decodeFirst w
  let old := decodeFirst first
  let ctx := pairCode (decodeFirst old) (decodeSecond first)
  chordContextWithFields
    ((ctx, chordFields (decodeBits (decodeSecond w))), decodeSecond old)

theorem pinnedChordSecondContext_computable : Computable pinnedChordSecondContext := by
  have hfirst := decodeFirst_computable
  have hold := decodeFirst_computable.comp hfirst
  have hq := decodeFirst_computable.comp hold
  have hz := decodeSecond_computable.comp hfirst
  have hσ := decodeSecond_computable.comp hold
  have hctx := pairCode_computable.comp (hq.pair hz)
  have hn := decodeBits_computable.comp decodeSecond_computable
  have hp := chordFields_computable.comp hn
  exact (chordContextWithFields_computable.comp ((hctx.pair hp).pair hσ)).of_eq (fun _ => rfl)

@[simp] theorem pinnedChordSecondContext_apply
    (q z σ : BitString) (r s a : ℕ) (active sign : Bool) :
    pinnedChordSecondContext
      (pairCode (pairCode (pairCode q σ) z) (pinnedChordAdvice r s a active sign)) =
      pairCode (rationalConditionalNearbyCode 3
        (rationalEuclideanVectorCode 3
          (pinnedChordJointCandidate r (pairCode q z) active sign)) (s + 3) a) σ := by
  cases active <;> cases sign <;>
    simp [pinnedChordSecondContext, chordContextWithFields, chordFields, pinnedChordAdvice,
      decodeFirst_pairCode, decodeSecond_pairCode, natBits, decodeBits_natBits, Nat.unpair_pair]


end

end Kolmogorov.PointToSet
