/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicSaturatedRank
import EffectiveDimension.Projections.DyadicCapNormalization

/-! # Logarithmic padding excludes sufficiently complex ancestors -/

namespace Kolmogorov.PointToSet

private def dyadicRankDigits (n : ℕ) : ℕ := (natBits (n+1)).length

private theorem successor_lt_pow_rankDigits (n : ℕ) :
    n+1 < 2 ^ dyadicRankDigits n :=
  lt_two_pow_length_natBits (n+1)

private theorem rankDigits_pos (n : ℕ) : 0 < dyadicRankDigits n := by
  have h := successor_lt_pow_rankDigits n
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, pow_zero] at h
  omega

private theorem rankDigits_le (n : ℕ) : dyadicRankDigits n ≤ n+1 :=
  length_natBits_lt_pow (show n+1 < 2^(n+1) from Nat.lt_two_pow_self)

private theorem rankDigits_gt_after {N n : ℕ} (h : 2^N ≤ n) : N < dyadicRankDigits n := by
  by_contra! hn
  have ht := successor_lt_pow_rankDigits n
  have hpow : (2 : ℕ)^dyadicRankDigits n ≤ 2^N := Nat.pow_le_pow_right (by decide) hn
  omega

private theorem rankDigits_bound_mul {n B z : ℕ} (hz : z ≤ B*(n+1)) :
    (natBits z).length ≤ B + dyadicRankDigits n := by
  apply length_natBits_lt_pow
  rw [pow_add]
  have h₁ : B < 2^B := Nat.lt_two_pow_self
  have h₂ := successor_lt_pow_rankDigits n
  have hmul := Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  exact hz.trans_lt hmul

/-- A common linear budget gives a logarithmically short key with a
coefficient independent of the padding multiplier. -/
theorem dyadicSaturatedRankKey_length_le
    (n a b m B : ℕ) (ha : a ≤ B*(n+1)) (hb : b ≤ a) (hm : m ≤ n) :
    (dyadicSaturatedRankKey n a b m).length ≤
      (16*B+50)*(natBits (n+1)).length := by
  let L := dyadicRankDigits n
  have hall : (natBits a).length ≤ B+L := rankDigits_bound_mul ha
  have hbl : (natBits b).length ≤ B+L := rankDigits_bound_mul (hb.trans ha)
  have hnL : (natBits n).length ≤ L := length_natBits_lt_pow
    (Nat.lt_of_succ_lt (successor_lt_pow_rankDigits n))
  have hmL : (natBits m).length ≤ L := length_natBits_lt_pow
    (hm.trans_lt (Nat.lt_of_succ_lt (successor_lt_pow_rankDigits n)))
  have hconst : 16*B+31 ≤ (16*B+31)*L :=
    Nat.le_mul_of_pos_right _ (rankDigits_pos n)
  change (dyadicSaturatedRankKey n a b m).length ≤ (16*B+50)*L
  rw [dyadicSaturatedRankKey_length]
  calc
    _ ≤ 19*L + (16*B+31) := by omega
    _ ≤ 19*L + (16*B+31)*L := Nat.add_le_add_left hconst _
    _ = (16*B+50)*L := by ring

/-- Bounding the rank logarithm by a fixed multiple of the same bit-length
does not depend on the padding multiplier or the decoder constant. -/
theorem dyadicSaturatedRank_log_le
    (n a b m B J : ℕ) (ha : a ≤ B*(n+1)) (hb : b ≤ a)
    (hm : m ≤ n) (hJ : J ≤ a+1) :
    Real.logb 2 ((J : ℝ)+2*((dyadicSaturatedRankKey n a b m).length : ℝ)+2) ≤
      ((B+2*(16*B+50)+3 : ℕ) : ℝ) + ((natBits (n+1)).length : ℝ) := by
  let L := dyadicRankDigits n
  let H := 16*B+50
  let E := B+2*H+3
  let K := (dyadicSaturatedRankKey n a b m).length
  have hK : K ≤ H*L := dyadicSaturatedRankKey_length_le n a b m B ha hb hm
  have hK' : K ≤ H*(n+1) := hK.trans (Nat.mul_le_mul_left _ (rankDigits_le n))
  have htotal : J+2*K+2 ≤ E*(n+1) := by
    dsimp only [E]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  have hpow : E*(n+1) ≤ 2^(E+L) := by
    rw [pow_add]
    exact Nat.mul_le_mul (show E < 2^E from Nat.lt_two_pow_self).le (successor_lt_pow_rankDigits n).le
  have hreal : (J:ℝ)+2*K+2 ≤ (2:ℝ)^(E+L : ℕ) := by
    exact_mod_cast htotal.trans hpow
  have hlog := Real.logb_le_logb_of_le (b := (2:ℝ)) (by norm_num)
    (show 0 < (J:ℝ)+2*K+2 by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one,
    Nat.cast_add] at hlog
  exact hlog

private theorem rankBound_absorbs_padding
    {q d L H E : ℕ} {C K : ℝ}
    (hd : d = 2*H+3) (hL : 2 + 2*(E:ℝ) + C < L)
    (hJ : 0 < (q+1)-d*L)
    (hk : K ≤ (((q+1)-d*L : ℕ) : ℝ) +
      2*((H*L : ℕ) : ℝ)+1+2*((E:ℝ)+L)+C) : K < q := by
  have hp : d*L ≤ q+1 := by omega
  have hd' : (d:ℝ) = 2*(H:ℝ)+3 := by exact_mod_cast hd
  rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hk
  nlinarith only [hk,hL,hd']

/-- Choose the padding multiplier before the scale cutoff. Above that
cutoff, a coarse word of complexity at least the scaled budget cannot
be saturated. The decoder constant can depend on the chosen multiplier. -/
theorem exists_dyadicBudgetSaturation_excluded
    (A : Set ℕ) (B : ℕ) :
    ∃ d N : ℕ, 0 < d ∧ ∀ (n a b m : ℕ) (candidate : BitString),
      N ≤ n → a ≤ B*(n+1) → b ≤ a → m ≤ n →
      b*m/n ≤ oracleComplexity A candidate →
      ¬ dyadicBudgetSaturation A d (dyadicBudgetKey n a b []) (pairCode (natBits m) candidate) := by
  let H := 16*B+50
  let E := B+2*H+3
  let d := 2*H+3
  obtain ⟨C, _, hcode⟩ := exists_oracleComplexity_le_dyadicSaturatedRank A d
  obtain ⟨M,hM⟩ := exists_nat_gt (2+2*(E:ℝ)+C)
  refine ⟨d,2^M,by dsimp [d]; omega,?_⟩
  intro n a b m candidate hn ha hb hm hlow hsat
  let L := dyadicRankDigits n
  let J := (b*m/n+1)-dyadicBudgetPadding d n
  let key := dyadicSaturatedRankKey n a b m
  obtain ⟨hJ,hKC⟩ := hcode n a b m candidate hb hm hsat
  change 0 < J at hJ
  have hJM : J ≤ a+1 :=
    (Nat.sub_le _ _).trans (Nat.add_le_add_right (dyadicScaledBudget_le hb hm) 1)
  have hKL : key.length ≤ H*L := dyadicSaturatedRankKey_length_le n a b m B ha hb hm
  have hLog : Real.logb 2 ((J:ℝ)+2*(key.length:ℝ)+2) ≤ (E:ℝ)+L :=
    dyadicSaturatedRank_log_le n a b m B J ha hb hm hJM
  have hL : 2+2*(E:ℝ)+C < L :=
    hM.trans (by exact_mod_cast rankDigits_gt_after hn)
  have hBound : (oracleComplexity A candidate : ℝ) ≤
      (J:ℝ) + 2*((H*L:ℕ):ℝ) + 1 + 2*((E:ℝ)+L) + C := by
    change _ ≤ (J:ℝ)+2*(key.length:ℝ)+1+
      2*Real.logb 2 ((J:ℝ)+2*(key.length:ℝ)+2)+C at hKC
    have hKL' : (key.length:ℝ) ≤ ((H*L:ℕ):ℝ) := by exact_mod_cast hKL
    linarith only [hKC,hKL',hLog]
  have hcontr := rankBound_absorbs_padding (q := b*m/n) (d := d) rfl hL hJ hBound
  exact (not_lt_of_ge (by exact_mod_cast hlow)) hcontr

/-- The real tail lower bound protects a designated coarse cell when the
slope integer is the scaled floor of the fine scale. -/
theorem exists_dyadicAncestor_nonsaturated
    (A : Set ℕ) (B : ℕ) :
    ∃ d N : ℕ, 0 < d ∧ ∀ (n a m : ℕ) (t : ℝ) (Q : DyadicCellCode),
      N ≤ n → 0 < n → 0 ≤ t →
      a ≤ B*(n+1) → ⌊t*(n:ℝ)⌋₊ ≤ a → m ≤ n →
      t*(m:ℝ) ≤ (oracleComplexity A (dyadicCellWord m Q):ℝ) →
      ¬ dyadicBudgetSaturation A d (dyadicBudgetKey n a ⌊t*(n:ℝ)⌋₊ [])
        (pairCode (natBits m) (dyadicCellWord m Q)) := by
  obtain ⟨d,N,hd,h⟩ := exists_dyadicBudgetSaturation_excluded A B
  refine ⟨d,N,hd,?_⟩
  intro n a m t Q hN hn ht ha hb hm hK
  apply h n a ⌊t*(n:ℝ)⌋₊ m (dyadicCellWord m Q) hN ha hb hm
  exact_mod_cast (dyadicScaledFloor_le_slope ht (m := m) hn).trans hK


/-- For normalized cell words the fine budget has a natural linear bound
depending only on the oracle. -/
theorem exists_normalizedDyadicBudget_bound (A : Set ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : DyadicCellCode),
      (∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) →
      oracleComplexity A (dyadicCellWord n Q) ≤ B*(n+1) := by
  obtain ⟨C,hC,hlin⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C)
  refine ⟨B,?_⟩
  intro n Q hQ
  have h := hlin n Q [] hQ
  change (oracleComplexity A (dyadicCellWord n Q):ℝ) ≤ C*((n:ℝ)+2) at h
  have hmul := mul_le_mul_of_nonneg_right hB.le (show 0 ≤ (n:ℝ)+1 by positivity)
  have hscale : C*((n:ℝ)+2) ≤ (B:ℝ)*((n:ℝ)+1) := by
    nlinarith only [hmul, mul_nonneg (show 0 ≤ C by linarith) (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast h.trans hscale

/-- For a normalized fine cell, use the actual complexity budget and the
actual ancestor word. The cutoff and the padding precede both scales
and the cell; only the two lower bounds for the fine and coarse words
are needed for each application. -/
theorem exists_normalizedDyadicAncestor_nonsaturated (A : Set ℕ) :
    ∃ d N : ℕ, 0 < d ∧ ∀ (n m : ℕ) (t : ℝ) (Q : DyadicCellCode),
      N ≤ n → 0 < n → 0 ≤ t → m ≤ n →
      (∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) →
      t*(n:ℝ) ≤ (oracleComplexity A (dyadicCellWord n Q):ℝ) →
      t*(m:ℝ) ≤ (oracleComplexity A (dyadicCellWord m (dyadicAncestorAddress m n Q)):ℝ) →
      ¬ dyadicBudgetSaturation A d
        (dyadicBudgetKey n (oracleComplexity A (dyadicCellWord n Q)) ⌊t*(n:ℝ)⌋₊ [])
        (pairCode (natBits m) (dyadicCellWord m (dyadicAncestorAddress m n Q))) := by
  obtain ⟨B,hB⟩ := exists_normalizedDyadicBudget_bound A
  obtain ⟨d,N,hd,h⟩ := exists_dyadicAncestor_nonsaturated A B
  refine ⟨d,N,hd,?_⟩
  intro n m t Q hN hn ht hm hQ hf hc
  let a := oracleComplexity A (dyadicCellWord n Q)
  have hb : ⌊t*(n:ℝ)⌋₊ ≤ a := by
    have hfloor : (⌊t*(n:ℝ)⌋₊ : ℝ) ≤ t*(n:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hfloor.trans hf
  exact h n a m t (dyadicAncestorAddress m n Q) hN hn ht (hB n Q hQ) hb hm hc

end Kolmogorov.PointToSet
