/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.MaskedPointSupply
import EffectiveDimension.Optimal.DaviesLower
import EffectiveDimension.Spectrum.StullRandomBlockTranslation

/-!
# Logarithmically deficient fillers with zero intervals

Stull, *The dimension spectrum conjecture for planar lines*,
arXiv:2102.00134v3, Lemma 11(2). At the beginning of each doubly
exponential epoch, a logarithmic number of digits can be erased
without violating logarithmic relative randomness.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private def stullFillerMask (M n : ℕ) : Bool :=
  !(decide (epochStart (epoch n) ≤ n) &&
    decide (n - epochStart (epoch n) < M * 2 ^ epoch n))

private theorem stullFillerMask_primrec :
    Primrec (fun z : ℕ × ℕ => stullFillerMask z.1 z.2) := by
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have he : Primrec (fun z : ℕ × ℕ => epoch z.2) :=
    epoch_primrec.comp Primrec.snd
  have hq : Primrec (fun z : ℕ × ℕ => 2 ^ epoch z.2) := hp.comp he
  have hs : Primrec (fun z : ℕ × ℕ => epochStart (epoch z.2)) :=
    hp.comp hq
  have hle := Primrec.nat_le.decide.comp hs Primrec.snd
  have hlt := Primrec.nat_lt.decide.comp
    (Primrec.nat_sub.comp Primrec.snd hs) (Primrec.nat_mul.comp Primrec.fst hq)
  exact Primrec.not.comp (Primrec.and.comp hle hlt)

private theorem stullFillerMask_false_iff (M n : ℕ) :
    stullFillerMask M n = false ↔
      epochStart (epoch n) ≤ n ∧ n - epochStart (epoch n) < M * 2 ^ epoch n := by
  simp [stullFillerMask]

private theorem stullFillerMask_count (M r : ℕ) :
    maskOffCount (stullFillerMask M) r ≤ M * 2 ^ (epoch r + 1) := by
  let S := (Finset.range r).filter (fun n => stullFillerMask M n = false)
  have hcard : maskOffCount (stullFillerMask M) r = S.card := by
    unfold maskOffCount
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext n
    simp [S]
  rw [hcard, ← Finset.card_range (n := M * 2 ^ (epoch r + 1))]
  let f (n : ℕ) := M * 2 ^ epoch n + (n - epochStart (epoch n))
  have hmem : ∀ n ∈ S, epochStart (epoch n) ≤ n ∧
      n - epochStart (epoch n) < M * 2 ^ epoch n := by
    intro n hn
    exact (stullFillerMask_false_iff M n).mp (Finset.mem_filter.mp hn).2
  have hbound : ∀ n ∈ S, f n < M * 2 ^ (epoch n + 1) := by
    intro n hn
    have hb := (hmem n hn).2
    dsimp [f]
    rw [pow_succ, ← Nat.mul_assoc]
    omega
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hh : epoch n + 1 ≤ epoch r + 1 := Nat.succ_le_succ (epoch_mono hn'.le)
    exact Finset.mem_range.mpr ((hbound n hn).trans_le
      (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by norm_num) hh)))
  · intro n hn m hm heq
    have hlow (i : ℕ) : M * 2 ^ epoch i ≤ f i := by
      dsimp [f]
      omega
    have he : epoch n = epoch m := by
      rcases lt_trichotomy (epoch n) (epoch m) with h | h | h
      · have hp := Nat.mul_le_mul_left M
          (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (show epoch n + 1 ≤ epoch m by omega))
        have hlt := (hbound n hn).trans_le (hp.trans (hlow m))
        omega
      · exact h
      · have hp := Nat.mul_le_mul_left M
          (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (show epoch m + 1 ≤ epoch n by omega))
        have hlt := (hbound m hm).trans_le (hp.trans (hlow n))
        omega
    have h1 := (hmem n hn).1
    have h2 := (hmem m hm).1
    dsimp [f] at heq
    rw [he] at heq h1
    omega

private theorem stullFiller_two_pow_epoch_log (r : ℕ) :
    ((2 ^ epoch r : ℕ) : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
  have hnat : 2 ^ epoch r ≤ dilutionStage r ∨ 2 ^ epoch r = 1 := by
    by_cases h : Nat.log 2 r = 0
    · right
      rw [epoch_eq, h]
      simp
    · left
      rw [epoch_eq, dilutionStage, Nat.log2_eq_log_two]
      exact (Nat.pow_log_le_self 2 h).trans (Nat.log_mono_right (Nat.le_succ r))
  rcases hnat with h | h
  · exact (by exact_mod_cast h : ((2 ^ epoch r : ℕ) : ℝ) ≤
      (dilutionStage r : ℝ)).trans (dilutionStage_logarithmic r)
  · rw [h, Nat.cast_one]
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by linarith only [Nat.cast_nonneg (α := ℝ) r])

/-- Stull's Lemma 11(2): the logarithmic-deficiency condition allows a
zero interval of length M times two to the epoch index within each doubly
exponential epoch, truncated at its next boundary. The same filler works
at all epochs, for any chosen multiplier and base oracle. -/
theorem exists_stullLogDeficientFiller (B : Set ℕ) (M : ℕ) :
    ∃ y : RealPoint, IsRelativePrefixRandom B y ∧
      ∀ k n : ℕ, epochStart k ≤ n → n < epochStart k + M * 2 ^ k →
        n < epochStart (k + 1) → signedBinaryBit (y 0) n = false := by
  obtain ⟨v, hV₀, hV₁, D, hD, hV⟩ := exists_stullRandomBlockFiller B
  obtain ⟨C, hC, hLow⟩ :=
    masked_precision_lower B stullFillerMask stullFillerMask_primrec
  let w := signedBinaryBit (v 0)
  let u := maskedBits (stullFillerMask M) w
  have hw : HasCanonicalBinaryExpansion w := signedBinaryBit_canonical _
  have hu : HasCanonicalBinaryExpansion u := maskedBits_canonical _ _ hw
  have hVreal : binaryReal w = v 0 := binaryReal_signedBinaryBit _ hV₀ hV₁
  have hvone : euclideanOne (v 0) = v := by
    apply PiLp.ext
    intro i
    rw [Fin.eq_zero i]
    rfl
  let E : ℝ := D + 2 * (M : ℝ) + C + C * Real.logb 2 ((M : ℝ) + 2)
  have hE : 0 ≤ E := by
    dsimp [E]
    have hL := stullRandomBlock_log_nonneg M
    positivity
  refine ⟨euclideanOne (binaryReal u), ?_, ?_⟩
  · refine ⟨binaryReal_nonneg_of _, binaryReal_lt_one_of _ hu, E, hE, ?_⟩
    intro r
    have hl := hLow (stullFillerMask M) w M r hw (fun _ _ => rfl)
    rw [hVreal, hvone] at hl
    have hc : (maskOffCount (stullFillerMask M) r : ℝ) ≤
        2 * (M : ℝ) * Real.logb 2 ((r : ℝ) + 2) := by
      have hb : (maskOffCount (stullFillerMask M) r : ℝ) ≤
          (M : ℝ) * (2 : ℝ) ^ (epoch r + 1) := by
        exact_mod_cast stullFillerMask_count M r
      have hp := stullFiller_two_pow_epoch_log r
      push_cast at hp
      rw [pow_succ] at hb
      nlinarith only [hb, mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 2 * (M : ℝ) by positivity)]
    have hlog := stullRandomBlock_log_nonneg r
    have hmLog := stullRandomBlock_log_nonneg M
    change (r : ℝ) - E * Real.logb 2 ((r : ℝ) + 2) - E ≤
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (binaryReal u)) (dyadicRadius r) : ℝ)
    change (precisionComplexityNat (euclideanPresentation 1) B v
      (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (binaryReal u)) (dyadicRadius r) : ℝ) +
      (maskOffCount (stullFillerMask M) r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) +
      C * Real.logb 2 ((M : ℝ) + 2) + C at hl
    have hEL : (2 * (M : ℝ) + C) * Real.logb 2 ((r : ℝ) + 2) ≤
        E * Real.logb 2 ((r : ℝ) + 2) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      dsimp [E]
      linarith only [hD, mul_nonneg hC hmLog]
    have hEC : D + C * Real.logb 2 ((M : ℝ) + 2) + C ≤ E := by
      dsimp [E]
      linarith only [Nat.cast_nonneg (α := ℝ) M]
    linarith only [hV r, hl, hc, hEL, hEC]
  · intro k n hlo hhi hNext
    change signedBinaryBit (binaryReal u) n = false
    rw [signedBinaryBit_binaryReal u hu]
    have hk := epoch_eq_of_mem hlo hNext
    have hm : stullFillerMask M n = false := by
      apply (stullFillerMask_false_iff M n).2
      rw [hk]
      exact ⟨hlo, by omega⟩
    simp [u, maskedBits, hm]

end Kolmogorov.PointToSet
