/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalBlocks
import EffectiveDimension.Spectrum.HighDimensionInsertion

/-!
# Dyadic downshifts of reciprocal words

Stull, arXiv:2102.00134v3, Lemma 15. When the raw reciprocal
already belongs to the unit interval, downshifting it only
prepends zero digits and does not enlarge the available word family.
-/

namespace Kolmogorov.PointToSet

private theorem shiftedReciprocal_bit_tail (β : ℝ) (k i : ℕ) :
    signedBinaryBit (((2 : ℝ)^k)⁻¹*β) (k+i) = signedBinaryBit β i := by
  unfold signedBinaryBit
  have hpow (t : ℕ) :
      (2 : ℝ)^(k+t)*(((2 : ℝ)^k)⁻¹*β) = (2 : ℝ)^t*β := by
    rw [pow_add]
    have h : (2 : ℝ)^k ≠ 0 := by positivity
    calc
      _ = ((2 : ℝ)^k*((2 : ℝ)^k)⁻¹)*(2 : ℝ)^t*β := by ring
      _ = _ := by rw [mul_inv_cancel₀ h,one_mul]
  rw [show k+i+1 = k+(i+1) by omega, hpow (i+1), hpow i]

private theorem shiftedReciprocal_bit_zero (β : ℝ) (hβ : 0 ≤ β ∧ β < 1)
    (k i : ℕ) (hi : i < k) :
    signedBinaryBit (((2 : ℝ)^k)⁻¹*β) i = false := by
  have hfloor (t : ℕ) (ht : t ≤ k) :
      ⌊(2 : ℝ)^t*(((2 : ℝ)^k)⁻¹*β)⌋ = (0 : ℤ) := by
    have hpow : (2 : ℝ)^t ≤ (2 : ℝ)^k := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) ht
    have hnonneg : 0 ≤ (2 : ℝ)^t*(((2 : ℝ)^k)⁻¹*β) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) hβ.1)
    have hupper : (2 : ℝ)^t*(((2 : ℝ)^k)⁻¹*β) < 1 := by
      have h := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (inv_nonneg.mpr (show 0 ≤ (2 : ℝ)^k by positivity)) hβ.1)
      have hEq : (2 : ℝ)^k*(((2 : ℝ)^k)⁻¹*β) = β := by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith only [h, hEq,hβ.2]
    exact Int.floor_eq_iff.mpr (by simpa using And.intro hnonneg hupper)
  simp [signedBinaryBit,hfloor i hi.le,hfloor (i+1) hi]

private theorem reciprocalWord_getD_pad (β : ℝ) (m n i : ℕ) (hi : i < m-n) :
    (reciprocalContinuationWord β m n).getD i false = false := by
  unfold reciprocalContinuationWord
  rw [List.getD_append (List.replicate (m-n) false) (binaryPrefix (signedBinaryBit β) n)
    false i (by simpa only [List.length_replicate] using hi)]
  exact List.getD_replicate (x := false) (y := false) hi

private theorem reciprocalWord_getD_suffix (β : ℝ) (m n i : ℕ) (hi : i < n) :
    (reciprocalContinuationWord β m n).getD (m-n+i) false = signedBinaryBit β i := by
  unfold reciprocalContinuationWord
  rw [List.getD_append_right (List.replicate (m-n) false) (binaryPrefix (signedBinaryBit β) n)
    false (m-n+i) (by simp)]
  simp only [List.length_replicate,Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem (binaryPrefix (signedBinaryBit β) n) false
    (by simpa only [binaryPrefix_length] using hi)]
  simp [binaryPrefix]

/-- Stull, arXiv:2102.00134v3, Lemma 15: a dyadic downshift of a
unit-interval reciprocal gives exactly a shorter raw reciprocal word,
with the same total word length. -/
theorem stull2102_reciprocal_word_downshift
    (β : ℝ) (hβ : 0 ≤ β ∧ β < 1) (k m n : ℕ) (hn : n ≤ m) :
    reciprocalContinuationWord (((2 : ℝ)^k)⁻¹*β) m n =
      reciprocalContinuationWord β m (n-k) := by
  have hn' : n-k ≤ m := (Nat.sub_le _ _).trans hn
  apply List.ext_getElem
  · rw [reciprocalContinuationWord_length _ _ _ hn,
      reciprocalContinuationWord_length _ _ _ hn']
  · intro i hi hi'
    rw [← List.getD_eq_getElem _ false hi, ← List.getD_eq_getElem _ false hi']
    have him : i < m := by simpa only [reciprocalContinuationWord_length _ _ _ hn] using hi
    by_cases hp : i < m-n
    · rw [reciprocalWord_getD_pad _ _ _ _ hp,
        reciprocalWord_getD_pad _ _ _ _ (by omega : i < m-(n-k))]
    · have hiN : i-(m-n) < n := by omega
      have hEq : i = m-n+(i-(m-n)) := by omega
      have hraw := reciprocalWord_getD_suffix (((2 : ℝ)^k)⁻¹*β) m n
        (i-(m-n)) hiN
      rw [← hEq] at hraw
      rw [hraw]
      by_cases hk : i-(m-n) < k
      · rw [shiftedReciprocal_bit_zero β hβ k _ hk,
          reciprocalWord_getD_pad _ _ _ _ (by omega : i < m-(n-k))]
      · have hiK : i-(m-(n-k)) < n-k := by omega
        have hiEq : i = m-(n-k)+(i-(m-(n-k))) := by omega
        have hs := reciprocalWord_getD_suffix β m (n-k) (i-(m-(n-k))) hiK
        rw [← hiEq] at hs
        rw [hs,show i-(m-n) = k+(i-(m-(n-k))) by omega,shiftedReciprocal_bit_tail]

/-- Stull, arXiv:2102.00134v3, Lemma 15: a separated stream built
from a downshifted unit-interval reciprocal is an actual raw-word
stream on the same cuts and filler, using shorter copy lengths. -/
theorem stull2102_reciprocal_word_downshift_stream
    (β : ℝ) (hβ : 0 ≤ β ∧ β < 1) (k : ℕ)
    (rate : ℕ → ℚ) (h n : ℕ → ℕ) (y w : ℕ → Bool)
    (hw : IsIndexedReciprocalBlockStream (((2 : ℝ)^k)⁻¹*β) rate h n y w) :
    IsIndexedReciprocalBlockStream β rate h (fun j => n j-k) y w := by
  refine ⟨hw.1,?_⟩
  intro j hj
  obtain ⟨hn,hfresh,hcopy⟩ := hw.2 j hj
  refine ⟨(Nat.sub_le _ _).trans hn,hfresh,?_⟩
  intro i hiS hiH
  rw [hcopy i hiS hiH,stull2102_reciprocal_word_downshift β hβ k _ _ hn]


end Kolmogorov.PointToSet
