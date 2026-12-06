/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalRecovery
import EffectiveDimension.Spectrum.ReciprocalCostTransfer

/-!
# Recovery and cost variation for reciprocal continuations

Stull, *The Dimension Spectrum Conjecture for Planar Lines*, arXiv:2102.00134v3,
Lemma 20. The reciprocal is normalized by a signed dyadic multiplier, then
truncated to the copy block. The cost difference includes logarithmic metadata,
with one constant chosen before the intercept and the finite prefixes.
-/

namespace Kolmogorov.PointToSet

/-- For a negative slope the raw shift in equation (22) of Stull,
arXiv:2102.00134v3, falls below the left endpoint of the dyadic cell of
its starting prefix. It therefore cannot have that prefix. -/
theorem stull2102_rawReciprocalShift_not_mem_prefixCell
    (a : ℝ) (ha : a < 0) (w : BitString) (H n : ℕ) :
    ((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius (H - n) / a ∉
      Set.Ico ((Kolmogorov.bitsValue w : ℚ) : ℝ)
        (((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius w.length) := by
  intro h
  have hshift := div_neg_of_pos_of_neg (dyadicRadius_pos (H - n)) ha
  linarith only [h.1, hshift]

/-- Stull, arXiv:2102.00134v3, Lemma 20 for the normalized finite
continuations. The slope determines the signed dyadic normalization and a
single logarithmic budget that works for every intercept. -/
theorem stull2102_lemma20 (a : ℝ) (ha : a ≠ 0) :
    ∃ β lam C : ℝ,
      (0 < β ∧ β < 1 / 8) ∧ a * β = lam ∧
      (∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹) ∧ 0 ≤ C ∧
      ∀ (b : ℝ) (w : BitString) (H m n r : ℕ),
        0 < H → n ≤ m → m ≤ H → w.length = H - m → H - m ≤ r → r ≤ H →
        ((conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) ∅
          (euclideanOne a) (euclideanOne (reciprocalContinuationAbscissa β w H n))
          n H : ℝ) ≤ C * Real.logb 2 ((H : ℝ) + 2) + C) ∧
        (∀ n', n ≤ n' → n' ≤ m →
          |(precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (reciprocalContinuationAbscissa β w H n'))
              (dyadicRadius r) : ℝ) -
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (reciprocalContinuationAbscissa β w H n))
              (dyadicRadius r) : ℝ)| ≤
            ((n' : ℝ) - (n : ℝ)) + C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
        ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
            (lineParameters a b) (linePoint a b (reciprocalContinuationAbscissa β w H m))
            (r - (H - m)) r : ℝ) ≤ C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨k, e, _, hpos, hsmall⟩ := exists_reciprocal_dyadic_normalization a ha
  let lam : ℝ := (e : ℝ) * ((2 : ℝ) ^ k)⁻¹
  let β : ℝ := lam / a
  have hβ : 0 < β ∧ β < 1 / 8 := ⟨hpos, hsmall⟩
  have hlam : a * β = lam := by
    dsimp only [β]
    rw [mul_comm, div_mul_cancel₀ _ ha]
  have hdyadic : ∃ f : ℤ, ∃ l : ℕ, lam = (f : ℝ) * ((2 : ℝ) ^ l)⁻¹ :=
    ⟨e, k, rfl⟩
  obtain ⟨C₁, hC₁, hSlope⟩ :=
    reciprocalContinuation_slope_recovery a β lam ha hβ hlam hdyadic
  obtain ⟨C₂, hC₂, hVariation⟩ :=
    reciprocalContinuation_cost_variation_uniform a β lam hβ hlam hdyadic
  obtain ⟨C₃, hC₃, hParameters⟩ :=
    reciprocalContinuation_parameter_recovery_uniform a β lam hβ hlam hdyadic
  let C : ℝ := C₁ + C₂ + C₃
  have hCompare (D : ℝ) (hD : D ≤ C) (r : ℕ) :
      D * Real.logb 2 ((r : ℝ) + 2) + D ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    exact add_le_add (mul_le_mul_of_nonneg_right hD hlog) hD
  refine ⟨β, lam, C, hβ, hlam, hdyadic, by dsimp only [C]; positivity, ?_⟩
  intro b w H m n r hH hn hm hw hr₀ hr₁
  refine ⟨?_, ?_, ?_⟩
  · exact (hSlope w H m n hn hm hw).trans
      (hCompare C₁ (by dsimp only [C]; linarith only [hC₂, hC₃]) H)
  · intro n' hnn' hn'm
    have h := hVariation b w H m n n' r hH hnn' hn'm hm hw hr₀ hr₁
    have hBudget := hCompare C₂ (by dsimp only [C]; linarith only [hC₁, hC₃]) r
    linarith only [h, hBudget]
  · exact (hParameters b w H m r hH hm hw hr₀ hr₁).trans
      (hCompare C₃ (by dsimp only [C]; linarith only [hC₁, hC₂]) r)

end Kolmogorov.PointToSet
