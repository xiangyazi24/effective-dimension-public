/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRandomness
import EffectiveDimension.Spectrum.HighDimensionFreshInformation
import EffectiveDimension.Line.ConditionalDimension

/-!
# Fresh information in the Stull insertion constructions

Stull, *The Dimension Spectrum Conjecture for Planar Lines*, arXiv:2102.00134v3,
Lemma 11 and Proposition 16. The fresh-region bounds use logarithmic error at
its current precision, as in the proof of Lemma 11. The conditional form of
Proposition 16 includes the cost of obtaining a finite parameter condition.
-/

namespace Kolmogorov.PointToSet

private theorem freshInformation_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem freshInformation_log_mono {h r : ℕ} (hr : h ≤ r) :
    Real.logb 2 ((h : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hcast : (h : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith only [hcast]

/-- Stull, arXiv:2102.00134v3, Lemma 11 with the post-copy error from
its proof. The first estimate is uniform up to the current copy cut. The
second uses the precision being tested throughout the next fresh region. -/
theorem stull2102_lemma11
    (B : Set ℕ) (a s : ℝ) (y : RealPoint) (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom B y)
    (hmono : StrictMono h) (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, J₀ ≤ j →
      (∀ t, t ≤ slopeCopyCut s h j →
        (t : ℝ) - C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius t) : ℝ)) ∧
      (∀ r, h j ≤ r → r ≤ slopeCopyCut s h (j + 1) →
        (slopeCopyCut s h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius r) : ℝ)) := by
  obtain ⟨C₁, hC₁, hBefore⟩ :=
    slopeInsertion_fresh_prefix_lower B a s y h J₀ hs hRandom hmono hgrowth hsep
  obtain ⟨C₂, hC₂, hAfter⟩ :=
    slopeInsertion_after_block_lower B a s y h J₀ hs hRandom hmono hgrowth hsep
  refine ⟨C₁ + 2 * C₂, by positivity, ?_⟩
  intro j hj
  constructor
  · intro t ht
    have hLower := hBefore j hj t ht
    have hlog := freshInformation_log_nonneg (h j)
    have hscale := mul_nonneg hC₂ hlog
    linarith only [hLower, hC₂, hscale]
  · intro r hr hcut
    have h := hAfter j hj r hr hcut
    have hscale := mul_le_mul_of_nonneg_left (freshInformation_log_mono hr) hC₂
    have hlog := mul_nonneg hC₁ (freshInformation_log_nonneg r)
    linarith only [h, hscale, hC₁, hC₂, hlog]

/-- Stull, arXiv:2102.00134v3, Proposition 16 with a logarithmic loss in
part (2). At the copy cut the lower bound is relative to the parameter
oracle. After the copy it holds for finite conditioning at precision `r`
on the slope and intercept. -/
theorem stull2102_proposition16
    (a b β : ℝ) (rate : ℕ → ℚ) (y : RealPoint)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
      IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w →
      (∀ j, 2 ^ h j ≤ h (j + 1)) →
      (∀ j, 0 < highDimensionIndexedCut rate h j ∧
        highDimensionIndexedCut rate h j < h j ∧
        h j < highDimensionIndexedCut rate h (j + 1)) →
      (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
      ∀ j, 0 < j →
        ((highDimensionIndexedCut rate h j : ℝ) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b) (euclideanOne (binaryReal w))
            (dyadicRadius (highDimensionIndexedCut rate h j)) : ℝ)) ∧
        (∀ r, h j ≤ r → r ≤ highDimensionIndexedCut rate h (j + 1) →
          (highDimensionIndexedCut rate h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
            (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) ∅
              (euclideanOne (binaryReal w)) (lineParameters a b) r r : ℝ)) := by
  obtain ⟨C₁, hC₁, hBefore⟩ :=
    indexedReciprocal_before_cut_information a b β hβ y hRandom rate
  obtain ⟨C₂, hC₂, hAfter⟩ :=
    indexedReciprocalBlockStream_after_lower_uniform a b β rate y hβ hRandom
  obtain ⟨D, d, hD, hd, hCondition⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales 1 2
      (by decide) (by decide) ∅ (lineParameters a b)
  refine ⟨C₁ + 2 * C₂ + D + d, by positivity, ?_⟩
  intro h n w hw hgrowth hsep hsq j hj
  constructor
  · have hCut := (hsep j).2.1.le
    have hLower := hBefore h n w hsep hgrowth hsq hw j (h j)
      (highDimensionIndexedCut rate h j) hj hCut le_rfl
    have hlog := freshInformation_log_nonneg (h j)
    have hscale := mul_nonneg (show 0 ≤ 2 * C₂ + D + d by positivity) hlog
    linarith only [hLower, hscale, hC₂, hD, hd]
  · intro r hr hcut
    have h := hAfter h n w hw hgrowth hsep j hj r hr hcut
    have hFinite := hCondition (euclideanOne (binaryReal w)) r r le_rfl
    change
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne (binaryReal w))
        (dyadicRadius r) : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) ∅
          (euclideanOne (binaryReal w)) (lineParameters a b) r r : ℝ) +
        D * Real.logb 2 ((r : ℝ) + 2) + d at hFinite
    have hscale := mul_le_mul_of_nonneg_left (freshInformation_log_mono hr) hC₂
    have hlog := mul_nonneg (add_nonneg hC₁ hd) (freshInformation_log_nonneg r)
    linarith only [h, hFinite, hscale, hlog, hC₁, hC₂, hD]

end Kolmogorov.PointToSet
