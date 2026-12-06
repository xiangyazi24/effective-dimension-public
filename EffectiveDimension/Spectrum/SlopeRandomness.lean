/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeInsertionPrecisionBounds

/-!
# Lower rates between successive slope-copy cuts

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Lemma 11 and Theorem 9. The regional precision bounds yield a lower rate
through the next copy cut.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- In every region up to the next copy cut, the lower
precision-complexity rate of the inserted abscissa is at least
s, with stage-local logarithmic overhead.
Stull (2022), Lemma 11, interpolation between copy blocks. -/
theorem slopeInsertion_random_prefix_local
    (B : Set ℕ) (a s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1)
    (hRandom : IsRelativePrefixRandom B y)
    (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r t : ℕ, h j ≤ r → t ≤ r →
        t ≤ slopeCopyCut s h (j + 1) →
        s * (t : ℝ) -
          C * (Real.logb 2 ((r : ℝ) + 2) +
            Real.logb 2 ((h j : ℝ) + 2)) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne
              (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius t) : ℝ) := by
  obtain ⟨cFresh, hcFresh, hFresh⟩ :=
    slopeInsertion_fresh_prefix_lower
      B a s y h J₀ hs hRandom hmono hgrowth hsep
  obtain ⟨cAfter, hcAfter, hAfter⟩ :=
    slopeInsertion_after_block_lower
      B a s y h J₀ hs hRandom hmono hgrowth hsep
  let C : ℝ := cFresh + cAfter + 4
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro j hj r t hr ht htNext
  let H : ℕ := h j
  let q : ℕ := slopeCopyCut s h j
  let X : EuclideanSpace ℝ (Fin 1) :=
    euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)
  let LR : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let LT : ℝ := Real.logb 2 ((t : ℝ) + 2)
  let LH : ℝ := Real.logb 2 ((H : ℝ) + 2)
  have hqH : q < H := by
    simpa only [q, H] using (hsep j hj).2
  have hHReal : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hRReal : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hTReal : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hLR : 0 ≤ LR := by
    dsimp only [LR]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2) (by linarith only [hRReal])
  have hLH : 0 ≤ LH := by
    dsimp only [LH]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2) (by linarith only [hHReal])
  have hLT : 0 ≤ LT := by
    dsimp only [LT]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2) (by linarith only [hTReal])
  have hLogT : LT ≤ LR := by
    dsimp only [LT, LR]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hh : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht
    linarith only [hh]
  have hFloor :
      s * (H : ℝ) < (q : ℝ) + 1 := by
    have hmul : 0 ≤ s * (H : ℝ) :=
      mul_nonneg hs.1.le hHReal
    have hh :
        ⌊s * (H : ℝ)⌋₊ < q + 1 := by
      dsimp only [q, H, slopeCopyCut]
      omega
    have hf := (Nat.floor_lt hmul).mp hh
    simpa only [Nat.cast_add, Nat.cast_one] using hf
  have hBoundCoeffFresh : cFresh ≤ C := by
    dsimp only [C]
    linarith only [hcAfter]
  have hBoundCoeffAfter : cAfter ≤ C := by
    dsimp only [C]
    linarith only [hcFresh]
  have hBoundConst : cFresh + 1 ≤ C ∧ cAfter + 1 ≤ C := by
    dsimp only [C]
    constructor <;> linarith only [hcFresh, hcAfter]
  have hLogSum : 0 ≤ LR + LH := add_nonneg hLR hLH
  change
    s * (t : ℝ) - C * (LR + LH) - C ≤
      (precisionComplexityNat (euclideanPresentation 1) B X
        (dyadicRadius t) : ℝ)
  by_cases htq : t ≤ q
  · have hf :
        (t : ℝ) - cFresh * LH - cFresh ≤
          (precisionComplexityNat (euclideanPresentation 1) B X
            (dyadicRadius t) : ℝ) := by
      simpa only [X, LH, H, q] using
        hFresh j hj t (by simpa only [q] using htq)
    have hsRate : s * (t : ℝ) ≤ (t : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hs.2.le hTReal
      simpa only [one_mul] using hh
    have hCoeffScale :=
      mul_le_mul_of_nonneg_right hBoundCoeffFresh hLH
    have hExtra : 0 ≤ C * LR := mul_nonneg hC hLR
    linarith only [hf, hsRate, hCoeffScale,
      hExtra, hBoundConst.1]
  · by_cases htH : t ≤ H
    · have hqt : q ≤ t := by omega
      have hqScale :
          (precisionComplexityNat (euclideanPresentation 1) B X
            (dyadicRadius q) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1) B X
            (dyadicRadius t) : ℝ) := by
        have hh :=
          euclideanPrecisionComplexityNat_scale_monotone
            1 B X q t hqt
        exact_mod_cast hh
      have hf :
          (q : ℝ) - cFresh * LH - cFresh ≤
            (precisionComplexityNat (euclideanPresentation 1) B X
              (dyadicRadius q) : ℝ) := by
        simpa only [X, LH, H, q] using hFresh j hj q le_rfl
      have htrate : s * (t : ℝ) < (q : ℝ) + 1 := by
        have hcast : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH
        have hmul := mul_le_mul_of_nonneg_left hcast hs.1.le
        linarith only [hmul, hFloor]
      have hCoeffScale :=
        mul_le_mul_of_nonneg_right hBoundCoeffFresh hLH
      have hExtra : 0 ≤ C * LR := mul_nonneg hC hLR
      linarith only [hf, hqScale, htrate,
        hCoeffScale, hExtra, hBoundConst.1]
    · have hHt : H ≤ t := by omega
      have ha :
          (q : ℝ) + ((t : ℝ) - (H : ℝ)) -
            cAfter * (LT + LH) - cAfter ≤
          (precisionComplexityNat (euclideanPresentation 1) B X
            (dyadicRadius t) : ℝ) := by
        simpa only [X, q, H, LT, LH] using
          hAfter j hj t (by simpa only [H] using hHt) htNext
      have hgapReal :
          (0 : ℝ) ≤ (t : ℝ) - (H : ℝ) := by
        have hh : (H : ℝ) ≤ (t : ℝ) := by exact_mod_cast hHt
        linarith only [hh]
      have hrate :
          s * (t : ℝ) ≤
            (q : ℝ) + ((t : ℝ) - (H : ℝ)) + 1 := by
        have hh := mul_le_mul_of_nonneg_right hs.2.le hgapReal
        have hbound :
            s * ((t : ℝ) - (H : ℝ)) ≤
              (t : ℝ) - (H : ℝ) := by
          simpa only [one_mul] using hh
        linarith only [hFloor, hbound]
      have hLogScale :=
        mul_le_mul_of_nonneg_left hLogT hcAfter
      have hCoeffScale :=
        mul_le_mul_of_nonneg_right hBoundCoeffAfter hLogSum
      linarith only [ha, hrate, hLogScale,
        hCoeffScale, hBoundConst.2]


end Kolmogorov.PointToSet
