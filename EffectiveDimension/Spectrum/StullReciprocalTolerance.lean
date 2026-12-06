/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullReciprocalSelection

/-!
# The reciprocal crossing with tolerance 1/j

Stull, *The Dimension Spectrum Conjecture for Planar Lines*, arXiv:2102.00134v3,
Lemma 15. The canonical profile approaches the fixed target fast enough for
its rational stage rate and tolerance to give the printed `1/j` tolerance.
The copy cut remains the cut of the canonical rational profile.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem reciprocalTolerance_square_le_power (j : ℕ) (hj : 4 ≤ j) :
    j * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      have hmul : 4 * j ≤ j * j := Nat.mul_le_mul_right j hj
      rw [pow_succ]
      nlinarith only [hmul, ih, hj]

/-- The canonical dyadic rate error and the canonical copy allowance
fit within `1/j` at all sufficiently large stages of a positive target.
Stull, arXiv:2102.00134v3, Lemma 15, normalization of the tolerance. -/
theorem stull2102_canonical_rate_error (s : ℝ) (hs : 0 < s) (base : ℕ) :
    ∃ J : ℕ, 4 ≤ J ∧ ∀ j ≥ J,
      |(highDimensionIndexedRate s base j : ℝ) - s| +
        (highDimensionCopyTolerance j : ℝ) < 1 / (j : ℝ) := by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (1 / s)
  refine ⟨max 4 J₀, le_max_left _ _, ?_⟩
  intro j hj
  have hj₄ := (le_max_left 4 J₀).trans hj
  have hj₀ := (le_max_right 4 J₀).trans hj
  have hjReal : (4 : ℝ) ≤ j := by exact_mod_cast hj₄
  have hjPos : 0 < (j : ℝ) := by linarith only [hjReal]
  have hOneDiv : 1 / ((j : ℝ) + 2) < s := by
    have hJ : (J₀ : ℝ) ≤ j := by exact_mod_cast hj₀
    have h := mul_lt_mul_of_pos_right (hJ₀.trans_le hJ) hs
    rw [div_mul_cancel₀ _ hs.ne'] at h
    apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).mpr
    nlinarith only [h, hs]
  let D : ℝ := (2 : ℝ) ^ (base + j)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDR : (highDimensionUpperDyadicRate s base j : ℝ) =
      ((Nat.floor (D * s) : ℝ) + 1) / D := by
    simp [highDimensionUpperDyadicRate, D]
  have hUpperPos : s < (highDimensionUpperDyadicRate s base j : ℝ) := by
    rw [hDR]
    apply (lt_div_iff₀ hD).mpr
    have h := Nat.lt_floor_add_one (D * s)
    nlinarith only [h]
  have hUpperBound : (highDimensionUpperDyadicRate s base j : ℝ) ≤ s + 1 / D := by
    rw [hDR]
    apply (div_le_iff₀ hD).mpr
    have hfloor := Nat.floor_le (mul_nonneg hD.le hs.le)
    have hmul : (s + 1 / D) * D = s * D + 1 := by
      rw [add_mul, div_mul_cancel₀ _ hD.ne']
    rw [hmul]
    nlinarith only [hfloor]
  have hRate : (highDimensionIndexedRate s base j : ℝ) =
      (highDimensionUpperDyadicRate s base j : ℝ) := by
    have hRat : (1 : ℚ) / ((j : ℚ) + 2) ≤ highDimensionUpperDyadicRate s base j := by
      apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
        using (hOneDiv.trans hUpperPos).le
    rw [highDimensionIndexedRate, max_eq_left hRat]
  have hSquare : (j : ℝ) ^ 2 ≤ D := by
    have hNat : j ^ 2 ≤ 2 ^ j := by
      rw [pow_two]
      exact reciprocalTolerance_square_le_power j hj₄
    have hCast : (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by exact_mod_cast hNat
    refine hCast.trans ?_
    dsimp only [D]
    rw [pow_add]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hRateBound : |(highDimensionIndexedRate s base j : ℝ) - s| ≤ 1 / (j : ℝ) ^ 2 := by
    rw [hRate, abs_of_nonneg (sub_nonneg.mpr hUpperPos.le)]
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (j : ℝ) ^ 2) hSquare
    linarith only [hUpperBound, hinv]
  have hTauCast : (highDimensionCopyTolerance j : ℝ) =
      (1 / (64 * ((j : ℝ) + 3) ^ 2)) / 256 := by
    norm_num [highDimensionCopyTolerance, highDimensionFreshTolerance, add_assoc]
  have hTauBound : (highDimensionCopyTolerance j : ℝ) ≤ 1 / (j : ℝ) ^ 2 := by
    rw [hTauCast]
    have hden : (j : ℝ) ^ 2 ≤ 64 * ((j : ℝ) + 3) ^ 2 := by
      nlinarith only [hjPos, sq_nonneg (j : ℝ)]
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hden)
    have hnonneg : 0 ≤ (1 : ℝ) / (64 * ((j : ℝ) + 3) ^ 2) := by positivity
    linarith only [hnonneg]
  have hStrict : 2 / (j : ℝ) ^ 2 < 1 / (j : ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) hjPos).mpr
    have hprod : 0 < (j : ℝ) * ((j : ℝ) - 2) :=
      mul_pos hjPos (by linarith only [hjReal])
    nlinarith only [hprod]
  have hTwo : 1 / (j : ℝ) ^ 2 + 1 / (j : ℝ) ^ 2 = 2 / (j : ℝ) ^ 2 := by ring
  exact ((add_le_add hRateBound hTauBound).trans_eq hTwo).trans_lt hStrict

/-- For the canonical rational copy profile, one finite word and one
precision witness the `r/j` error at the fixed target `1+s` for every
extension of the word. All copy-block precisions also obey the normalized
lower bound. Stull, arXiv:2102.00134v3, Lemma 15, with its canonical profile cut. -/
theorem stull2102_lemma15_stage_tolerance
    (a b d β lam s : ℝ) (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (ha : a ≠ 0) (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (hs : 0 < s ∧ s < 1) (y : RealPoint)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y) :
    ∃ (base : ℕ) (copyNeed : ℕ → ℕ) (J : ℕ),
      2 ≤ base ∧ 4 ≤ J ∧ ∀ (freshNeed h n : ℕ → ℕ) (w : ℕ → Bool),
        let rate := highDimensionIndexedRate s base
        IsIndexedHighDimensionScaleSchedule a b d rate copyNeed freshNeed h →
        IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w →
        ∀ j ≥ J,
          let S := highDimensionIndexedCut rate h j
          let H := h j
          let pref := binaryPrefix w S
          ∃ (k r₀ : ℕ), k ≤ H - S ∧ S < r₀ ∧ r₀ ≤ H ∧
            ∀ x : ℝ, 0 ≤ x ∧ x < 1 →
              binaryPrefix (signedBinaryBit x) H =
                pref ++ reciprocalContinuationWord β (H - S) k →
              (∀ r, S ≤ r → r ≤ H →
                (1 + s - 1 / (j : ℝ)) * (r : ℝ) ≤
                  (precisionComplexityNat (euclideanPresentation 2) ∅
                    (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
              |(precisionComplexityNat (euclideanPresentation 2) ∅
                  (linePoint a b x) (dyadicRadius r₀) : ℝ) -
                (1 + s) * (r₀ : ℝ)| < (r₀ : ℝ) / (j : ℝ) := by
  obtain ⟨base, hBase, _, hProfile⟩ := exists_highDimensionIndexedRate s ⟨hs.1.le, hs.2⟩
  let rate := highDimensionIndexedRate s base
  let tau := highDimensionCopyTolerance
  obtain ⟨copyNeed, hSelect⟩ := stull2102_lemma15 a b d β lam s hd hDim ha hβ hlam hDyadic
    rate highDimensionFreshTolerance tau hProfile y hRandom
  obtain ⟨J, hJ, hError⟩ := stull2102_canonical_rate_error s hs.1 base
  refine ⟨base, copyNeed, J, hBase, hJ, ?_⟩
  intro freshNeed h n w
  dsimp only
  intro hStage hw j hj
  have hjPos : 0 < j := by omega
  obtain ⟨k, r₀, hk, hr₀S, hr₀H, hWord⟩ := hSelect freshNeed h n w hStage hw j hjPos
  refine ⟨k, r₀, hk, hr₀S, hr₀H, ?_⟩
  intro x hx hPrefix
  obtain ⟨hLower, hNear⟩ := hWord x hx hPrefix
  have hErr : |(rate j : ℝ) - s| + (tau j : ℝ) < 1 / (j : ℝ) := hError j hj
  have hcoef : 1 + s - 1 / (j : ℝ) ≤ 1 + (rate j : ℝ) - (tau j : ℝ) := by
    have hAbs := (abs_le.mp (le_rfl : |(rate j : ℝ) - s| ≤ |(rate j : ℝ) - s|)).1
    linarith only [hErr, hAbs]
  constructor
  · intro r hrS hrH
    exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg r)).trans (hLower r hrS hrH)
  · let K : ℝ := precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r₀)
    let rr : ℝ := r₀
    let t₀ : ℝ := (1 + (rate j : ℝ)) * rr
    let t₁ : ℝ := (1 + s) * rr
    have hrpos : 0 < rr := Nat.cast_pos.mpr (by omega)
    have hTranslation : |t₀ - t₁| = |(rate j : ℝ) - s| * rr := by
      have hEq : t₀ - t₁ = ((rate j : ℝ) - s) * rr := by dsimp only [t₀, t₁]; ring
      rw [hEq, abs_mul, abs_of_nonneg hrpos.le]
    have hTriangle : |K - t₁| ≤ |K - t₀| + |t₀ - t₁| := by
      rw [show K - t₁ = (K - t₀) + (t₀ - t₁) by ring]
      exact abs_add_le _ _
    have hNear' : |K - t₀| < (tau j : ℝ) * rr := hNear
    change |K - t₁| < rr / (j : ℝ)
    rw [show rr / (j : ℝ) = (1 / (j : ℝ)) * rr by ring]
    have hE := mul_lt_mul_of_pos_right hErr hrpos
    rw [hTranslation] at hTriangle
    nlinarith only [hTriangle, hNear', hE]

end Kolmogorov.PointToSet
