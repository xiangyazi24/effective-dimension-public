/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullRandomBlock

/-!
# Random block lower bounds at every stage

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Lemma 11. The stages preceding separation have bounded precisions, so a
single larger constant accounts for those stages.
-/

namespace Kolmogorov.PointToSet

/-- Both clauses of Stull's Lemma 11 hold at every stage, including the
finitely many stages preceding the separated schedule. -/
theorem stull2102_lemma11_all_stages
    (B : Set ℕ) (a s : ℝ) (y : RealPoint) (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1) (hFiller : StullRandomBlockFiller B y) (hmono : StrictMono h)
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1)) (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      (∀ t, t ≤ slopeCopyCut s h j →
        (t : ℝ) - C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius t) : ℝ)) ∧
      (∀ r, h j ≤ r → r ≤ slopeCopyCut s h (j + 1) →
        (slopeCopyCut s h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius r) : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := stull2102_lemma11_exact B a s y h J₀ hs hFiller hmono hgrowth hsep
  let C' := C + 2 * (h J₀ : ℝ) + 2
  have hCC' : C ≤ C' := by
    dsimp [C']
    linarith only [Nat.cast_nonneg (α := ℝ) (h J₀)]
  have hC' := hC.trans hCC'
  have hcut (i : ℕ) : (slopeCopyCut s h i : ℝ) ≤ (h i : ℝ) := by
    change (⌊s * (h i : ℝ)⌋₊ : ℝ) ≤ (h i : ℝ)
    exact (Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg _))).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2.le (Nat.cast_nonneg (α := ℝ) (h i)))
  refine ⟨C', hC', fun j => ?_⟩
  have hlog := stullRandomBlock_log_nonneg (h j)
  by_cases hj : J₀ ≤ j
  · have hcost := mul_le_mul_of_nonneg_right hCC' hlog
    constructor
    · intro t ht
      linarith only [(hbound j hj).1 t ht, hCC', hcost]
    · intro r hr hnext
      linarith only [(hbound j hj).2 r hr hnext, hCC', hcost]
  · have hj' : j + 1 ≤ J₀ := by omega
    have hscale (i : ℕ) (hi : i ≤ J₀) : (slopeCopyCut s h i : ℝ) ≤ (h J₀ : ℝ) :=
      (hcut i).trans (by exact_mod_cast hmono.monotone hi)
    have hjcut := hscale j (by omega)
    have hnext := hscale (j + 1) hj'
    have hcost := mul_nonneg hC' hlog
    have hlarge : 2 * (h J₀ : ℝ) ≤ C' := by dsimp [C']; linarith only [hC]
    constructor
    · intro t ht
      have ht' : (t : ℝ) ≤ (slopeCopyCut s h j : ℝ) := by exact_mod_cast ht
      have hsmall : (t : ℝ) - C' * Real.logb 2 ((h j : ℝ) + 2) - C' ≤ 0 := by
        linarith only [ht', hjcut, hlarge, hcost, Nat.cast_nonneg (α := ℝ) (h J₀)]
      exact hsmall.trans (Nat.cast_nonneg _)
    · intro r _ hr
      have hr' : (r : ℝ) ≤ (slopeCopyCut s h (j + 1) : ℝ) := by exact_mod_cast hr
      have hsmall : (slopeCopyCut s h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
          C' * Real.logb 2 ((h j : ℝ) + 2) - C' ≤ 0 := by
        linarith only [hr', hnext, hjcut, hlarge, hcost, Nat.cast_nonneg (α := ℝ) (h j)]
      exact hsmall.trans (Nat.cast_nonneg _)

end Kolmogorov.PointToSet
