/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.RelativeMartinLofRandomReal
import EffectiveDimension.Spectrum.StullRandomBlockStages
import EffectiveDimension.Spectrum.LowDimensionUpper

/-!
# Martin-Löf random fillers for Stull's copy blocks

Stull, arXiv:2102.00134v3, Section 4.2, Lemma 11.
Relative Martin-Löf randomness supplies the constant deficiency needed
for the sharp bounds on the separated-tail copy construction.
-/

namespace Kolmogorov.PointToSet

/-- A real in the unit interval that is Martin-Löf random relative to
the oracle is a bounded-deficiency filler for Stull's Lemma 11. -/
theorem IsRelativeMartinLofRandomReal.stullRandomBlockFiller
    {B : Set ℕ} {y : RealPoint} (hy₀ : 0 ≤ y 0) (hy₁ : y 0 < 1)
    (hy : IsRelativeMartinLofRandomReal B (y 0)) : StullRandomBlockFiller B y := by
  obtain ⟨n, hn⟩ := hy.boundedPrecisionDeficiency
  obtain ⟨c, hc⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  have heq : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  refine ⟨hy₀, hy₁, (n : ℝ) + c, by positivity, fun r => ?_⟩
  have hcmp : precisionComplexityNat realPresentation B (y 0) (dyadicRadius r) ≤
      precisionComplexityNat (euclideanPresentation 1) B y (dyadicRadius r) + c := by
    simpa only [heq] using (hc (y 0) r).1
  have h : r ≤ precisionComplexityNat (euclideanPresentation 1) B y (dyadicRadius r) + c + n :=
    (hn r).trans (Nat.add_le_add_right hcmp n)
  have hr : (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B y (dyadicRadius r) : ℝ) + c + n := by
    exact_mod_cast h
  linarith only [hr]

/-- Stull (arXiv:2102.00134v3), Lemma 11(1)–(2), with the printed
relative Martin-Löf randomness hypothesis. On the separated-tail
construction (copy from stage `J₀` onward), both bounds hold at every
stage with one constant. When all blocks are separated, `J₀ = 0`
gives the original copy instructions at every stage. The unfloored
leading term in clause (2) costs at most one more than the floored one. -/
theorem stull2102_lemma11_martinLofRandom
    (a b s : ℝ) (y : RealPoint) (h : ℕ → ℕ) (J₀ : ℕ)
    (hs : 0 < s ∧ s < 1) (hy₀ : 0 ≤ y 0) (hy₁ : y 0 < 1)
    (hy : IsRelativeMartinLofRandomReal (lineParameterOracle ∅ a b) (y 0))
    (hmono : StrictMono h) (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1))
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      (∀ t : ℕ, (t : ℝ) ≤ s * (h j : ℝ) →
        (t : ℝ) - C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) (lineParameterOracle ∅ a b)
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius t) : ℝ)) ∧
      (∀ r : ℕ, h j ≤ r → (r : ℝ) ≤ s * (h (j + 1) : ℝ) →
        s * (h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
          C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) (lineParameterOracle ∅ a b)
            (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius r) : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := stull2102_lemma11_all_stages
    (lineParameterOracle ∅ a b) a s y h J₀ hs
    (hy.stullRandomBlockFiller hy₀ hy₁) hmono hgrowth hsep
  refine ⟨C + 1, by positivity, fun j => ⟨?_, ?_⟩⟩
  · intro t ht
    have ht' : t ≤ slopeCopyCut s h j := Nat.le_floor ht
    have hl := stullRandomBlock_log_nonneg (h j)
    linarith only [(hc j).1 t ht', hl]
  · intro r hr hnext
    have hr' : r ≤ slopeCopyCut s h (j + 1) := Nat.le_floor hnext
    have hfloor : s * (h j : ℝ) < (slopeCopyCut s h j : ℝ) + 1 := by
      exact Nat.lt_floor_add_one _
    have hl := stullRandomBlock_log_nonneg (h j)
    linarith only [(hc j).2 r hr hr', hfloor, hl]

/-- Stull (arXiv:2102.00134v3), Lemma 11(1)–(2), on the actual
first-hitting schedule of Section 4.2. A separation threshold exists
for every such schedule at a rate below the line dimension; omitting
the finitely many earlier copy blocks gives one abscissa satisfying
both inequalities at every stage. -/
theorem stull2102_lemma11_martinLofRandom_firstHitting
    (a b d s : ℝ) (y : RealPoint) (h : ℕ → ℕ)
    (hd : d ≤ 1) (hs : 0 < s ∧ s < d)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hy₀ : 0 ≤ y 0) (hy₁ : y 0 < 1)
    (hy : IsRelativeMartinLofRandomReal (lineParameterOracle ∅ a b) (y 0)) :
    ∃ J₀ : ℕ, IsSeparatedSlopeBlockSchedule s h J₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
        (∀ t : ℕ, (t : ℝ) ≤ s * (h j : ℝ) →
          (t : ℝ) - C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
            (precisionComplexityNat (euclideanPresentation 1) (lineParameterOracle ∅ a b)
              (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius t) : ℝ)) ∧
        (∀ r : ℕ, h j ≤ r → (r : ℝ) ≤ s * (h (j + 1) : ℝ) →
          s * (h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
            C * Real.logb 2 ((h j : ℝ) + 2) - C ≤
            (precisionComplexityNat (euclideanPresentation 1) (lineParameterOracle ∅ a b)
              (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀)) (dyadicRadius r) : ℝ)) := by
  have hsOne : 0 < s ∧ s < 1 := ⟨hs.1, hs.2.trans_le hd⟩
  obtain ⟨J₀, hsep⟩ := exists_separatedSlopeBlockSchedule hStage hsOne
  exact ⟨J₀, hsep, stull2102_lemma11_martinLofRandom a b s y h J₀ hsOne
    hy₀ hy₁ hy hStage.2.1 hStage.growth hsep⟩

end Kolmogorov.PointToSet
