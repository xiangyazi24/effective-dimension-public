/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRecovery
import EffectiveDimension.Spectrum.StullRandomBlockStages
import EffectiveDimension.Spectrum.LowDimensionCopyRegion
import EffectiveDimension.Spectrum.LowDimensionRandomRegion

/-!
# Separated slope-copy estimates on a common abscissa

Stull, *The dimension spectrum conjecture for planar lines*,
arXiv:2102.00134v3, Section 4.2, Lemmas 10–13.

Use the actual sparse first-hitting schedule and omit the finitely
many stages before separation in the bit construction. The finite
initial conditional-complexity estimates can be absorbed into the
logarithmic constant. For a bounded-deficiency relative filler,
the sharp fresh-region error of Lemma 11 is logarithmic in the
preceding copy endpoint. All four estimates refer to a single
separated-tail abscissa.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Stull (arXiv:2102.00134v3), Lemma 10, on the separated-tail
construction of Section 4.2. The recovery estimate holds at all stages
with a constant independent of the stage and precision: the finitely
many stages omitted from copying contribute only a finite maximum of
conditional precision complexities. No copied-digit identity is
asserted in those omitted stages. -/
theorem stull2102_lemma10_all_stages
    (a b y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
      slopeCopyCut s h j < r → r ≤ h j →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
        (lineParameters a b)
        (linePoint a b (slopeInsertedAbscissa a y s h J₀))
        (r - slopeCopyCut s h j) r : ℝ) ≤
        C * (Real.logb 2 ((h j : ℝ) + 2) + 1) := by
  obtain ⟨C, hC, hRecovery⟩ :=
    slopeInsertion_recovers_parameters a b y s h J₀ hsep
  let K : ℕ → ℕ → ℕ := fun j r =>
    conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
      (lineParameters a b)
      (linePoint a b (slopeInsertedAbscissa a y s h J₀))
      (r - slopeCopyCut s h j) r
  let M : ℕ → ℕ := fun j => (Finset.range (h j + 1)).sup (K j)
  let N : ℕ := (Finset.range J₀).sup M
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hCN : 0 ≤ C + (N : ℝ) := add_nonneg hC hN
  refine ⟨C + (N : ℝ), hCN, ?_⟩
  intro j r hcut hr
  have hlog := stullRandomBlock_log_nonneg (h j)
  have hfactor : (1 : ℝ) ≤ Real.logb 2 ((h j : ℝ) + 2) + 1 := by
    linarith only [hlog]
  have hfactor0 : 0 ≤ Real.logb 2 ((h j : ℝ) + 2) + 1 :=
    zero_le_one.trans hfactor
  by_cases hj : J₀ ≤ j
  · calc
      _ ≤ C * Real.logb 2 ((h j : ℝ) + 2) + C :=
        hRecovery j hj r hcut hr
      _ = C * (Real.logb 2 ((h j : ℝ) + 2) + 1) := by ring
      _ ≤ (C + (N : ℝ)) * (Real.logb 2 ((h j : ℝ) + 2) + 1) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) hfactor0
  · have hj' : j < J₀ := lt_of_not_ge hj
    have hKM : K j r ≤ M j :=
      Finset.le_sup (s := Finset.range (h j + 1)) (f := K j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    have hMN : M j ≤ N :=
      Finset.le_sup (s := Finset.range J₀) (f := M)
        (Finset.mem_range.mpr hj')
    have hKN : (K j r : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hKM.trans hMN
    change (K j r : ℝ) ≤ _
    calc
      _ ≤ (N : ℝ) := hKN
      _ ≤ C + (N : ℝ) := le_add_of_nonneg_left hC
      _ ≤ (C + (N : ℝ)) * (Real.logb 2 ((h j : ℝ) + 2) + 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor hCN

/-- Stull (arXiv:2102.00134v3), Section 4.2, Lemmas 10–13, with
separated copy blocks and a bounded-deficiency relative filler.
For the actual first-hitting schedule, choose one separation threshold
and the corresponding single abscissa. The parameter recovery and both
filler-complexity estimates hold at every stage. For every positive
rate tolerance, both the copied and the fresh intervals have the
claimed lower complexity rate at all sufficiently late stages.
The threshold for the abscissa is chosen before the tolerance. -/
theorem stull2102_separated_copy_lemmas
    (a b d s : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < d)
    (h : ℕ → ℕ) (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (y : RealPoint)
    (hy : StullRandomBlockFiller (lineParameterOracle ∅ a b) y) :
    ∃ J₀ : ℕ, IsSeparatedSlopeBlockSchedule s h J₀ ∧
      let x := slopeInsertedAbscissa a (y 0) s h J₀
      let B := lineParameterOracle ∅ a b
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ,
        slopeCopyCut s h j < r → r ≤ h j →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
          (lineParameters a b) (linePoint a b x)
          (r - slopeCopyCut s h j) r : ℝ) ≤
          C * (Real.logb 2 ((h j : ℝ) + 2) + 1)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j,
        (∀ t : ℕ, t ≤ slopeCopyCut s h j →
          (t : ℝ) - C * (Real.logb 2 ((h j : ℝ) + 2) + 1) ≤
            (precisionComplexityNat (euclideanPresentation 1) B
              (euclideanOne x) (dyadicRadius t) : ℝ)) ∧
        (∀ r : ℕ, h j ≤ r → r ≤ slopeCopyCut s h (j+1) →
          (slopeCopyCut s h j : ℝ) + (r : ℝ) - (h j : ℝ) -
            C * (Real.logb 2 ((h j : ℝ) + 2) + 1) ≤
            (precisionComplexityNat (euclideanPresentation 1) B
              (euclideanOne x) (dyadicRadius r) : ℝ))) ∧
      (∀ γ : ℝ, 0 < γ → ∃ J : ℕ, ∀ j, J ≤ j →
        (∀ r : ℕ, slopeCopyCut s h j < r → r ≤ h j →
          (d+s-γ) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
        (∀ r : ℕ, h j < r → r ≤ slopeCopyCut s h (j+1) →
          (d+s-γ) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b x) (dyadicRadius r) : ℝ))) := by
  have hsOne : 0 < s ∧ s < 1 := ⟨hs.1, hs.2.trans_le hd.2⟩
  have hmono : StrictMono h := hStage.2.1
  have hgrowth : ∀ j : ℕ, 2 ^ h j ≤ h (j + 1) := hStage.growth
  obtain ⟨J₀, hsep⟩ := exists_separatedSlopeBlockSchedule hStage hsOne
  refine ⟨J₀, hsep, ?_⟩
  dsimp only
  refine ⟨stull2102_lemma10_all_stages a b (y 0) s h J₀ hsep, ?_, ?_⟩
  · obtain ⟨C, hC, hFiller⟩ :=
      stull2102_lemma11_all_stages (lineParameterOracle ∅ a b)
        a s y h J₀ hsOne hy hmono hgrowth hsep
    refine ⟨C, hC, fun j => ?_⟩
    constructor
    · intro t ht
      have htBound := (hFiller j).1 t ht
      rw [mul_add, mul_one]
      linarith only [htBound]
    · intro r hr hnext
      have hrBound := (hFiller j).2 r hr hnext
      rw [mul_add, mul_one]
      linarith only [hrBound]
  · intro γ hγ
    have hRandom := hy.isRelativePrefixRandom
    obtain ⟨Jcopy, hCopy⟩ :=
      slopeInsertion_copyRegion_lower a b d s γ hd hDim hs hγ
        h y J₀ hStage hRandom hsep
    obtain ⟨Jfresh, hFresh⟩ :=
      slopeInsertion_randomRegion_lower a b d s γ hd hDim hs hγ
        h y J₀ hStage hRandom hsep
    refine ⟨max Jcopy Jfresh, fun j hj => ?_⟩
    have hjcopy : Jcopy ≤ j := (le_max_left Jcopy Jfresh).trans hj
    have hjfresh : Jfresh ≤ j := (le_max_right Jcopy Jfresh).trans hj
    exact ⟨hCopy j hjcopy, hFresh j hjfresh⟩

end

end Kolmogorov.PointToSet
