/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionSelectedScales
import EffectiveDimension.Spectrum.HighDimensionFreshRegion
import EffectiveDimension.Spectrum.HighDimensionIndexedLiminf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Indexed copy and fresh rates

A common sparse schedule supports the copied-region and fresh-region
precision estimates, with errors tending to zero. The upper witnesses
occur inside copied intervals.
Stull (2022), Theorem 14, Section 5.2; Stull (2025), Section 5.3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- One indexed reciprocal stream simultaneously has vanishing-error
lower information bounds at every precision after the first stage
and an upper witness at every completed positive stage.
Stull (2022), Theorem 14, sparse indexed construction. -/
theorem highDimension_indexed_rates
    (a b d β lam s : ℝ)
    (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (ha : a ≠ 0)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ (h : ℕ → ℕ) (x : ℝ) (e : ℕ → ℝ),
      StrictMono h ∧
      (∀ j, 0 ≤ e j) ∧
      Tendsto e atTop (nhds 0) ∧
      (∀ j, 0 < j →
        ∀ r, h (j - 1) < r → r ≤ h j →
          (1 + (rate j : ℝ) - e j) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
      (∀ j, 0 < j →
        ∃ r, h (j - 1) < r ∧ r ≤ h j ∧
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) ≤
              (1 + (rate j : ℝ) + e j) * (r : ℝ)) := by
  obtain ⟨copyNeed, hCopies⟩ :=
    indexedReciprocal_selected_scales
      a b d β lam s hd hDim hβ hlam hDyadic
      rate gamma tau hProfile y hRandom
  obtain ⟨freshNeed, eFresh, hEFresh, hFreshLimit, hFresh⟩ :=
    highDimension_freshRegion_lower_indexed
      a b d β lam s hd hDim ha hβ hlam hDyadic
      rate gamma tau hProfile y hRandom
  obtain ⟨h, hStage⟩ :=
    exists_indexedHighDimensionScaleSchedule
      a b d s hd hDim rate gamma tau hProfile
      copyNeed freshNeed
  obtain ⟨nSeq, wStream, hwStream, hCopy⟩ :=
    hCopies freshNeed h hStage
  let x : ℝ := binaryReal wStream
  let e : ℕ → ℝ := fun j => eFresh j + 2 * (tau j : ℝ)
  have hTauNonneg (j : ℕ) : 0 ≤ (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1.le
  have heNonneg : ∀ j, 0 ≤ e j := by
    intro j
    dsimp only [e]
    have he := hEFresh j
    have ht := hTauNonneg j
    linarith only [he, ht]
  have hTauLimit :
      Tendsto (fun j : ℕ => (tau j : ℝ)) atTop (nhds 0) :=
    hProfile.2.2.2.2.2.2.2
  have heLimit : Tendsto e atTop (nhds 0) := by
    have hsum := hFreshLimit.add (hTauLimit.const_mul (2 : ℝ))
    simpa only [e, mul_zero, zero_add] using hsum
  have hMono : StrictMono h := hStage.1.2.1
  have hCut : ∀ j, 0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1) :=
    hStage.2.1
  have hCopyLower : ∀ j, 0 < j → ∀ r,
      highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
      (1 + (rate j : ℝ) - 2 * (tau j : ℝ)) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ) := by
    intro j hj r hrCut hrH
    exact (hCopy j hj).1 r hrCut hrH
  have hFreshLower :=
    hFresh copyNeed h nSeq wStream hStage hwStream hCopyLower
  refine ⟨h, x, e, hMono, heNonneg, heLimit, ?_, ?_⟩
  · intro j hj r hrPrev hrH
    by_cases hrCut : r ≤ highDimensionIndexedCut rate h j
    · have hBound := hFreshLower j hj r hrPrev hrCut
      have hCoef :
          1 + (rate j : ℝ) - e j ≤
            1 + (rate j : ℝ) - eFresh j := by
        dsimp only [e]
        have ht := hTauNonneg j
        linarith only [ht]
      have hScaled := mul_le_mul_of_nonneg_right hCoef
        (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))
      exact hScaled.trans hBound
    · have hrAtCut : highDimensionIndexedCut rate h j ≤ r := by
        omega
      have hBound := hCopyLower j hj r hrAtCut hrH
      have hCoef :
          1 + (rate j : ℝ) - e j ≤
            1 + (rate j : ℝ) - 2 * (tau j : ℝ) := by
        dsimp only [e]
        have he := hEFresh j
        linarith only [he]
      have hScaled := mul_le_mul_of_nonneg_right hCoef
        (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))
      exact hScaled.trans hBound
  · intro j hj
    obtain ⟨r, hrCut, hrH, hrUpper⟩ := (hCopy j hj).2
    have hPrevCut :
        h (j - 1) < highDimensionIndexedCut rate h j := by
      have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
      simpa only [hstep] using (hCut (j - 1)).2.2
    refine ⟨r, hPrevCut.trans_le hrCut, hrH, ?_⟩
    have hCoef :
        1 + (rate j : ℝ) + 2 * (tau j : ℝ) ≤
          1 + (rate j : ℝ) + e j := by
      dsimp only [e]
      have he := hEFresh j
      linarith only [he]
    have hScaled := mul_le_mul_of_nonneg_right hCoef
      (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))
    exact hrUpper.trans hScaled

end Kolmogorov.PointToSet
