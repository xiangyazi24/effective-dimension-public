/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionSelectedScales
import EffectiveDimension.Spectrum.HighDimensionFreshRegion
import EffectiveDimension.Spectrum.HighDimensionIndexedScaleSchedule
import EffectiveDimension.Spectrum.HighDimensionIndexedLiminf
import Mathlib.Tactic.Linarith

/-!
# Simultaneous indexed interval estimates

The normalized reciprocal construction gives the upper dimension
bound and both eventual interval lower estimates for one canonical
stream. Stull (2022), arXiv:2102.00134v3, Propositions 17 and 18
and Lemma 19, with the corrected indexed construction.
-/

namespace Kolmogorov.PointToSet

open Filter Topology
open scoped Topology ENNReal Computability

noncomputable section

/-- For a positive target copying fraction below one and a fixed
normalized reciprocal, there is one canonical indexed stream
whose lower point dimension is at most one plus the target and
whose copied and fresh intervals both eventually satisfy the
corresponding lower information bound at every precision.
Stull (2022), arXiv:2102.00134v3, Propositions 17 and 18 and
Lemma 19, corrected indexed versions. The scale schedule is
the indexed admissible schedule, not the original first-hitting
schedule; the general original fixed-cut construction is not
asserted here. -/
theorem stull2102_indexed_interval_estimates
    (a b d β lam s : ℝ) (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (ha : a ≠ 0) (hβ : 0 < β ∧ β < 1/8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ)^k)⁻¹)
    (hs : 0 < s ∧ s < 1) (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint) (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ (copyNeed freshNeed h n : ℕ → ℕ) (w : ℕ → Bool),
      IsIndexedHighDimensionScaleSchedule a b d rate copyNeed freshNeed h ∧
      IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w ∧
      HasCanonicalBinaryExpansion w ∧
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b (binaryReal w))).1 ≤ ENNReal.ofReal (1+s) ∧
      (∀ γ : ℝ, 0 < γ → ∃ J : ℕ, 0 < J ∧ ∀ j, J ≤ j →
        (∀ r : ℕ, highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
          (1+s-γ) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ)) ∧
        (∀ r : ℕ, h (j-1) < r → r ≤ highDimensionIndexedCut rate h j →
          (1+s-γ) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ))) := by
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
      a b d s hd hDim rate gamma tau hProfile copyNeed freshNeed
  obtain ⟨n, w, hStream, hCopy⟩ :=
    hCopies freshNeed h hStage
  have hMono : StrictMono h := hStage.1.2.1
  have hCut : ∀ j, 0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1) :=
    hStage.2.1
  have hCanonical : HasCanonicalBinaryExpansion w :=
    indexedReciprocalBlockStream_canonical
      β rate h n (signedBinaryBit (y 0)) w hβ hMono
      (fun j _ => ⟨(hCut j).1, (hCut j).2.1⟩) hStream
  have hCopyLower : ∀ j, 0 < j → ∀ r,
      highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
      (1 + (rate j : ℝ) - 2 * (tau j : ℝ)) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ) := by
    intro j hj r hrCut hrH
    exact (hCopy j hj).1 r hrCut hrH
  have hFreshLower :=
    hFresh copyNeed h n w hStage hStream hCopyLower
  -- A single vanishing error dominates both interval losses
  -- and the error in the selected upper witness.
  let e : ℕ → ℝ := fun j => eFresh j + 2 * (tau j : ℝ)
  have hTauNonneg (j : ℕ) : 0 ≤ (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1.le
  have hTauLimit :
      Tendsto (fun j : ℕ => (tau j : ℝ)) atTop (nhds 0) :=
    hProfile.2.2.2.2.2.2.2
  have heLimit : Tendsto e atTop (nhds 0) := by
    have hsum := hFreshLimit.add (hTauLimit.const_mul (2 : ℝ))
    simpa only [e, mul_zero, zero_add] using hsum
  have hRateLimit :
      Tendsto (fun j : ℕ => (rate j : ℝ)) atTop (nhds s) :=
    hProfile.2.2.1
  have hStageBounds : ∀ j, 0 < j →
      (∀ r : ℕ, highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
        (1 + (rate j : ℝ) - e j) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ)) ∧
      (∀ r : ℕ, h (j - 1) < r → r ≤ highDimensionIndexedCut rate h j →
        (1 + (rate j : ℝ) - e j) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ)) := by
    intro j hj
    constructor
    · intro r hrCut hrH
      have hCoef : 1 + (rate j : ℝ) - e j ≤
          1 + (rate j : ℝ) - 2 * (tau j : ℝ) := by
        dsimp only [e]
        linarith only [hEFresh j]
      exact (mul_le_mul_of_nonneg_right hCoef
        (Nat.cast_nonneg r)).trans (hCopyLower j hj r hrCut hrH)
    · intro r hrPrev hrCut
      have hCoef : 1 + (rate j : ℝ) - e j ≤
          1 + (rate j : ℝ) - eFresh j := by
        dsimp only [e]
        linarith only [hTauNonneg j]
      exact (mul_le_mul_of_nonneg_right hCoef
        (Nat.cast_nonneg r)).trans (hFreshLower j hj r hrPrev hrCut)
  -- Apply the existing fixed-point liminf principle to THIS stream.
  -- The copy and fresh intervals cover each positive stage, and
  -- separation places its selected upper witness above the preceding
  -- endpoint. Strict monotonicity therefore makes those witnesses
  -- cofinal. The principle gives equality, stronger than needed here.
  have hDimension :
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b (binaryReal w))).1 = ENNReal.ofReal (1 + s) := by
    apply highDimension_indexed_liminf a b s rate h (binaryReal w) e
      hRateLimit heLimit hMono
    · refine ⟨1, ?_⟩
      intro j hj r hrPrev hrH
      have hjpos : 0 < j := by omega
      by_cases hrCut : r ≤ highDimensionIndexedCut rate h j
      · exact (hStageBounds j hjpos).2 r hrPrev hrCut
      · exact (hStageBounds j hjpos).1 r
          (le_of_lt (lt_of_not_ge hrCut)) hrH
    · intro j hj
      obtain ⟨r, hrCut, hrH, hrUpper⟩ := (hCopy j hj).2
      have hPrevCut : h (j - 1) < highDimensionIndexedCut rate h j := by
        have hstep : j - 1 + 1 = j := Nat.sub_add_cancel hj
        simpa only [hstep] using (hCut (j - 1)).2.2
      have hCoef : 1 + (rate j : ℝ) + 2 * (tau j : ℝ) ≤
          1 + (rate j : ℝ) + e j := by
        dsimp only [e]
        linarith only [hEFresh j]
      exact ⟨r, hPrevCut.trans_le hrCut, hrH,
        hrUpper.trans (mul_le_mul_of_nonneg_right hCoef
          (Nat.cast_nonneg r))⟩
  refine ⟨copyNeed, freshNeed, h, n, w, hStage, hStream,
    hCanonical, hDimension.le, ?_⟩
  have hMinus : Tendsto (fun j : ℕ => (rate j : ℝ) - e j)
      atTop (nhds s) := by
    simpa only [sub_zero] using hRateLimit.sub heLimit
  intro γ hγ
  -- Restrict to a positive slack at most s, so the coefficient
  -- being established before relaxation is at least one.
  let δ : ℝ := min γ s
  have hδ : 0 < δ := lt_min hγ hs.1
  have hδγ : δ ≤ γ := min_le_left _ _
  have hlt : s - δ < s := sub_lt_self s hδ
  have hevent : ∀ᶠ j : ℕ in atTop,
      s - δ < (rate j : ℝ) - e j :=
    hMinus.eventually (lt_mem_nhds hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N), ?_⟩
  intro j hj
  have hjpos : 0 < j :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hj)
  have hjN : N ≤ j := (le_max_right 1 N).trans hj
  have hCoef : 1 + s - γ ≤ 1 + (rate j : ℝ) - e j := by
    linarith only [hN j hjN, hδγ]
  constructor
  · intro r hrCut hrH
    exact (mul_le_mul_of_nonneg_right hCoef
      (Nat.cast_nonneg r)).trans ((hStageBounds j hjpos).1 r hrCut hrH)
  · intro r hrPrev hrCut
    exact (mul_le_mul_of_nonneg_right hCoef
      (Nat.cast_nonneg r)).trans ((hStageBounds j hjpos).2 r hrPrev hrCut)

end

end Kolmogorov.PointToSet
