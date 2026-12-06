/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionFreshInformation
import EffectiveDimension.Spectrum.HighDimensionStreamConditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Indexed fresh-region information

The parameter cap, uniformly selected annular separation, and
preceding midpoint conditional bound combine into a point-complexity
lower estimate on each fresh interval. All stage constants and
lookahead thresholds precede the scale schedule and stream.
Stull (2022), Lemma 19; Stull (2025), Sections 5.2–5.3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- The fresh region of a sparse reciprocal stream carries
information at the current rational copying rate, with
vanishing losses from the stage tolerance, preceding crossing,
and preceding good-scale precision.
Stull (2022), Lemma 19; Stull (2025), Section 5.3. -/
theorem highDimension_freshRegion_lower_indexed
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
    ∃ (freshNeed : ℕ → ℕ) (eFresh : ℕ → ℝ),
      (∀ j, 0 ≤ eFresh j) ∧
      Tendsto eFresh atTop (nhds 0) ∧
      ∀ (copyNeed h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        IsIndexedHighDimensionScaleSchedule
          a b d rate copyNeed freshNeed h →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        (∀ j, 0 < j → ∀ r,
          highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
          (1 + (rate j : ℝ) - 2 * (tau j : ℝ)) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (binaryReal wStream))
              (dyadicRadius r) : ℝ)) →
        ∀ j, 0 < j → ∀ r,
          h (j - 1) < r →
          r ≤ highDimensionIndexedCut rate h j →
          (1 + (rate j : ℝ) - eFresh j) * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (binaryReal wStream))
              (dyadicRadius r) : ℝ) := by
  classical
  have hRatePositive (j : ℕ) : 0 < (rate j : ℝ) := by
    exact_mod_cast (hProfile.1 j).1
  have hRateOne (j : ℕ) : (rate j : ℝ) < 1 := by
    exact_mod_cast (hProfile.1 j).2
  have hRateNonneg (j : ℕ) : 0 ≤ (rate j : ℝ) :=
    (hRatePositive j).le
  have hRateAnti (j : ℕ) : rate (j + 1) ≤ rate j :=
    hProfile.2.1 j
  have hGamma (j : ℕ) : 0 < (gamma j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.1 j).1
  have hTau (j : ℕ) : 0 < (tau j : ℝ) := by
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1
  obtain ⟨Cx, hCx, hConditional⟩ :=
    indexedReciprocalBlockStream_conditional_upper_uniform
      a b β lam hβ hlam hDyadic ha
  obtain ⟨Cmid, hCmid, hMidpoint⟩ :=
    indexedReciprocal_previous_midpoint_all_scales
      a b d rate tau hRateNonneg Cx hCx
  obtain ⟨Cjoint, hCjoint, hJoint⟩ :=
    indexedReciprocal_fresh_joint_lower
      a b β rate y hβ hRandom
  obtain ⟨Ccap, hCcap, hCap⟩ :=
    advisedCapAdvice_profile_uniform
      2 (by decide) ∅ (lineParameters a b)
  obtain ⟨sq, dq, hRates⟩ :=
    indexedReciprocal_fresh_rational_rates
      s d hd.1 rate gamma tau hProfile
  have hSq (j : ℕ) :
      (gamma j : ℝ) / 8 <
        (rate j : ℝ) - (sq j : ℝ) :=
    (hRates j).2.2.1
  have hDq (j : ℕ) :
      (gamma j : ℝ) / 8 <
        d - (dq j : ℝ) :=
    (hRates j).2.2.2.2.1
  obtain ⟨parameterNeed, hParameterCap⟩ :=
    indexedReciprocal_fresh_parameter_cap
      a b d hd.1 hDim rate gamma sq dq
      hRateOne hGamma hSq hDq
  obtain ⟨separationNeed, hSeparation⟩ :=
    indexedReciprocal_fresh_local_separation
      a b d β s hd hDim hβ rate gamma tau
      hProfile y hRandom sq dq hRates
  have hLocalChoice (j : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
        ∀ (σ : BitString) (r m : ℕ) (eta : ℝ),
          m ≤ r → 0 ≤ eta →
          eta + (gamma j : ℝ) ^ 2 / 512 ≤ 4 →
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters a b) r σ : ℝ) ≤
              (eta + (gamma j : ℝ) ^ 2 / 512) * (r : ℝ) →
          (∀ u v : ℝ, u * x + v = a * x + b →
            dyadicRadius r ≤
              dist (lineParameters u v) (lineParameters a b) →
            dist (lineParameters u v) (lineParameters a b) <
              dyadicRadius m →
            (eta - (gamma j : ℝ) ^ 2 / 512) * (r : ℝ) +
              ((gamma j : ℝ) / 16) * ((r : ℝ) +
                Real.logb 2
                  (dist (lineParameters u v) (lineParameters a b))) ≤
              (advisedPrecisionComplexityNat 2 ∅
                (lineParameters u v) r σ : ℝ)) →
          (advisedPrecisionComplexityNat 3 ∅
            (lineTriplePoint a b x) r σ : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat 2 2
            (by decide) (by decide) ∅
            (lineParameters a b) (linePoint a b x) m r : ℝ) +
          ((gamma j : ℝ) / 8) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C :=
    indexedReciprocal_fresh_localized_enumeration
      a b (gamma j : ℝ) 4 (hGamma j) (by norm_num)
  choose Cloc hCloc hLocal using hLocalChoice
  have hCapChoice (j : ℕ) :
      ∃ R : ℕ, ∀ r, R ≤ r →
        Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap ≤
          ((gamma j : ℝ) ^ 2 / 512) * (r : ℝ) := by
    have hθ : 0 < (gamma j : ℝ) ^ 2 / 512 :=
      div_pos (pow_pos (hGamma j) 2) (by norm_num)
    exact eventually_logarithmic_precision_bound
      Ccap ((gamma j : ℝ) ^ 2 / 512) hθ
  choose capNeed hCapSmall using hCapChoice
  let stageNeed : ℕ → ℕ := fun j =>
    max (parameterNeed j)
      (max (separationNeed j) (capNeed j))
  let Cstage : ℕ → ℝ := fun j =>
    10 + Cloc j + Cmid + Cjoint + Ccap
  have hCstage (j : ℕ) : 0 ≤ Cstage j := by
    dsimp only [Cstage]
    have hc := hCloc j
    positivity
  obtain ⟨freshNeed, hLookaheadCost⟩ :=
    indexedReciprocal_fresh_logarithmic_lookahead
      gamma hGamma Cstage hCstage stageNeed
  let eFresh : ℕ → ℝ := indexedReciprocalFreshError gamma tau
  obtain ⟨hEFreshNonneg, hEFreshZero⟩ :=
    indexedReciprocalFreshError_nonneg_tendsto
      s rate gamma tau hProfile
  refine ⟨freshNeed, eFresh, hEFreshNonneg, hEFreshZero, ?_⟩
  intro copyNeed h nSeq wStream hStage hStream hCopy
  have hGrowth : ∀ i, 2 ^ h i ≤ h (i + 1) :=
    hStage.1.2.2.1
  have hSep : ∀ i,
      0 < highDimensionIndexedCut rate h i ∧
      highDimensionIndexedCut rate h i < h i ∧
      h i < highDimensionIndexedCut rate h (i + 1) :=
    hStage.2.1
  have hSquare : ∀ i,
      h i ≤ (highDimensionIndexedCut rate h i) ^ 2 :=
    hStage.2.2
  have hInitial :
      ∀ j, 3 ≤ j → ∀ r,
        h (j - 1) < r →
        r ≤ highDimensionIndexedCut rate h j →
        (1 + (rate j : ℝ) - eFresh j) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (binaryReal wStream))
            (dyadicRadius r) : ℝ) := by
    intro j hj r hHrStrict hrCut
    let H : ℕ := h (j - 1)
    let S : ℕ := highDimensionIndexedCut rate h (j - 1)
    let x : ℝ := binaryReal wStream
    let p : PlanePoint := lineParameters a b
    let P : PlanePoint := linePoint a b x
    let eta : ℝ := randomRegionRate (sq j) (dq j) H r
    let σ : BitString :=
      advisedCapAdvice 2 (by decide) ∅ p eta r
    let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
    let LH : ℝ := Real.logb 2 ((H : ℝ) + 2)
    let theta : ℝ := (gamma j : ℝ) ^ 2 / 512
    have hjPositive : 0 < j := by omega
    have hjPrevious : 0 < j - 1 := by omega
    have hHpos : 0 < H := by
      have hs := (hSep (j - 1)).2.1
      dsimp only [H]
      omega
    have hHr : H ≤ r := by
      dsimp only [H]
      omega
    have hrPos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le hHpos hHr)
    have hrNonneg : (0 : ℝ) ≤ (r : ℝ) := hrPos.le
    have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have hHrReal : (H : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hHr
    have hLr : 0 ≤ Lr := indexedReciprocal_fresh_log_nonneg r
    have hLH : 0 ≤ LH := indexedReciprocal_fresh_log_nonneg H
    have hLHle : LH ≤ Lr := by
      dsimp only [Lr, LH]
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      linarith only [hHrReal]
    have hx : 0 ≤ x ∧ x ≤ 1 := by
      simpa only [x] using
        indexedReciprocal_fresh_abscissa_bounds wStream
    have hNeed : freshNeed j ≤ H := by
      simpa only [H, Nat.sub_add_cancel hjPositive] using
        indexedHighDimension_lookahead
          a b d rate copyNeed freshNeed h hStage (j - 1)
    have hAtH := hLookaheadCost j H H hNeed le_rfl
    have hStageNeed : stageNeed j ≤ H := hAtH.1
    have hAtR := hLookaheadCost j H r hNeed hHr
    have hAbsorb :
        Cstage j * (Lr + LH) + Cstage j + 1 ≤
          ((gamma j : ℝ) / 8) * (r : ℝ) := by
      simpa only [Cstage, Lr, LH] using hAtR.2
    have hParameterNeed : parameterNeed j ≤ H :=
      (le_max_left _ _).trans hStageNeed
    have hSeparationNeed : separationNeed j ≤ r := by
      have hm : separationNeed j ≤ stageNeed j := by
        dsimp only [stageNeed]
        exact (le_max_left _ _).trans (le_max_right _ _)
      exact hm.trans (hStageNeed.trans hHr)
    have hCapNeed : capNeed j ≤ r := by
      have hm : capNeed j ≤ stageNeed j := by
        dsimp only [stageNeed]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact hm.trans (hStageNeed.trans hHr)
    rcases hRates j with
      ⟨hsqPos, hdqPos, hsqLo, hsqHi, hdqLo, hdqHi⟩
    have hGammaPos : 0 < (gamma j : ℝ) := hGamma j
    have hGammaNonneg : 0 ≤ (gamma j : ℝ) := hGammaPos.le
    have hThetaPos : 0 < theta := by
      dsimp only [theta]
      positivity
    have hThetaNonneg : 0 ≤ theta := hThetaPos.le
    have hEtaMul :
        eta * (r : ℝ) =
          (sq j : ℝ) * ((r : ℝ) - (H : ℝ)) +
          (dq j : ℝ) * (H : ℝ) := by
      simpa only [eta] using
        randomRegionRate_mul_precision (sq j) (dq j) H r
          (by exact_mod_cast hrPos)
    have hGapNonneg :
        0 ≤ (r : ℝ) - (H : ℝ) :=
      sub_nonneg.mpr hHrReal
    have hEtaNonneg : 0 ≤ eta := by
      have hSum :
          0 ≤ (sq j : ℝ) * ((r : ℝ) - (H : ℝ)) +
            (dq j : ℝ) * (H : ℝ) :=
        add_nonneg (mul_nonneg hsqPos.le hGapNonneg)
          (mul_nonneg hdqPos.le hHnonneg)
      have hEtaMulNonneg : 0 ≤ eta * (r : ℝ) := by
        rw [hEtaMul]
        exact hSum
      exact (mul_nonneg_iff_of_pos_right hrPos).mp hEtaMulNonneg
    have hSqD : (sq j : ℝ) ≤ d := by
      linarith only [hsqLo, hGammaPos, hRateOne j, hd.1]
    have hDqD : (dq j : ℝ) ≤ d := by
      linarith only [hdqLo, hGammaPos]
    have hEtaD : eta ≤ d := by
      have hFirst := mul_le_mul_of_nonneg_right hSqD hGapNonneg
      have hSecond := mul_le_mul_of_nonneg_right hDqD hHnonneg
      have hEtaR : eta * (r : ℝ) ≤ d * (r : ℝ) := by
        nlinarith only [hEtaMul, hFirst, hSecond]
      exact (mul_le_mul_iff_of_pos_right hrPos).mp hEtaR
    have hGammaOne : (gamma j : ℝ) ≤ 1 := by
      have hm : (gamma j : ℝ) ≤ (rate j : ℝ) / 16 := by
        exact_mod_cast (hProfile.2.2.2.2.1 j).2
      linarith only [hm, hRateOne j]
    have hThetaOne : theta ≤ 1 := by
      have hprod := mul_nonneg hGammaNonneg
        (sub_nonneg.mpr hGammaOne)
      dsimp only [theta]
      nlinarith only [hprod, hGammaNonneg]
    have hEtaFour : eta + theta ≤ 4 := by
      linarith only [hEtaD, hThetaOne, hd.2]
    have hParameterCost :
        eta * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            p (dyadicRadius r) : ℝ) := by
      simpa only [p, eta, H] using
        hParameterCap j H r hParameterNeed hHr
    have hCapAt := (hCap eta hEtaNonneg r).2 r le_rfl
    have hMin :
        min (eta * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) ∅
            p (dyadicRadius r) : ℝ) =
              eta * (r : ℝ) :=
      min_eq_left hParameterCost
    rw [hMin] at hCapAt
    have hCapUpper :
        (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) ≤
          (eta + theta) * (r : ℝ) := by
      have hCapEstimate := (abs_le.mp hCapAt).2
      have hCapOverhead :
          Ccap * Lr + Ccap ≤ theta * (r : ℝ) := by
        simpa only [Lr, theta] using
          hCapSmall j r hCapNeed
      dsimp only [σ, p] at hCapEstimate ⊢
      linarith only [hCapEstimate, hCapOverhead]
    have hLocalSeparation :
        ∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius H →
          (eta - theta) * (r : ℝ) +
            ((gamma j : ℝ) / 16) *
              ((r : ℝ) + Real.logb 2
                (dist (lineParameters u v)
                  (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r σ : ℝ) := by
      intro u v hincident hlow hhigh
      have hh :=
        hSeparation h nSeq wStream hSquare hStream
          hGrowth hSep j hj r hSeparationNeed
          hHrStrict hrCut u v hincident hlow hhigh
      simpa only [x, H, eta, theta, σ, p] using hh
    have hEnumeration :
        (advisedPrecisionComplexityNat 3 ∅
          (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          P (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅ p P H r : ℝ) +
          ((gamma j : ℝ) / 8) * (r : ℝ) +
          Cloc j * Lr + Cloc j := by
      have hh := hLocal j x hx.1 hx.2
        σ r H eta hHr hEtaNonneg
        (by simpa only [theta] using hEtaFour)
        (by simpa only [p] using hCapUpper)
        (by simpa only [theta, x, H, p, σ] using hLocalSeparation)
      simpa only [P, p, Lr] using hh
    have hParamGood :
        (precisionComplexityNat (euclideanPresentation 2) ∅
          p (dyadicRadius H) : ℝ) ≤
            (d + ((2 : ℝ) ^ (j - 1))⁻¹) * (H : ℝ) := by
      simpa only [p, H] using
        (hStage.1.2.2.2.2.1 (j - 1))
    have hConditionalUpper :
        (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅
          (euclideanOne x) p H H : ℝ) ≤
          (S : ℝ) + Cx * LH + Cx := by
      have hh :=
        hConditional rate h nSeq (signedBinaryBit (y 0))
          wStream hSep hStream (j - 1) hjPrevious
      simpa only [x, p, H, S, LH] using hh
    have hPreviousCut : highDimensionIndexedCut rate h (j - 1) ≤
        h (j - 1) := (hSep (j - 1)).2.1.le
    have hPreviousPoint :
        (1 + (rate (j - 1) : ℝ) -
          2 * (tau (j - 1) : ℝ)) * (H : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          P (dyadicRadius H) : ℝ) := by
      have hh := hCopy (j - 1) hjPrevious (h (j - 1))
        hPreviousCut le_rfl
      simpa only [P, H, x] using hh
    have hMidpointCost :
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          p P H H : ℝ) ≤
        ((d - 1) + ((2 : ℝ) ^ (j - 1))⁻¹ +
          2 * (tau (j - 1) : ℝ)) * (H : ℝ) +
          Cmid * LH + Cmid := by
      have hh :=
        hMidpoint h x hx.1 hx.2 j hjPositive
          hParamGood hConditionalUpper hPreviousPoint
      simpa only [p, P, H, S, LH] using hh
    have hConditionAntitone :
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          p P H r : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          p P H H : ℝ) := by
      unfold conditionalPrecisionComplexityNat
      apply Nat.cast_le.mpr
      apply ENat.toNat_le_toNat ?_
        (conditionalPrecisionComplexity_finite
          2 2 (by decide) (by decide) ∅ p P H H)
      have hRadius : dyadicRadius r ≤ dyadicRadius H :=
        dyadicRadius_antitone hHr
      unfold conditionalPrecisionComplexity
      refine iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup_of_le i
        (le_iSup_of_le (lt_of_lt_of_le hi hRadius) le_rfl)
    have hCondition :
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅ p P H r : ℝ) ≤
        ((d - 1) + ((2 : ℝ) ^ (j - 1))⁻¹ +
          2 * (tau (j - 1) : ℝ)) * (H : ℝ) +
          Cmid * LH + Cmid :=
      hConditionAntitone.trans hMidpointCost
    have hJoint :
        eta * (r : ℝ) + (S : ℝ) +
          ((r : ℝ) - (H : ℝ)) -
          Cjoint * (Lr + LH) - Cjoint ≤
        (advisedPrecisionComplexityNat 3 ∅
          (lineTriplePoint a b x) r σ : ℝ) := by
      have hh :=
        hJoint h nSeq wStream hStream hGrowth hSep
          eta hEtaNonneg j (by omega) r hHr hrCut
          hParameterCost
      simpa only [eta, S, H, Lr, LH, p, σ, x] using hh
    have hRateAnti :
        (rate j : ℝ) ≤ (rate (j - 1) : ℝ) := by
      have hh := hProfile.2.1 (j - 1)
      rw [Nat.sub_add_cancel hjPositive] at hh
      exact_mod_cast hh
    have hCutFloor :
        (rate (j - 1) : ℝ) * (H : ℝ) ≤ (S : ℝ) + 1 := by
      have hh := Nat.lt_floor_add_one
        ((rate (j - 1) : ℝ) * (h (j - 1) : ℝ))
      change (rate (j - 1) : ℝ) * (H : ℝ) <
        (S : ℝ) + 1 at hh
      exact hh.le
    let E₁ : ℝ := Cloc j * Lr + Cloc j
    let E₂ : ℝ := Cmid * LH + Cmid
    let E₃ : ℝ := Cjoint * (Lr + LH) + Cjoint
    have hEbudget :
        E₁ + E₂ + E₃ + 1 ≤
          ((gamma j : ℝ) / 2) * (r : ℝ) := by
      have hCoefficient : Cloc j + Cmid + Cjoint ≤ Cstage j := by
        dsimp only [Cstage]
        linarith only [hCloc j, hCmid, hCjoint, hCcap]
      have hScaledR := mul_le_mul_of_nonneg_right hCoefficient hLr
      have hScaledH := mul_le_mul_of_nonneg_right hCoefficient hLH
      have hErrorUpper :
          E₁ + E₂ + E₃ + 1 ≤
            Cstage j * (Lr + LH) + Cstage j + 1 := by
        dsimp only [E₁, E₂, E₃]
        have hm1 := mul_nonneg hCmid hLr
        have hm2 := mul_nonneg (hCloc j) hLH
        nlinarith only [hScaledR, hScaledH, hCoefficient,
          hLr, hLH, hm1, hm2]
      have hGammaHalf :
          ((gamma j : ℝ) / 8) * (r : ℝ) ≤
          ((gamma j : ℝ) / 2) * (r : ℝ) := by
        have hh := mul_nonneg hGammaNonneg hrNonneg
        nlinarith only [hh]
      exact hErrorUpper.trans (hAbsorb.trans hGammaHalf)
    have hSRate : (gamma j : ℝ) / 8 <
        (rate j : ℝ) - (sq j : ℝ) := hsqLo
    have hSRateUpper :
        (rate j : ℝ) - (sq j : ℝ) <
          (gamma j : ℝ) / 4 := hsqHi
    have hDRate : (gamma j : ℝ) / 8 <
        d - (dq j : ℝ) := hdqLo
    have hDRateUpper : d - (dq j : ℝ) <
        (gamma j : ℝ) / 4 := hdqHi
    have hRho : 0 ≤ ((2 : ℝ) ^ (j - 1))⁻¹ := by positivity
    have hPrevTau : 0 ≤ (tau (j - 1) : ℝ) :=
      (hTau (j - 1)).le
    have hPointRaw :=
      indexedReciprocal_fresh_information_arithmetic
        d (rate (j - 1) : ℝ) (rate j : ℝ)
        (gamma j : ℝ)
        ((2 : ℝ) ^ (j - 1))⁻¹ (tau (j - 1) : ℝ)
        (sq j) (dq j) H r S hHpos hHr
        hRateAnti hGammaNonneg hRho hPrevTau
        ⟨hSRate, hSRateUpper⟩
        ⟨hDRate, hDRateUpper⟩
        hCutFloor
        (precisionComplexityNat (euclideanPresentation 2) ∅
          P (dyadicRadius r) : ℝ)
        (advisedPrecisionComplexityNat 3 ∅
          (lineTriplePoint a b x) r σ : ℝ)
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅ p P H r : ℝ)
        E₁ E₂ E₃
        (by dsimp only [E₁]; linarith only [hEnumeration])
        (by dsimp only [E₂]; linarith only [hCondition])
        (by dsimp only [E₃]; linarith only [hJoint])
        hEbudget
    have hLoss :
        (gamma j : ℝ) + ((2 : ℝ) ^ (j - 1))⁻¹ +
          2 * (tau (j - 1) : ℝ) ≤ eFresh j := by
      have hExpanded :
          eFresh j =
            4 * (gamma j : ℝ) +
              8 * (tau (j - 1) : ℝ) +
                4 * ((2 : ℝ) ^ (j - 1))⁻¹ := by
        simpa only [eFresh] using
          indexedReciprocalFreshError_at_late_stage
            gamma tau j hj
      linarith only [hExpanded, hGammaNonneg, hRho, hPrevTau]
    have hScaled :
        ((gamma j : ℝ) + ((2 : ℝ) ^ (j - 1))⁻¹ +
          2 * (tau (j - 1) : ℝ)) * (r : ℝ) ≤
        eFresh j * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hLoss hrNonneg
    change
      (1 + (rate j : ℝ) - eFresh j) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          P (dyadicRadius r) : ℝ)
    linarith only [hPointRaw, hScaled]
  have hGlued :=
    indexedReciprocal_fresh_gluing
      a b rate gamma tau hRateOne h wStream hInitial
  intro j hj r hprev hrCut
  simpa only [eFresh] using hGlued j hj r hprev hrCut

end Kolmogorov.PointToSet
