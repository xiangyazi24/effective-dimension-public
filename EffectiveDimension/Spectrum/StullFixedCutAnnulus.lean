/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionCopyEndpoint

/-!
# Uniform annular estimate for fixed reciprocal cuts

Stull, arXiv:2102.00134v3, Lemma 15. Separate the cap rate from
the annular separation coefficient, so that a fixed positive
separation coefficient can be used near the end of a fixed-rate block.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem indexedReciprocal_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- Stull, arXiv:2102.00134v3, Lemma 15: the annular bound
with an independent separation coefficient and a uniform logarithmic budget. -/
theorem stull2102_full_copy_uniform_annulus
    (a b β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ)
    (d D : ℝ)
    (hParameter : ∀ k : ℕ,
      d * (k : ℝ) - D ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ)) :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ (j r : ℕ), 0 < j →
          highDimensionIndexedCut rate h j ≤ r →
          r ≤ h j →
        ∀ (η δ θ : ℝ), 0 ≤ η → η ≤ 1 → 0 ≤ δ → δ ≤ 1 →
          E * Real.logb 2 ((r : ℝ) + 2) + E ≤ θ * (r : ℝ) →
          (∀ k : ℕ, r - highDimensionIndexedCut rate h j ≤ k → k ≤ r →
            η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) ≤
              d * (k : ℝ) + ((r - k : ℕ) : ℝ)) →
        ∀ u v : ℝ,
          let x := reciprocalContinuationAbscissa β
            (binaryPrefix wStream
              (highDimensionIndexedCut rate h j))
            (h j) (h j - highDimensionIndexedCut rate h j)
          u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius (r - highDimensionIndexedCut rate h j) →
          (η - θ) * (r : ℝ) +
            δ * ((r : ℝ) +
              Real.logb 2
                (dist (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) := by
  obtain ⟨cCond, hcCond, hCond⟩ :=
    indexedReciprocal_full_copy_advised_conditional_lower
      a b β hβ y hRandom rate
  obtain ⟨cCap, hcCap, hCap⟩ :=
    advisedCapAdvice_profile_uniform
      2 (by decide) ∅ (lineParameters a b)
  obtain ⟨cAlt, hcAlt, hAlt⟩ :=
    boundedAbscissa_lineAlternative_lower ∅ a b
  let E : ℝ := 8 + cCond + cCap + cAlt + |D|
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hVcoeff : cCond + cCap + cAlt ≤ E := by
    dsimp only [E]
    linarith only [abs_nonneg D]
  have hVconst : cCond + cCap + cAlt + |D| ≤ E := by
    dsimp only [E]
    linarith
  refine ⟨E, hE, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream
    j r hj hSr hrH η δ θ hη _hηOne hδ hδOne hRR hmargin u v x hinc hdistLow hdistHigh
  let S : ℕ := highDimensionIndexedCut rate h j
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) ∅
      (lineParameters a b) η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let distance : ℝ :=
    dist (lineParameters u v) (lineParameters a b)
  have hx : 0 ≤ x ∧ x < 1 := by
    simpa only [x, S] using
      indexedReciprocal_full_copy_abscissa_bounds
        β hβ rate h wStream j (hSr.trans hrH)
  have hL : 0 ≤ L := indexedReciprocal_log_nonneg r
  have hdpos : 0 < distance :=
    (dyadicRadius_pos r).trans_le hdistLow
  have hsmall :
      dyadicRadius (r - S) ≤ (1 : ℝ) := by
    have hh := dyadicRadius_antitone (Nat.zero_le (r - S))
    have hzero : dyadicRadius 0 = (1 : ℝ) := by
      simp [dyadicRadius]
    rw [hzero] at hh
    exact hh
  have hdlessOne : distance < 1 := hdistHigh.trans_le hsmall
  obtain ⟨k, hkr, hAnnLow, hAnnHigh⟩ :=
    exists_dyadicRadius_bracket distance r hdpos hdlessOne hdistLow
  have hAnnLow' : dyadicRadius (k + 1) < distance := by
    simpa only [distance, dist_comm] using hAnnLow
  have hAnnHigh' : distance ≤ dyadicRadius k := by
    simpa only [distance, dist_comm] using hAnnHigh
  have hSk : r - S ≤ k := by
    by_contra hbad
    have hk : k + 1 ≤ r - S := by omega
    have hrad := dyadicRadius_antitone hk
    have hchain : dyadicRadius (k + 1) <
        dyadicRadius (r - S) :=
      hAnnLow'.trans hdistHigh
    exact (not_lt_of_ge hrad) hchain
  have hRkCut : r - k ≤ S := by omega
  have hRkReal : ((r - k : ℕ) : ℝ) =
      (r : ℝ) - (k : ℝ) := by
    have hh : ((r - k : ℕ) : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hkr)
    linarith only [hh]
  have hneq : (u, v) ≠ (a, b) := by
    intro heq
    have hu : u = a := congrArg Prod.fst heq
    have hv : v = b := congrArg Prod.snd heq
    subst u
    subst v
    simp only [dist_self] at hdistLow
    exact (not_le_of_gt (dyadicRadius_pos r)) hdistLow
  have hAltBound :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b)
        (r - k) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) +
        cAlt * L + cAlt := by
    apply hAlt x hx.1 hx.2.le σ u v r k
    · simpa only [x, S] using hinc
    · exact hneq
    · simpa only [distance, dist_comm] using hAnnLow.le
    · simpa only [distance, dist_comm] using hAnnHigh
    · exact hkr
  have hCapAt := (hCap η hη r).2 k hkr
  have hCapLower :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) k σ : ℝ) +
        cCap * L + cCap := by
    have hlo := (abs_le.mp hCapAt).1
    dsimp only [σ, L] at hlo ⊢
    linarith only [hlo]
  have hCondLower :
      ((r - k : ℕ) : ℝ) - cCond * L - cCond ≤
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) ∅
        (euclideanOne x) (lineParameters a b)
        (r - k) r σ : ℝ) := by
    simpa only [x, S, σ, L] using
      hCond h nSeq wStream hsep hgrowth hsq hStream
        η hη j r (r - k) hj hSr hrH hRkCut
  have hA3 :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) +
        ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) +
        (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) := by
    linarith only [hAltBound, hCapLower, hCondLower]
  have hV :
      (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) + |D| ≤ E * L + E := by
    have hscaled := mul_le_mul_of_nonneg_right hVcoeff hL
    linarith only [hscaled, hVconst]
  have hVsmall :
      (cCond + cCap + cAlt) * L +
        (cCond + cCap + cAlt) + |D| ≤ θ * (r : ℝ) :=
    hV.trans hRR
  have hA4 :
      (η - θ) * (r : ℝ) +
        δ * ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) := by
    by_cases hmin :
        η * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ)
    · rw [min_eq_left hmin] at hA3
      have hmul := mul_le_mul_of_nonneg_right hδOne
        (Nat.cast_nonneg (α := ℝ) (r - k))
      linarith only [hA3, hmul, hVsmall, abs_nonneg D]
    · rw [min_eq_right (lt_of_not_ge hmin).le] at hA3
      have hP := hParameter k
      have hM := hmargin k hSk hkr
      linarith only [hA3, hP, hM, hVsmall, le_abs_self D]
  have hLogRadius :
      Real.logb 2 (dyadicRadius k) = -(k : ℝ) := by
    change Real.logb 2 (((2 : ℝ)⁻¹) ^ k) = -(k : ℝ)
    rw [Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hLogDistance :
      Real.logb 2 distance ≤ -(k : ℝ) := by
    calc
      Real.logb 2 distance ≤ Real.logb 2 (dyadicRadius k) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hdpos hAnnHigh
      _ = -(k : ℝ) := hLogRadius
  have hDeltaLog :
      δ * ((r : ℝ) + Real.logb 2 distance) ≤
        δ * ((r - k : ℕ) : ℝ) := by
    have hh :
        (r : ℝ) + Real.logb 2 distance ≤
          ((r - k : ℕ) : ℝ) := by
      linarith only [hLogDistance, hRkReal]
    exact mul_le_mul_of_nonneg_left hh hδ
  change
      (η - θ) * (r : ℝ) +
        δ * ((r : ℝ) + Real.logb 2 distance) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ)
  exact (add_le_add le_rfl hDeltaLog).trans hA4

/-- Stull, arXiv:2102.00134v3, Lemma 15: the full-copy endpoint
at a fixed real cut has a single logarithmic loss, independent of the
stage. This estimate uses the normalized reciprocal word and separated
stream, but requires no good-scale parameter upper bound. -/
theorem stull2102_fixed_cut_full_copy_lower
    (a b β lam d s : ℝ) (hd : 1 < d) (hs : 0 < s ∧ s < 1)
    (hDim : ENNReal.ofReal d ≤ (staticPointDimensions
      (euclideanPresentation 2) ∅ (lineParameters a b)).1)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h nSeq : ℕ → ℕ) (wStream : ℕ → Bool),
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h nSeq
          (signedBinaryBit (y 0)) wStream →
        ∀ (j r : ℕ), 0 < j →
          highDimensionIndexedCut rate h j = Nat.floor (s * (h j : ℝ)) →
          highDimensionIndexedCut rate h j ≤ r → r ≤ h j →
          (1 + s) * (r : ℝ) -
              C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (reciprocalContinuationAbscissa β
              (binaryPrefix wStream (highDimensionIndexedCut rate h j))
              (h j) (h j - highDimensionIndexedCut rate h j)))
            (dyadicRadius r) : ℝ) := by
  let c : ℝ := (d - 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨D, hParameterRaw⟩ :=
    staticPointDimension_linear_lower 2 ∅ (lineParameters a b)
      d hd0 hDim c hc
  have hParameter (k : ℕ) :
      (1 + c) * (k : ℝ) - D ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) := by
    have hh := hParameterRaw k
    have heq : d - c = 1 + c := by dsimp [c]; ring
    rwa [heq] at hh
  obtain ⟨E, hE, hAnnulus⟩ := stull2102_full_copy_uniform_annulus
    a b β hβ y hRandom rate (1+c) D hParameter
  obtain ⟨Cjoint, hCjoint, hJoint⟩ :=
    indexedReciprocal_full_copy_joint_lower a b β hβ y hRandom rate
  obtain ⟨Crec, hCrec, hRecovery⟩ :=
    indexedReciprocal_full_copy_parameter_recovery a b β lam hβ hlam hDyadic
  obtain ⟨Ccap, hCcap, hCap⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) ∅ (lineParameters a b)
  let q : ℝ := (1+s)/2
  have hqs : s < q := by dsimp [q]; linarith [hs.2]
  have hq1 : q < 1 := by dsimp [q]; linarith [hs.2]
  have hq0 : 0 < q := hs.1.trans hqs
  let δ : ℝ := min (1/2) (min (s*(1-q)) (c*(q-s)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by norm_num) (lt_min (mul_pos hs.1 (sub_pos.mpr hq1))
      (mul_pos hc (sub_pos.mpr hqs)))
  have hδhalf : δ ≤ 1/2 := min_le_left _ _
  have hδnear : δ ≤ s*(1-q) := (min_le_right _ _).trans (min_le_left _ _)
  have hδfar : δ ≤ c*(q-s) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cloc, hCloc, hLocal⟩ :=
    boundedAbscissa_localized_enumeration ∅ a b δ 2 hδ (by norm_num)
  let A : ℝ := E + Ccap + 1
  have hA : 0 < A := by dsimp [A]; linarith
  let C : ℝ := 4*A/δ + Cjoint + Ccap + Cloc + Crec + |D| + 2*A + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h nSeq wStream hsep hgrowth hsq hStream j r hj hFixed hSr hrH
  let S : ℕ := highDimensionIndexedCut rate h j
  let x : ℝ := reciprocalContinuationAbscissa β
    (binaryPrefix wStream S) (h j) (h j - S)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let η : ℝ := if (r : ℝ) ≤ q * (h j : ℝ) then 1-δ else 1
  let θ : ℝ := A * (L+1) / (r : ℝ)
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅
    (lineParameters a b) η r
  have hSpos : 0 < S := (hsep j).1
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (hSpos.trans_le hSr)
  have hHpos : 0 < h j := (hSpos.trans_le (hSr.trans hrH))
  have hRleH : (r : ℝ) ≤ h j := by exact_mod_cast hrH
  have hL : 0 ≤ L := indexedReciprocal_log_nonneg r
  have hη0 : 0 ≤ η := by dsimp [η]; split_ifs <;> linarith
  have hη1 : η ≤ 1 := by dsimp [η]; split_ifs <;> linarith
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθmul : θ * (r : ℝ) = A * (L+1) := div_mul_cancel₀ _ hrpos.ne'
  have hFloor1 : (S : ℝ) ≤ s * (h j : ℝ) := by
    rw [show S = Nat.floor (s * (h j : ℝ)) from hFixed]
    exact Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg _))
  have hFloor2 : s * (h j : ℝ) ≤ (S : ℝ) + 1 := by
    rw [show S = Nat.floor (s * (h j : ℝ)) from hFixed]
    exact (Nat.lt_floor_add_one _).le
  have hTarget : (1+s)*(r : ℝ) ≤ η*(r : ℝ) + (S : ℝ) + 1 := by
    dsimp only [η]
    split_ifs with hnear
    · have hsr : (s+δ)*(r : ℝ) ≤ (s+δ)*(q*(h j : ℝ)) :=
        mul_le_mul_of_nonneg_left hnear (add_nonneg hs.1.le hδ.le)
      have hcq : (s+δ)*q ≤ s := by
        have hh := mul_le_mul_of_nonneg_right hδnear hq0.le
        have hh' := mul_nonneg hs.1.le (sq_nonneg (1-q))
        nlinarith only [hh, hh']
      have hh := mul_le_mul_of_nonneg_right hcq (Nat.cast_nonneg (α := ℝ) (h j))
      nlinarith only [hsr, hh, hFloor2]
    · have hh := mul_le_mul_of_nonneg_left hRleH hs.1.le
      linarith only [hh, hFloor2]
  have hMargin (k : ℕ) (hkS : r-S ≤ k) (hkr : k ≤ r) :
      η*(r : ℝ) + δ*((r-k : ℕ) : ℝ) ≤
        (1+c)*(k : ℝ) + ((r-k : ℕ) : ℝ) := by
    have hkrCast : (k : ℝ) ≤ r := by exact_mod_cast hkr
    have hsub : ((r-k : ℕ) : ℝ) = (r : ℝ) - k := Nat.cast_sub hkr
    rw [hsub]
    dsimp only [η]
    split_ifs with hnear
    · have hh := mul_nonneg (add_nonneg hc.le hδ.le) (Nat.cast_nonneg (α := ℝ) k)
      nlinarith only [hh]
    · have hkRaw : (r : ℝ) - S ≤ k := by
        rw [← Nat.cast_sub hSr]
        exact_mod_cast hkS
      have hh : (q-s)*(r : ℝ) ≤ (q-s)*(h j : ℝ) :=
        mul_le_mul_of_nonneg_left hRleH (sub_nonneg.mpr hqs.le)
      have hk : (q-s)*(r : ℝ) ≤ k := by nlinarith only [hh, hkRaw, hFloor1, lt_of_not_ge hnear]
      have h1 := mul_le_mul_of_nonneg_right hδfar hrpos.le
      have h2 := mul_le_mul_of_nonneg_left hk hc.le
      have h3 := mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) k)
      nlinarith only [h1, h2, h3]
  by_cases hθsmall : θ ≤ 1
  · have hAnnBudget : E*L+E ≤ θ*(r : ℝ) := by
      rw [hθmul]
      have hh := mul_le_mul_of_nonneg_right (show E ≤ A by dsimp [A]; linarith)
        (show 0 ≤ L+1 by linarith)
      linarith only [hh]
    have hCapBudget : Ccap*L+Ccap ≤ θ*(r : ℝ) := by
      rw [hθmul]
      have hh := mul_le_mul_of_nonneg_right (show Ccap ≤ A by dsimp [A]; linarith)
        (show 0 ≤ L+1 by linarith)
      linarith only [hh]
    have hx : 0 ≤ x ∧ x < 1 :=
      indexedReciprocal_full_copy_abscissa_bounds β hβ rate h wStream j (hSr.trans hrH)
    have hCapAt := (hCap η hη0 r).2 r le_rfl
    have hParam := hParameter r
    have hParamLower : η*(r : ℝ)-|D| ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right (show η ≤ 1+c by linarith) hrpos.le
      linarith only [hh, hParam, le_abs_self D]
    have hMinLower : η*(r : ℝ)-|D| ≤ min (η*(r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ) :=
      le_min (by linarith [abs_nonneg D]) hParamLower
    have hCapLower : η*(r : ℝ) - |D| ≤
        (advisedPrecisionComplexityNat 2 ∅ (lineParameters a b) r σ : ℝ)
          + Ccap*L+Ccap := by
      have hh := (abs_le.mp hCapAt).1
      dsimp only [σ, L] at *
      linarith only [hh, hMinLower]
    have hCapUpper : (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) r σ : ℝ) ≤ (η+θ)*(r : ℝ) := by
      have hh := (abs_le.mp hCapAt).2
      have hm := min_le_left (η*(r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ)
      dsimp only [σ, L] at *
      linarith only [hh, hm, hCapBudget]
    have hLocalSep := hAnnulus h nSeq wStream hsep hgrowth hsq hStream j r hj hSr hrH
      η δ θ hη0 hη1 hδ.le (by linarith) hAnnBudget hMargin
    have hLocalUpper := hLocal x hx.1 hx.2.le σ r (r-S) η θ
      (Nat.sub_le _ _) hθ0 hη0 (by linarith) hCapUpper hLocalSep
    have hJointLower := hJoint h nSeq wStream hsep hgrowth hsq hStream
      η hη0 j r hj hSr hrH
    have hRecoveryUpper := hRecovery rate h wStream j r hHpos hSr hrH
    change (advisedPrecisionComplexityNat 3 ∅ (lineTriplePoint a b x) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x) (r-S) r : ℝ) +
      (4*θ/δ)*(r : ℝ) + Cloc*L+Cloc at hLocalUpper
    change _ ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r) : ℝ)
    change _ + (S : ℝ) - Cjoint*L-Cjoint ≤
      (advisedPrecisionComplexityNat 3 ∅ (lineTriplePoint a b x) r σ : ℝ) at hJointLower
    change (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅
      (lineParameters a b) (linePoint a b x) (r-S) r : ℝ) ≤ Crec*L+Crec at hRecoveryUpper
    have hLoss : (4*θ/δ)*(r : ℝ) = (4*A/δ)*(L+1) := by
      calc
        (4*θ/δ)*(r : ℝ) = (4/δ)*(θ*(r : ℝ)) := by ring
        _ = _ := by rw [hθmul]; ring
    rw [hLoss] at hLocalUpper
    have hExtra : 0 ≤ (|D|+2*A+1)*L := by positivity
    have hA0 : 0 ≤ 2*A := by positivity
    dsimp only [C]
    linarith only [hTarget, hCapLower, hLocalUpper, hJointLower, hRecoveryUpper,
      hExtra, hA0]
  · have hh : (r : ℝ) ≤ A*(L+1) := by
      have h := mul_le_mul_of_nonneg_right (le_of_not_ge hθsmall) hrpos.le
      rw [one_mul, hθmul] at h
      exact h
    have hC2 : 2*A ≤ C := by
      dsimp only [C]
      have ht : 0 ≤ 4*A/δ := by positivity
      linarith [abs_nonneg D]
    have hmul := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ L+1 by linarith)
    have hrate := mul_le_mul_of_nonneg_right (show 1+s ≤ 2 by linarith [hs.2]) hrpos.le
    have hnonneg : 0 ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r) : ℝ) := Nat.cast_nonneg _
    change _ ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r) : ℝ)
    nlinarith only [hh, hmul, hrate, hnonneg]


end Kolmogorov.PointToSet
