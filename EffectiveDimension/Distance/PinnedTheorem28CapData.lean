/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapParameter
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.RetainRow

namespace Kolmogorov.PointToSet

open Filter Asymptotics
open scoped ENNReal Computability

noncomputable section

private theorem capDataLog_mono {c c' : ℝ} (h : c ≤ c') (r : ℕ) :
    pinned28Log c r ≤ pinned28Log c' r := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hl := Real.logb_nonneg (b := 2) (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith)
  unfold pinned28Log
  exact add_le_add (mul_le_mul_of_nonneg_right h hl) h

private theorem capDataLog_eventually_le (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → pinned28Log c r ≤ δ * (r : ℝ) := by
  exact pinnedLemma31LogAbsorption_proved c c δ hc hc hδ

/-- For the canonical cap at each large crossing, C3 and C4 supply all
three finite advice inequalities. There is no separation assumption in
this step, and the same advice is used at both levels and both oracles. -/
theorem pinned28CapParameter_adviceBounds (d : ℝ) (A : Set ℕ)
    (x y : PlanePoint) (hd : 1 < d)
    (h3 : PinnedConditionC3 d A y) (h4 : PinnedConditionC4 A x y)
    (ε : ℚ) (hε : 0 < ε) (hεsmall : ε < 1 / 40) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → t ≤ r →
      let η := pinned28CapParameter d ε r
      let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
      let J := oracleJoin A (pointOracle x)
      (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
        ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) ∧
      (η : ℝ) * (r : ℝ) - (ε : ℝ) * (r : ℝ) - pinned28Log C r ≤
        (advisedPrecisionComplexityNat 2 J y r σ : ℝ) ∧
      (advisedPrecisionComplexityNat 2 J y t σ : ℝ) ≤
        pinned28PointK A y t + pinned28Log C r := by
  let J := oracleJoin A (pointOracle x)
  have hAJ : charOracle A ≤ᵀ charOracle J := oracle_joins _ _
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hεs : (ε : ℝ) < 1 / 40 := by
    have h : (ε : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr hεsmall
    norm_num at h ⊢
    exact h
  let a := ((d + 1) / 2) - 4 * (ε : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have had : a < d := by dsimp [a]; linarith
  have hdim : ENNReal.ofReal a < (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha |>.mpr had).trans_le h3
  obtain ⟨Ns, hNs⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A y hdim
  obtain ⟨cP, hcP, hP⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨cR, hcR, hR⟩ := advisedCap_retention 2 (by decide) A J hAJ y
  obtain ⟨c4, hc4, N4, h4⟩ := h4
  obtain ⟨Np, hNp⟩ := capDataLog_eventually_le cP ((ε : ℝ) / 2) hcP (by positivity)
  obtain ⟨Nε, hNε⟩ := capDataLog_eventually_le c4 (ε : ℝ) hc4 hε'
  let N4' := max N4 Nε
  have hNI : ∀ r : ℕ, N4' ≤ r →
      pinned28PointK A y r - (ε : ℝ) * (r : ℝ) ≤ pinned28PointK J y r := by
    intro r hr
    have h₁ := h4 r ((le_max_left _ _).trans hr)
    have h₂ := hNε r ((le_max_right _ _).trans hr)
    change pinned28Log c4 r ≤ _ at h₂
    change pinned28PointK A y r ≤ pinned28PointK J y r +
      c4 * Real.logb 2 ((r : ℝ) + 2) + c4 at h₁
    unfold pinned28Log at h₂
    linarith only [h₁, h₂]
  obtain ⟨cS, hS⟩ := oraclePrefixComplexityNat_mono_oracle_conditional A J hAJ
  obtain ⟨cGA, hGA⟩ := advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cGJ, hGJ⟩ := advisedPrecisionComplexity_gridCode_equiv 2 (by decide) J
  let C := cP + cR + |cGA| + |cGJ| + (cS : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, max 1 (max Ns (max Np N4')), ?_⟩
  intro r t hr ht η σ J'
  have hrpos : 0 < r := by omega
  obtain ⟨hη, _, hηtop⟩ := pinned28CapParameter_bounds d ε r hd hεsmall hrpos
  change 0 ≤ η at hη
  change (η : ℝ) * (r : ℝ) ≤ a * (r : ℝ) at hηtop
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hrNs : Ns ≤ r := by omega
  have hrNp : Np ≤ r := by omega
  have hrN4 : N4' ≤ r := by omega
  have hsat : (η : ℝ) * (r : ℝ) ≤ pinned28PointK A y r :=
    hηtop.trans (hNs r hrNs)
  have hp := (hP (η : ℝ) hη' r).2
  have hRp := hp r le_rfl
  change |(advisedPrecisionComplexityNat 2 A y r σ : ℝ) -
    min ((η : ℝ) * (r : ℝ)) (pinned28PointK A y r)| ≤ pinned28Log cP r at hRp
  rw [min_eq_left hsat] at hRp
  obtain ⟨hFineLow, hFineHigh⟩ := abs_le.mp hRp
  have hPsmall := hNp r hrNp
  have hRet := hR (η : ℝ) (ε : ℝ) hη' N4' hNI r hrN4
  change (advisedPrecisionComplexityNat 2 A y r σ : ℝ) -
    (ε : ℝ) * (r : ℝ) - cR * Real.logb 2 ((r : ℝ) + 2) - cR ≤
    (advisedPrecisionComplexityNat 2 J y r σ : ℝ) at hRet
  have hRC : cP + cR ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg cGA, abs_nonneg cGJ, Nat.cast_nonneg (α := ℝ) cS]
  have hRlog := capDataLog_mono hRC r
  simp only [pinned28Log, add_mul] at hFineLow hFineHigh hRlog
  refine ⟨?_, ?_, ?_⟩
  · unfold pinned28Log at hPsmall
    linarith only [hFineHigh, hPsmall]
  · unfold pinned28Log
    linarith only [hFineLow, hRet, hRlog]
  · have hTp := hp t ht
    change |(advisedPrecisionComplexityNat 2 A y t σ : ℝ) -
      min ((η : ℝ) * (r : ℝ)) (pinned28PointK A y t)| ≤ pinned28Log cP r at hTp
    have hTp' := (abs_le.mp hTp).2
    let code := rationalEuclideanVectorCode 2 (realDyadicGrid y t)
    have hSim : (oraclePrefixComplexityNat J code σ : ℝ) ≤
        (oraclePrefixComplexityNat A code σ : ℝ) + (cS : ℝ) := by
      exact_mod_cast hS code σ
    have hAS := (hGA σ y t).2
    have hJS := (hGJ σ y t).1
    have hAbsA := capDataLog_mono (le_abs_self cGA) t
    have hAbsJ := capDataLog_mono (le_abs_self cGJ) t
    have hlog : Real.logb 2 ((t : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by exact_mod_cast (show t + 2 ≤ r + 2 by omega))
    have hAL := mul_le_mul_of_nonneg_left hlog (abs_nonneg cGA)
    have hJL := mul_le_mul_of_nonneg_left hlog (abs_nonneg cGJ)
    have hLn : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (b := 2) (by norm_num) (show 1 ≤ (r : ℝ) + 2 by
        linarith [Nat.cast_nonneg (α := ℝ) r])
    have hSL := mul_nonneg (Nat.cast_nonneg (α := ℝ) cS) hLn
    have hRL := mul_nonneg hcR hLn
    change (advisedPrecisionComplexityNat 2 J y t σ : ℝ) ≤
      pinned28PointK A y t + pinned28Log C r
    dsimp only [code] at hSim
    simp only [pinned28Log, C, add_mul] at hAbsA hAbsJ hTp' ⊢
    linarith only [hAS, hJS, hAbsA, hAbsJ, hAL, hJL, hSL, hRL, hcR, hSim, hTp',
      min_le_right ((η : ℝ) * (r : ℝ)) (pinned28PointK A y t)]

end

end Kolmogorov.PointToSet
