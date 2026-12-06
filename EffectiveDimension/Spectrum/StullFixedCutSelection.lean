/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullFixedCutAnnulus
import EffectiveDimension.Spectrum.StullReciprocalTolerance

/-!
# Fixed-cut reciprocal selection

Stull, arXiv:2102.00134v3, Lemma 15 and Proposition 18.
The scale-growth rule absorbs a uniform logarithmic error into the
printed reciprocal-stage tolerance, without a good-scale threshold.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

private theorem fixedCut_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])

/-- Stull, arXiv:2102.00134v3, Lemma 15: exponential stage
growth absorbs a single logarithmic budget at every precision strictly
above the fixed real cut, with no additional growth threshold. -/
theorem stull2102_fixed_cut_log_budget
    (s D : ℝ) (hs : 0 < s) (hD : 0 ≤ D)
    (h : ℕ → ℕ) (hgrowth : ∀ j, 2 ^ h j ≤ h (j+1)) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ j ≥ J, ∀ r : ℕ,
      Nat.floor (s * (h j : ℝ)) < r →
      D * (Real.logb 2 ((h j : ℝ) + 2) + 1) < (r : ℝ) / (j : ℝ) := by
  have hExp (n : ℕ) : n < 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        omega
  have hIndex : ∀ j, j ≤ h j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hh := hgrowth j
        have he := hExp (h j)
        omega
  have hMono : StrictMono h := strictMono_nat_of_lt_succ (fun j =>
    (hExp (h j)).trans_le (hgrowth j))
  have hRatio : Tendsto (fun n : ℕ =>
      Real.logb 2 ((n : ℝ) + 2) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have H := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := 2) 1 (-2) 2 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, one_mul, add_neg_cancel_right] using H
  have hLim := ((hRatio.comp hMono.tendsto_atTop).const_mul (4*D))
  have hEv : ∀ᶠ j : ℕ in atTop,
      (4*D) * (Real.logb 2 ((h j : ℝ) + 2)^2 / (h j : ℝ)) < s :=
    (show Tendsto (fun j : ℕ => (4*D) * (Real.logb 2 ((h j : ℝ) + 2)^2 / (h j : ℝ)))
      atTop (nhds 0) by simpa only [Function.comp_def, mul_zero] using hLim).eventually_lt_const hs
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hEv
  refine ⟨max 1 J, le_max_left _ _, ?_⟩
  intro j hj r hr
  have hjPos : 0 < j := by omega
  have hHPos : 0 < (h j : ℝ) := Nat.cast_pos.mpr (hjPos.trans_le (hIndex j))
  let L : ℝ := Real.logb 2 ((h j : ℝ) + 2)
  have hL1 : 1 ≤ L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (h j : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (h j)])
    rw [Real.logb_self_eq_one (by norm_num)] at h
    exact h
  have hjL : (j : ℝ) ≤ L + 1 := by
    have hp : (j - 1 : ℕ) ≤ h (j-1) := hIndex _
    have hh := hgrowth (j-1)
    rw [Nat.sub_add_cancel hjPos] at hh
    have hpow : (2 : ℝ) ^ (j-1) ≤ (h j : ℝ) + 2 := by
      have hn : 2 ^ (j-1) ≤ h j :=
        (Nat.pow_le_pow_right (by norm_num) hp).trans hh
      have hcast : (2 : ℝ) ^ (j-1) ≤ (h j : ℝ) := by exact_mod_cast hn
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hn : ((j-1 : ℕ) : ℝ) + 1 = j := by
      exact_mod_cast Nat.sub_add_cancel hjPos
    linarith only [hlog, hn]
  -- Use four logarithmic squares to handle the inessential index offset.
  have hEq := hJ j ((le_max_right _ _).trans hj)
  change 4*D*(L^2/(h j : ℝ)) < s at hEq
  have hSmall : 4*D*L^2 < s*(h j : ℝ) := by
    apply (div_lt_iff₀ hHPos).mp
    simpa only [mul_div_assoc] using hEq
  have hFloor : s*(h j : ℝ) < r := by
    have hh := Nat.lt_floor_add_one (s*(h j : ℝ))
    have hr' : (Nat.floor (s*(h j : ℝ)) : ℝ) + 1 ≤ r := by
      exact_mod_cast hr
    linarith
  have hJpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hjPos
  have hprod : D*(L+1)*(j : ℝ) ≤ 4*D*L^2 := by
    have ha := mul_le_mul_of_nonneg_left hjL (show 0 ≤ D*(L+1) by positivity)
    have hb := mul_le_mul_of_nonneg_right (show L+1 ≤ 2*L by linarith)
      (show 0 ≤ L+1 by linarith)
    have hc := mul_le_mul_of_nonneg_left (show L+1 ≤ 2*L by linarith)
      (show 0 ≤ 2*L by linarith)
    have hd := mul_le_mul_of_nonneg_left (hb.trans hc) hD
    nlinarith only [ha, hd]
  apply (lt_div_iff₀ hJpos).mpr
  linarith only [hprod, hSmall, hFloor]

private theorem fixedCut_prefix_distance
    (β x : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (w : BitString) (H m n : ℕ) (hn : n ≤ m) (hm : m ≤ H)
    (hw : w.length = H - m) (hx : 0 ≤ x ∧ x < 1)
    (hprefix : binaryPrefix (signedBinaryBit x) H =
      w ++ reciprocalContinuationWord β m n) :
    |x - reciprocalContinuationAbscissa β w H n| ≤ dyadicRadius H := by
  have hvalue := reciprocalContinuationAbscissa_word_value β hβ m n H hn hm w hw
  have hfloor := binaryReal_realDyadicFloor (signedBinaryBit x)
    (signedBinaryBit_canonical x) H
  rw [binaryReal_signedBinaryBit x hx.1 hx.2, hprefix] at hfloor
  have hdyadic : (realDyadicFloor x H : ℝ) =
      reciprocalContinuationAbscissa β w H n := by rw [hfloor, hvalue]
  have herror := realDyadicFloor_error x H
  rw [hdyadic] at herror
  rw [abs_of_nonneg herror.1]
  exact herror.2.le

/-- Stull, arXiv:2102.00134v3, Lemma 15 and Proposition 18:
at each sufficiently late stage on an exponentially growing separated
schedule with its fixed real cut, one normalized reciprocal word and
one precision work for all extensions. The same word also gives the
all-copy lower guard. No copy or next-fresh threshold is required. -/
theorem stull2102_fixed_cut_selection
    (a b β lam d s : ℝ) (hd : 1 < d) (hs : 0 < s ∧ s < 1)
    (hDim : ENNReal.ofReal d ≤ (staticPointDimensions
      (euclideanPresentation 2) ∅ (lineParameters a b)).1)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹)
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hsep : ∀ j, 0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1))
    (hsq : ∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ (n : ℕ → ℕ) (w : ℕ → Bool),
      IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w →
      ∀ j ≥ J, highDimensionIndexedCut rate h j = Nat.floor (s * (h j : ℝ)) →
        let S := highDimensionIndexedCut rate h j
        let H := h j
        let pref := binaryPrefix w S
        ∃ k r₀ : ℕ, k ≤ H-S ∧ S < r₀ ∧ r₀ ≤ H ∧
          ∀ x : ℝ, 0 ≤ x ∧ x < 1 →
            binaryPrefix (signedBinaryBit x) H =
              pref ++ reciprocalContinuationWord β (H-S) k →
            (∀ r, S < r → r ≤ H →
              (1+s-1/(2*(j : ℝ)))*(r : ℝ) ≤
                (precisionComplexityNat (euclideanPresentation 2) ∅
                  (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
            |(precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b x) (dyadicRadius r₀) : ℝ) -
                (1+s)*(r₀ : ℝ)| < (r₀ : ℝ)/(2*(j : ℝ)) := by
  obtain ⟨Cfull, hCfull, hFull⟩ := stull2102_fixed_cut_full_copy_lower
    a b β lam d s hd hs hDim hβ hlam hDyadic y hRandom rate
  obtain ⟨Czero, hCzero, hZero⟩ := indexedReciprocal_zero_continuation_upper a b β
  obtain ⟨Cvar, hCvar, hVar⟩ := indexedReciprocal_adjacent_continuation_cost
    a b β lam hβ hlam hDyadic
  obtain ⟨Ctail, hCtail, hTail⟩ := reciprocalContinuation_tail_stability a b
  let D : ℝ := Cfull+Czero+Cvar+Ctail+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨J, hJ, hBudget⟩ := stull2102_fixed_cut_log_budget
    s (8*D) hs.1 (by positivity) h hgrowth
  refine ⟨J, hJ, ?_⟩
  intro n w hw j hj hFixed
  let S := highDimensionIndexedCut rate h j
  let H := h j
  let pref := binaryPrefix w S
  let m := H-S
  let P : ℕ → PlanePoint := fun k =>
    linePoint a b (reciprocalContinuationAbscissa β pref H k)
  let L := Real.logb 2 ((H : ℝ)+2)
  let E := D*(L+1)
  let δ : ℝ := 1/(4*(j : ℝ))
  have hjPos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hS : 0 < S := (hsep j).1
  have hSH : S < H := (hsep j).2.1
  have hSH' : S+1 ≤ H := hSH
  have hH : 0 < H := hS.trans hSH
  have hL : 0 ≤ L := fixedCut_log_nonneg H
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hBudgetAt (r : ℕ) (hrS : S < r) :
      E < δ*(r : ℝ) / 2 := by
    have hh := hBudget j hj r (by rw [← hFixed]; exact hrS)
    change 8*D*(L+1) < (r : ℝ)/(j : ℝ) at hh
    have hEq : δ*(r : ℝ)/2 = (r : ℝ)/(j : ℝ)/8 := by
      dsimp [δ]
      ring
    rw [hEq]
    dsimp only [E]
    linarith only [hh]
  have hLog (r : ℕ) (hr : r ≤ H) :
      Real.logb 2 ((r : ℝ)+2) ≤ L := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast Nat.add_le_add_right hr 2
  have hError (c : ℝ) (hc : 0 ≤ c) (hcd : c ≤ D)
      (r : ℕ) (hr : r ≤ H) :
      c*Real.logb 2 ((r : ℝ)+2)+c ≤ E := by
    have hh := mul_le_mul_of_nonneg_left (hLog r hr) hc
    have hmul := mul_le_mul_of_nonneg_right hcd (show 0 ≤ L+1 by linarith)
    dsimp only [E]
    nlinarith only [hh, hmul]
  have hZeroCost := hZero pref S H hS hSH.le (binaryPrefix_length w S)
  have hFloor : (S : ℝ) ≤ s*(H : ℝ) := by
    rw [show S = Nat.floor (s*(H : ℝ)) from hFixed]
    exact Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg H))
  have hStart : finitePrecisionMinimum P 0 (S+1) H ≤ (1+s)+δ := by
    obtain ⟨_, _, _, _, hAll⟩ := finitePrecisionMinimum_attained P 0 (S+1) H hSH'
    refine (hAll H hSH' le_rfl).trans ?_
    apply (div_le_iff₀ (Nat.cast_pos.mpr hH)).mpr
    have hcost := hError Czero hCzero (by dsimp [D]; linarith) H le_rfl
    have hsmall := hBudgetAt H hSH
    change (precisionComplexityNat (euclideanPresentation 2) ∅
      (P 0) (dyadicRadius H) : ℝ) ≤ _ at hZeroCost
    have hprod : 0 ≤ δ*(H : ℝ) := by positivity
    nlinarith only [hZeroCost, hFloor, hcost, hsmall, hprod]
  have hEnd : (1+s)-δ ≤ finitePrecisionMinimum P m (S+1) H := by
    obtain ⟨r, hrS, hrH, hr, _⟩ :=
      finitePrecisionMinimum_attained P m (S+1) H hSH'
    rw [hr]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < r))).mpr
    have hFullCost := hFull h n w hsep hgrowth hsq hw j r
      (by omega) hFixed (by omega) hrH
    change (1+s)*(r : ℝ)-Cfull*(Real.logb 2 ((r : ℝ)+2)+1) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (P m) (dyadicRadius r) : ℝ)
      at hFullCost
    have hcost := hError Cfull hCfull (by dsimp [D]; linarith) r hrH
    have hsmall := hBudgetAt r (by omega)
    have hprod : 0 ≤ δ*(r : ℝ) := by positivity
    nlinarith only [hFullCost, hcost, hsmall, hprod]
  have hStep (k : ℕ) (hk : k < m) :
      |finitePrecisionMinimum P (k+1) (S+1) H -
        finitePrecisionMinimum P k (S+1) H| < δ := by
    have hh := finitePrecisionMinimum_step P k (S+1) H (by omega) hSH' E hE
      (fun r hrS hrH => by
        have hraw := hVar pref S H k r (binaryPrefix_length w S) hH hSH.le hk
          (by omega) hrH
        have hcost := hError (Cvar+1) (by positivity) (by dsimp [D]; linarith) r hrH
        have hLr := fixedCut_log_nonneg r
        change |(precisionComplexityNat (euclideanPresentation 2) ∅
          (P (k+1)) (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P k) (dyadicRadius r) : ℝ)| ≤ _ at hraw
        linarith only [hraw, hcost, hLr])
    refine hh.trans_lt ?_
    apply (div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < S+1))).mpr
    have hsmall := hBudgetAt (S+1) (by omega)
    have hprod : 0 ≤ δ*((S+1 : ℕ) : ℝ) := by positivity
    linarith only [hsmall, hprod]
  obtain ⟨k, hk, hLower, r₀, hr₀S, hr₀H, hUpper⟩ :=
    indexedReciprocal_crossing_at_stage P m (S+1) H (1+s) δ
      (by omega) hSH' hδ hStart hEnd hStep
  refine ⟨k, r₀, hk, by omega, hr₀H, ?_⟩
  intro x hx hPrefix
  have hnear := fixedCut_prefix_distance β x hβ pref H m k hk (Nat.sub_le _ _)
    (by rw [binaryPrefix_length]; omega) hx hPrefix
  have hExt (r : ℕ) (hrH : r ≤ H) :
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P k) (dyadicRadius r) : ℝ)| ≤ E := by
    have h := hTail x (reciprocalContinuationAbscissa β pref H k) H r hrH hnear
    exact h.trans (hError Ctail hCtail (by dsimp [D]; linarith) H le_rfl)
  have hδeq : 1/(2*(j : ℝ)) = 2*δ := by dsimp [δ]; ring
  constructor
  · intro r hrS hrH
    have hlo := hLower r (by omega) hrH
    have hdiff := (abs_le.mp (hExt r hrH)).1
    have hsmall := hBudgetAt r hrS
    have hprod : 0 ≤ δ*(r : ℝ) := by positivity
    rw [hδeq]
    linarith only [hlo, hdiff, hsmall, hprod]
  · have hlo := hLower r₀ hr₀S hr₀H
    have hdiff := abs_le.mp (hExt r₀ hr₀H)
    have hsmall := hBudgetAt r₀ (by omega)
    have hprod : 0 < δ*(r₀ : ℝ) := mul_pos hδ (Nat.cast_pos.mpr (by omega))
    have hEq : (r₀ : ℝ)/(2*(j : ℝ)) = (2*δ)*(r₀ : ℝ) := by
      rw [← hδeq]
      ring
    rw [hEq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hdiff.1, hsmall, hprod],
      by linarith only [hUpper, hdiff.2, hsmall, hprod]⟩


end Kolmogorov.PointToSet
