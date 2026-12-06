/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionFreshRegion

/-!
# Fresh intervals with a fixed real cut

Stull, arXiv:2102.00134v3, Lemma 19. For a fixed positive
error allowance, all the enumeration and cap thresholds
are fixed before the stage index, rather than requiring a
specified convergence speed of parameter dimension.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- Stull, arXiv:2102.00134v3, Lemma 19: with a fixed tolerance
and fixed target rate, the fresh annular separation threshold is uniform
over stages. The rational cut encoding is allowed to decrease to the target. -/
theorem stull2102_fixed_cut_fresh_separation
    (a b d β s g : ℝ) (hd : 1 < d) (hs : 0 < s ∧ s < 1)
    (hg : 0 < g ∧ g ≤ s / 16)
    (hDim : ENNReal.ofReal d ≤ (staticPointDimensions
      (euclideanPresentation 2) ∅ (lineParameters a b)).1)
    (hβ : 0 < β ∧ β < 1 / 8)
    (rate : ℕ → ℚ)
    (hAnti : ∀ j, rate (j+1) ≤ rate j)
    (hRate : ∀ j, 0 < rate j ∧ rate j < 1)
    (hAbove : ∀ j, s ≤ (rate j : ℝ))
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (sq dq : ℚ)
    (hRates : 0 < (sq : ℝ) ∧ 0 < (dq : ℝ) ∧
      g/8 < s-(sq : ℝ) ∧ s-(sq : ℝ) < g/4 ∧
      g/8 < d-(dq : ℝ) ∧ d-(dq : ℝ) < g/4) :
    ∃ R : ℕ, ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
      (∀ i, h i ≤ (highDimensionIndexedCut rate h i)^2) →
      IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w →
      (∀ i, 2 ^ h i ≤ h (i+1)) →
      (∀ i, 0 < highDimensionIndexedCut rate h i ∧
        highDimensionIndexedCut rate h i < h i ∧
        h i < highDimensionIndexedCut rate h (i+1)) →
      ∀ j, 3 ≤ j → ∀ r, R ≤ r → h (j-1) < r →
        r ≤ highDimensionIndexedCut rate h j →
        ∀ u v : ℝ, u*binaryReal w+v = a*binaryReal w+b →
          dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) < dyadicRadius (h (j-1)) →
          let η := randomRegionRate sq dq (h (j-1)) r
          (η-g^2/512)*(r : ℝ) + (g/16)*
            ((r : ℝ)+Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 ∅ (lineParameters u v) r
            (advisedCapAdvice 2 (by decide) ∅ (lineParameters a b) η r) : ℝ) := by
  obtain ⟨C, hC, hComp⟩ := indexedReciprocal_fresh_competing_line_lower
    a b β rate y hβ hAnti hRate hRandom
  let δ := g/16
  let θ := g^2/512
  let ζ := θ/4
  have hδ : 0 < δ := div_pos hg.1 (by norm_num)
  have hθ : 0 < θ := div_pos (pow_pos hg.1 _) (by norm_num)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨D, hD⟩ := staticPointDimension_linear_lower
    2 ∅ (lineParameters a b) d (by linarith) hDim ζ hζ
  let E := 2*C+|D|+1
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound E (θ/2)
    (by positivity)
  refine ⟨R, ?_⟩
  intro h n w hsq hw hgrowth hsep j hj r hrR hmr hrCut u v hinc hdistLow hdistHigh η
  let m := h (j-1)
  let distance := dist (lineParameters u v) (lineParameters a b)
  let Lr := Real.logb 2 ((r : ℝ)+2)
  let Lm := Real.logb 2 ((m : ℝ)+2)
  let E₀ := C*(Lr+Lm)+C
  have hmPos : 0 < m := (hsep (j-1)).1.trans (hsep (j-1)).2.1
  have hmr' : m ≤ r := hmr.le
  have hrPos : 0 < r := hmPos.trans_le hmr'
  have hmR : (m : ℝ) ≤ r := by exact_mod_cast hmr'
  have hrReal : 0 < (r : ℝ) := Nat.cast_pos.mpr hrPos
  have hEtaMul : η*(r : ℝ) = (sq : ℝ)*((r : ℝ)-(m : ℝ))+(dq : ℝ)*(m : ℝ) :=
    randomRegionRate_mul_precision sq dq m r hrPos
  have hEta0 : 0 ≤ (η : ℝ) := by
    have hh := add_nonneg (mul_nonneg hRates.1.le (sub_nonneg.mpr hmR))
      (mul_nonneg hRates.2.1.le (Nat.cast_nonneg (α := ℝ) m))
    rw [← hEtaMul] at hh
    exact (mul_nonneg_iff_of_pos_right hrReal).mp hh
  have hAlpha : (η+δ)*(r : ℝ) ≤ s*((r : ℝ)-(m : ℝ))+d*(m : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right
      (show (sq : ℝ)+δ ≤ s by dsimp [δ]; linarith [hRates.2.2.1])
      (sub_nonneg.mpr hmR)
    have h₂ := mul_le_mul_of_nonneg_right
      (show (dq : ℝ)+δ ≤ d by dsimp [δ]; linarith [hRates.2.2.2.2.1])
      (Nat.cast_nonneg (α := ℝ) m)
    nlinarith only [hEtaMul, h₁, h₂]
  have hdpos : 0 < distance := (dyadicRadius_pos r).trans_le hdistLow
  have hd1 : distance < 1 := by
    have hrad := dyadicRadius_antitone (show 0 ≤ m by omega)
    have hzero : dyadicRadius 0 = 1 := by simp [dyadicRadius]
    rw [hzero] at hrad
    exact hdistHigh.trans_le hrad
  obtain ⟨k, hkr, hkLow, hkHigh⟩ :=
    exists_dyadicRadius_bracket distance r hdpos hd1 hdistLow
  have hmk : m ≤ k := by
    by_contra hbad
    have hrad := dyadicRadius_antitone (show k+1 ≤ m by omega)
    exact (not_lt_of_ge hrad) (hkLow.trans hdistHigh)
  have hneq : (u,v) ≠ (a,b) := by
    intro heq
    have hu := congrArg Prod.fst heq
    have hv := congrArg Prod.snd heq
    change u = a at hu
    change v = b at hv
    have hh : distance = 0 := by dsimp [distance]; rw [hu,hv,dist_self]
    linarith
  have hRaw := hComp h n w hsq hw hgrowth hsep η hEta0 j hj r k hmk hkr hrCut
    u v hinc hneq (by simpa only [distance,dist_comm] using hkLow.le)
    (by simpa only [distance,dist_comm] using hkHigh)
  have hScaled := mul_le_mul_of_nonneg_right (hAbove j) (Nat.cast_nonneg (α := ℝ) (r-k))
  have hRaw' :
      min (η*(r : ℝ)) (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius k) : ℝ) + s*((r-k : ℕ) : ℝ)-E₀ ≤
      (advisedPrecisionComplexityNat 2 ∅ (lineParameters u v) r
        (advisedCapAdvice 2 (by decide) ∅ (lineParameters a b) η r) : ℝ) := by
    change _ + (rate j : ℝ)*((r-k : ℕ) : ℝ)-C*(Lr+Lm)-C ≤ _ at hRaw
    dsimp only [E₀]
    linarith only [hRaw, hScaled]
  have hLog : Lm ≤ Lr := Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by linarith only [hmR])
  have hLr := indexedReciprocal_fresh_log_nonneg r
  have hErr : E₀+|D| ≤ E*Lr+E := by
    have hh := mul_le_mul_of_nonneg_left hLog hC
    have hh' := mul_nonneg (show 0 ≤ |D|+1 by positivity) hLr
    dsimp only [E₀,E]
    nlinarith only [hh,hh',hC]
  have hAbsorb := (hErr.trans (hR r hrR))
  have hζk : ζ*(k : ℝ) ≤ θ/4*(r : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hkr) hζ.le
  have hBudget : E₀+ζ*(k : ℝ)+|D| ≤ θ*(r : ℝ) := by
    have hh := mul_nonneg hθ.le hrReal.le
    nlinarith only [hAbsorb,hζk,hh]
  have hPlain : (d-ζ)*(k : ℝ)-|D| ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius k) : ℝ) := by
    linarith only [hD k,le_abs_self D]
  have hSep := randomRegion_min_separation d s δ θ η ζ |D| E₀ _ _ r m k hmk hkr
    hδ.le (by dsimp [δ]; linarith [hg.2,hs.1]) (by linarith [hs.2]) hζ.le
    (abs_nonneg D) hAlpha hBudget hPlain hRaw'
  have hRadius : Real.logb 2 (dyadicRadius k) = -(k : ℝ) := by
    change Real.logb 2 (((2 : ℝ)⁻¹)^k) = _
    rw [Real.logb_pow, Real.logb_inv,Real.logb_self_eq_one (by norm_num)]
    ring
  have hLogD : Real.logb 2 distance ≤ -(k : ℝ) := by
    rw [← hRadius]
    exact Real.logb_le_logb_of_le (by norm_num) hdpos hkHigh
  have hLogTerm : δ*((r : ℝ)+Real.logb 2 distance) ≤ δ*((r-k : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    rw [Nat.cast_sub hkr]
    linarith only [hLogD]
  exact (add_le_add le_rfl hLogTerm).trans hSep

/-- Stull, arXiv:2102.00134v3, Lemma 19: an eventual fresh-region
bound on a separated normalized stream, using the fixed real cut,
asymptotic good-scale upper bounds, and the previous endpoint guard.
For each fixed error allowance no next-stage threshold is required. -/
theorem stull2102_fixed_cut_fresh_lower
    (a b d β lam s : ℝ) (hd : 1 < d ∧ d ≤ 2) (hs : 0 < s ∧ s < 1)
    (hDim : ENNReal.ofReal d ≤ (staticPointDimensions
      (euclideanPresentation 2) ∅ (lineParameters a b)).1)
    (ha : a ≠ 0) (hβ : 0 < β ∧ β < 1/8) (hlam : a*β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ)*((2 : ℝ)^k)⁻¹)
    (rate : ℕ → ℚ) (hAnti : ∀ j, rate (j+1) ≤ rate j)
    (hRate : ∀ j, 0 < rate j ∧ rate j < 1)
    (hAbove : ∀ j, s ≤ (rate j : ℝ))
    (hLimit : Tendsto (fun j => (rate j : ℝ)) atTop (nhds s))
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (h n : ℕ → ℕ) (w : ℕ → Bool)
    (hsep : ∀ j, 0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧ h j < highDimensionIndexedCut rate h (j+1))
    (hgrowth : ∀ j, 2^h j ≤ h (j+1))
    (hsq : ∀ j, h j ≤ (highDimensionIndexedCut rate h j)^2)
    (hw : IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w)
    (hFixed : ∀ j, highDimensionIndexedCut rate h j = Nat.floor (s*(h j : ℝ)))
    (g : ℚ) (hg : 0 < (g : ℝ) ∧ (g : ℝ) ≤ s/16)
    (hGood : ∀ᶠ j : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius (h j)) : ℝ) ≤ (d+(g : ℝ))*(h j : ℝ))
    (hCopy : ∀ᶠ j : ℕ in atTop,
      (1+s-(g : ℝ))*(h j : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal w)) (dyadicRadius (h j)) : ℝ)) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ r, h (j-1) < r → r ≤ highDimensionIndexedCut rate h j →
      (1+s-6*(g : ℝ))*(r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ) := by
  let G : ℝ := g
  have hG : 0 < G := hg.1
  have hGsmall : G ≤ 1 := by linarith [hg.2,hs.2]
  obtain ⟨sq,dq,hrates⟩ := randomRegion_exists_rational_rates s d G hG
    (by linarith [hg.2,hs.1]) (by linarith [hd.1])
  obtain ⟨Rsep,hSeparation⟩ := stull2102_fixed_cut_fresh_separation
    a b d β s G hd.1 hs hg hDim hβ rate hAnti hRate hAbove y hRandom sq dq hrates
  obtain ⟨Cx,hCx,hConditional⟩ :=
    indexedReciprocalBlockStream_conditional_upper_uniform a b β lam hβ hlam hDyadic ha
  obtain ⟨Cmid,hCmid,hMid⟩ :=
    indexedReciprocal_previous_midpoint_all_scales a b (d+G) rate (fun _ => g)
      (fun j => by exact_mod_cast (hRate j).1.le) Cx hCx
  obtain ⟨Cj,hCj,hJoint⟩ := indexedReciprocal_fresh_joint_lower a b β rate y hβ hRandom
  obtain ⟨Ccap,hCcap,hCap⟩ := advisedCapAdvice_profile_uniform 2 (by decide) ∅ (lineParameters a b)
  obtain ⟨Cloc,hCloc,hLocal⟩ := indexedReciprocal_fresh_localized_enumeration a b G 4 hG (by norm_num)
  let θ : ℝ := G^2/512
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨Rcap,hRcap⟩ := eventually_logarithmic_precision_bound Ccap θ hθ
  obtain ⟨D,hParam⟩ := staticPointDimension_linear_lower 2 ∅ (lineParameters a b)
    d (by linarith [hd.1]) hDim (G/16) (by positivity)
  obtain ⟨Rpar,hRpar⟩ := eventually_logarithmic_precision_bound (|D|+1) (G/16) (by positivity)
  let C : ℝ := 2*Cj+Cmid+Cloc+1
  obtain ⟨Rerr,hRerr⟩ := eventually_logarithmic_precision_bound C (G/2) (by positivity)
  have hIndex : ∀ j, j ≤ h j := by
    have hExp (k : ℕ) : k < 2^k := by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hh := (hExp (h j)).trans_le (hgrowth j)
        omega
  obtain ⟨Jgood,hJgood⟩ := eventually_atTop.mp hGood
  obtain ⟨Jcopy,hJcopy⟩ := eventually_atTop.mp hCopy
  obtain ⟨Jrate,hJrate⟩ := eventually_atTop.mp
    (hLimit.eventually_lt_const (show s < s+G by linarith))
  have hExpLim : Tendsto (fun j : ℕ => ((2 : ℝ)^j)⁻¹) atTop (nhds 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨Jexp,hJexp⟩ := eventually_atTop.mp (hExpLim.eventually_lt_const hG)
  let R := max Rsep (max Rcap (max Rpar Rerr))
  refine ⟨max 3 (max (Jgood+1) (max (Jcopy+1) (max (Jrate+1) (max (Jexp+1) (R+1))))), ?_⟩
  intro j hj r hHr' hrCut
  let i := j-1
  let H := h i
  let S := highDimensionIndexedCut rate h i
  let x := binaryReal w
  let p := lineParameters a b
  let P := linePoint a b x
  let η : ℝ := randomRegionRate sq dq H r
  let σ := advisedCapAdvice 2 (by decide) ∅ p η r
  let Lr := Real.logb 2 ((r : ℝ)+2)
  let LH := Real.logb 2 ((H : ℝ)+2)
  have hj3 : 3 ≤ j := (le_max_left _ _).trans hj
  have hi : 0 < i := by dsimp [i]; omega
  have hRj : R+1 ≤ j := by omega
  have hRH : R ≤ H := by
    have hh := hIndex i
    dsimp [H,i] at *
    omega
  have hRr : R ≤ r := hRH.trans hHr'.le
  have hH : 0 < H := (hsep i).1.trans (hsep i).2.1
  have hHr : H ≤ r := hHr'.le
  have hHrR : (H : ℝ) ≤ r := by exact_mod_cast hHr
  have hrPos : 0 < (r : ℝ) := Nat.cast_pos.mpr (hH.trans_le hHr)
  have hLr := indexedReciprocal_fresh_log_nonneg r
  have hLH := indexedReciprocal_fresh_log_nonneg H
  have hLog : LH ≤ Lr := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hx : 0 ≤ x ∧ x ≤ 1 := indexedReciprocal_fresh_abscissa_bounds w
  have hηMul : η*(r : ℝ) = (sq : ℝ)*((r : ℝ)-(H : ℝ))+(dq : ℝ)*(H : ℝ) :=
    randomRegionRate_mul_precision sq dq H r (by exact_mod_cast hrPos)
  have hRem : 0 ≤ (r : ℝ)-(H : ℝ) := sub_nonneg.mpr hHrR
  have hη : 0 ≤ η := by
    apply (mul_nonneg_iff_of_pos_right hrPos).mp
    rw [hηMul]
    exact add_nonneg (mul_nonneg hrates.1.le hRem)
      (mul_nonneg hrates.2.1.le (Nat.cast_nonneg H))
  have hηUpper : η*(r : ℝ) ≤ (d-G/8)*(r : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right
      (show (sq : ℝ) ≤ d-G/8 by linarith [hrates.2.2.1,hs.2,hd.1]) hRem
    have h₂ := mul_le_mul_of_nonneg_right
      (show (dq : ℝ) ≤ d-G/8 by linarith [hrates.2.2.2.2.1]) (Nat.cast_nonneg (α := ℝ) H)
    nlinarith only [hηMul,h₁,h₂]
  have hηD : η ≤ d := by
    apply (mul_le_mul_iff_of_pos_right hrPos).mp
    have hh := mul_nonneg (show 0 ≤ G/8 by positivity) hrPos.le
    nlinarith only [hηUpper,hh]
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hGsmall),hGsmall]
  have hParamCost : η*(r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r) : ℝ) := by
    have hh := hRpar r ((show Rpar ≤ R by dsimp [R]; omega).trans hRr)
    have hpos := mul_nonneg (show 0 ≤ |D|+1 by positivity) hLr
    have hp := hParam r
    linarith only [hh,hpos,hp,hηUpper,le_abs_self D]
  have hCapAt := (hCap η hη r).2 r le_rfl
  have hMin : min (η*(r : ℝ)) (precisionComplexityNat (euclideanPresentation 2) ∅
      p (dyadicRadius r) : ℝ) = η*(r : ℝ) := min_eq_left hParamCost
  change |(advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) -
    min (η*(r : ℝ)) (precisionComplexityNat (euclideanPresentation 2) ∅
      p (dyadicRadius r) : ℝ)| ≤ Ccap*Lr+Ccap at hCapAt
  rw [hMin] at hCapAt
  have hCapUpper : (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) ≤ (η+θ)*(r : ℝ) := by
    have hh := hRcap r ((show Rcap ≤ R by dsimp [R]; omega).trans hRr)
    change Ccap*Lr+Ccap ≤ θ*(r : ℝ) at hh
    linarith only [(abs_le.mp hCapAt).2,hh]
  have hLoc := hSeparation h n w hsq hw hgrowth hsep j hj3 r
    ((show Rsep ≤ R by dsimp [R]; omega).trans hRr) hHr' hrCut
  have hEnum := hLocal x hx.1 hx.2 σ r H η hHr hη
    (by change η+θ ≤ 4; linarith [hd.2]) hCapUpper hLoc
  have hGoodAt := hJgood i (by dsimp [i]; omega)
  have hCopyAt := hJcopy i (by dsimp [i]; omega)
  have hRateAt := hJrate i (by dsimp [i]; omega)
  have hExpAt := hJexp i (by dsimp [i]; omega)
  have hParUpper : (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius H) : ℝ) ≤
      (d+G+((2 : ℝ)^i)⁻¹)*(H : ℝ) := by
    exact hGoodAt.trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ ((2 : ℝ)^i)⁻¹ by positivity] : d+G ≤ d+G+((2 : ℝ)^i)⁻¹)
      (Nat.cast_nonneg H))
  have hPointGuard : (1+(rate i : ℝ)-2*G)*(H : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ P (dyadicRadius H) : ℝ) := by
    exact (mul_le_mul_of_nonneg_right (show 1+(rate i : ℝ)-2*G ≤ 1+s-G by linarith)
      (Nat.cast_nonneg H)).trans hCopyAt
  have hCond := hConditional rate h n (signedBinaryBit (y 0)) w hsep hw i hi
  have hMidBound := hMid h x hx.1 hx.2 j (by omega) hParUpper hCond hPointGuard
  have hMidLoss : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅ p P H r : ℝ) ≤
      (d-1+4*G)*(H : ℝ)+Cmid*LH+Cmid := by
    have hAntiCond : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅ p P H r : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅ p P H H : ℝ) := by
      unfold conditionalPrecisionComplexityNat
      apply Nat.cast_le.mpr
      apply ENat.toNat_le_toNat ?_ (conditionalPrecisionComplexity_finite 2 2 (by decide) (by decide) ∅ p P H H)
      have hRadius : dyadicRadius r ≤ dyadicRadius H := dyadicRadius_antitone hHr
      unfold conditionalPrecisionComplexity
      refine iSup_le fun k => iSup_le fun hk => ?_
      exact le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hRadius) le_rfl)
    have hh := mul_le_mul_of_nonneg_right
      (show d+G-1+((2 : ℝ)^i)⁻¹+2*G ≤ d-1+4*G by linarith)
      (Nat.cast_nonneg H)
    change _ ≤ (d+G-1+((2 : ℝ)^i)⁻¹+2*G)*(H : ℝ)+Cmid*LH+Cmid at hMidBound
    linarith only [hAntiCond,hMidBound,hh]
  have hJointAt := hJoint h n w hw hgrowth hsep η hη j (by omega) r hHr hrCut hParamCost
  have hCut : s*(H : ℝ) ≤ (S : ℝ)+1 := by
    rw [show S = Nat.floor (s*(H : ℝ)) from hFixed i]
    exact (Nat.lt_floor_add_one _).le
  have hCapLower : s*((r : ℝ)-(H : ℝ))+d*(H : ℝ)-G/4*(r : ℝ) ≤ η*(r : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right
      (show s-G/4 ≤ (sq : ℝ) by linarith [hrates.2.2.2.1]) hRem
    have h₂ := mul_le_mul_of_nonneg_right
      (show d-G/4 ≤ (dq : ℝ) by linarith [hrates.2.2.2.2.2]) (Nat.cast_nonneg (α := ℝ) H)
    nlinarith only [hηMul,h₁,h₂]
  have hErr : Cj*(Lr+LH)+Cj+Cmid*LH+Cmid+Cloc*Lr+Cloc+1 ≤ G/2*(r : ℝ) := by
    have hh := hRerr r ((show Rerr ≤ R by dsimp [R]; omega).trans hRr)
    have h1 := mul_le_mul_of_nonneg_left hLog hCj
    have h2 := mul_le_mul_of_nonneg_left hLog hCmid
    have h3 := mul_nonneg (show 0 ≤ Lr by exact hLr) (show 0 ≤ (1 : ℝ) by norm_num)
    change C*Lr+C ≤ G/2*(r : ℝ) at hh
    dsimp only [C] at hh
    nlinarith only [hh,h1,h2,h3,hCj]
  change η*(r : ℝ)+(S : ℝ)+((r : ℝ)-(H : ℝ))-Cj*(Lr+LH)-Cj ≤
    (advisedPrecisionComplexityNat 3 ∅ (lineTriplePoint a b x) r σ : ℝ) at hJointAt
  change (advisedPrecisionComplexityNat 3 ∅ (lineTriplePoint a b x) r σ : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) ∅ P (dyadicRadius r) : ℝ)+
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅ p P H r : ℝ)+
    G/8*(r : ℝ)+Cloc*Lr+Cloc at hEnum
  have hScaled := mul_le_mul_of_nonneg_left hHrR (show 0 ≤ 4*G by positivity)
  have hExtra : 0 ≤ G*(r : ℝ) := mul_nonneg hG.le hrPos.le
  change (1+s-6*G)*(r : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) ∅ P (dyadicRadius r) : ℝ)
  nlinarith only [hJointAt,hEnum,hMidLoss,hCapLower,hCut,hErr,hScaled,hExtra]


end Kolmogorov.PointToSet
