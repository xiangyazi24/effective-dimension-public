/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma31Chords
import EffectiveDimension.Distance.FiedlerStullSelectedTealIntervals
import EffectiveDimension.Distance.FiedlerStullTealDistanceTransfer
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Selected teal reconstruction

Fiedler–Stull, arXiv:2309.11701v1, Lemma 31.
The proof adapts the integer cap argument of FiedlerStullLemma31:
a lowered cap baseline absorbs the one-step rounding error. The
extra advice length is paid, rather than requiring exact teal
conditions at the rounded endpoints.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Computability

noncomputable section

/-- The cap proof of Lemma 31 permits a small linear deficit in both
profile baselines, by lowering the baseline of the cap and paying the
additional loss in the advice length. -/
private theorem teal_reconstruction_with_deficit (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∀ δ : ℝ, 0 < δ → ∃ deficit : ℝ, 0 < deficit ∧ ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ C₀ * a → R ≤ b →
      d * (2 - D) * ((b : ℝ) - a) + μ * b ≤ 2 * a →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b - deficit * (b : ℝ) ≤
        pinnedDistancePrecisionProfile A y s + ((b : ℝ) - s)) →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b - deficit * (b : ℝ) ≤
        pinnedDistancePrecisionProfile A y s + fiedlerStullTheorem16Gain d D b s) →
      ∃ (σ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          b b a σ ≤ (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) σ : ℝ) ≤
          δ * (b : ℝ) := by
  let F := pinnedDistancePrecisionProfile A y
  let B := oracleJoin A (pointOracle x)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨CC, hCC, hC⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨CL, hCL, hL⟩ := stull_pinnedLemma12 A x
  obtain ⟨CS, hS⟩ := oracleComplexity_le_length_add_log B
  intro δ hδ
  have hD0 : 0 < D := by linarith
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (min (δ / 12) (1 / 16)) ((d - 1) / (2 * D)) by
      have : 0 < (d - 1) / (2 * D) := div_pos (by linarith) (by positivity)
      positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  have hεs : (ε : ℝ) < 1 / 16 :=
    hε₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : (ε : ℝ) < δ / 12 :=
    hε₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεd : (ε : ℝ) < (d - 1) / (2 * D) := hε₁.trans_le (min_le_right _ _)
  obtain ⟨CP₀, hP⟩ := interval_cap_parameter ε hε
  let Czero := oracleComplexity ∅ (stullParameterWord ε (0 : ℚ))
  let CP := max CP₀ Czero
  obtain ⟨NL, hNL⟩ := hL ε hε
  obtain ⟨NH, hNH⟩ := fiedlerStullLemma31Competitors A x y hxy hc2 hc4 hC5 hd hdD hD2
    hdim hDim C₀ μ hμ ε hε
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  obtain ⟨NG, hNG⟩ := pinnedLemma31LogAbsorption_proved CG (CG + F 0)
    ((ε : ℝ) / 2) hCG (by positivity) (by positivity)
  obtain ⟨NC, hNC⟩ := pinnedLemma31LogAbsorption_proved CC CC
    ((ε : ℝ) / 2) hCC hCC (by positivity)
  obtain ⟨NR, hNR⟩ := pinnedLemma31LogAbsorption_proved
    (CL + 2) (CL + (CP : ℝ) + |CS| + 4) (ε : ℝ)
    (by positivity) (by positivity) hε₀
  refine ⟨(ε : ℝ), hε₀, max (max NL NH) (max NG (max NC NR)), ?_⟩
  intro a b ha hab hbC hR hmarg hbase hbase2
  have hB : 0 < b := by omega
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hB
  have hG' : ∀ i : ℕ, i ≤ b →
      F b - F i ≤ 2 * ((b : ℝ) - i) + CG * Real.logb 2 ((b : ℝ) + 2) + CG := by
    intro i hi
    exact hG i b hi
  have hGlog : CG * Real.logb 2 ((b : ℝ) + 2) + (CG + F 0) ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNG b (by omega)
  have hClog : CC * Real.logb 2 ((b : ℝ) + 2) + CC ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNC b (by omega)
  have hRlog : (CL + 2) * Real.logb 2 ((b : ℝ) + 2) + (CL + (CP : ℝ) + |CS| + 4) ≤
      (ε : ℝ) * (b : ℝ) := hNR b (by omega)
  have hFub : F b ≤ 3 * (b : ℝ) := by
    have hg := hG' 0 (Nat.zero_le b)
    push_cast at hg
    nlinarith only [hg, hGlog,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  let P := F b - (ε : ℝ) * (b : ℝ)
  have hPub : P ≤ 3 * (b : ℝ) := by
    dsimp only [P]
    linarith only [hFub, mul_nonneg hε₀.le hbr.le]
  let G : ℕ → ℝ := fiedlerStullTheorem16Gain d D b
  have hGe : ∀ s : ℕ, a ≤ s → s ≤ b → 2 * (ε : ℝ) * (b : ℝ) ≤ G s := by
    intro s _ hsb
    have hsbR : (s : ℝ) ≤ b := by exact_mod_cast hsb
    have hcoef : 0 ≤ d + 1 - D := by linarith
    have hlow : (d - 1) / D * (b : ℝ) ≤ G s := by
      dsimp only [G, fiedlerStullTheorem16Gain]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD0]
      nlinarith
    have h2 : 2 * (ε : ℝ) ≤ (d - 1) / D := by
      rw [lt_div_iff₀ (by positivity)] at hεd
      rw [le_div_iff₀ hD0]; linarith
    nlinarith
  have hparam : ∃ η : ℚ, 0 ≤ η ∧
      P - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) ∧
      (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) ∧
      oracleComplexity ∅ (stullParameterWord ε η) ≤ CP := by
    by_cases hlarge : 4 * (ε : ℝ) * (b : ℝ) ≤ P
    · obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hP P b hB hlarge hPub
      exact ⟨η, hη, hηl, Or.inr hηu, hηcost.trans (le_max_left _ _)⟩
    · refine ⟨0, le_rfl, ?_, Or.inl rfl, le_max_right CP₀ Czero⟩
      push_cast
      linarith only [lt_of_not_ge hlarge]
  obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hparam
  have hκb : 0 ≤ (ε : ℝ) * (b : ℝ) := mul_nonneg hε₀.le hbr.le
  let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
  have hη' : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  have hcap := hC (η : ℝ) hη' b
  have hcap' : (advisedPrecisionComplexityNat 2 A y b σ : ℝ) ≤
      ((η : ℝ) + (ε : ℝ) / 2) * (b : ℝ) := by
    have hf := le_abs_self ((advisedPrecisionComplexityNat 2 A y b σ : ℝ) -
      min ((η : ℝ) * (b : ℝ)) (F b))
    have hu : |(advisedPrecisionComplexityNat 2 A y b σ : ℝ) -
      min ((η : ℝ) * (b : ℝ)) (F b)| ≤ CC * Real.logb 2 ((b : ℝ) + 2) + CC :=
      hcap.2 b le_rfl
    linarith only [hf, hu, hClog, min_le_left ((η : ℝ) * (b : ℝ)) (F b)]
  have hcomp := hNH a b ha hab.le hbC (le_trans (le_max_right _ _) (le_trans
    (le_max_left _ _) hR)) hmarg (η : ℝ) hη'
  have hsep : StullCircleSeparation A x y b a ε η σ := by
    rcases hηu with hzero | hmargin
    · subst η
      intro w hwy hnear hwcircle hdeep
      obtain ⟨s, has, hsb, _, hs⟩ := hcomp w hwy hnear hwcircle hdeep
      have hFs : 0 ≤ F s := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      change 0 ≤ pinnedDistancePrecisionProfile A y s at hFs
      have hg := hGe s has hsb
      simp only [Rat.cast_zero, zero_mul, min_eq_right hFs, zero_add] at hs ⊢
      have hs' := hs
      change 2 * (ε : ℝ) * (b : ℝ) ≤ fiedlerStullTheorem16Gain d D b s at hg
      have h1 := min_le_left ((ε : ℝ) * (b : ℝ))
        ((b : ℝ) + Real.logb 2 (dist w y) - (ε : ℝ) * (b : ℝ))
      have h2 := min_le_right ((ε : ℝ) * (b : ℝ))
        ((b : ℝ) + Real.logb 2 (dist w y) - (ε : ℝ) * (b : ℝ))
      have key : min ((ε : ℝ) * (b : ℝ))
          ((b : ℝ) + Real.logb 2 (dist w y) - (ε : ℝ) * (b : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A w b
            (advisedCapAdvice 2 (by decide) A y 0 b) : ℝ) := by
        rcases le_total (fiedlerStullTheorem16Gain d D b s)
            ((b : ℝ) + Real.logb 2 (dist w y)) with hGu | hGu
        · rw [min_eq_left hGu] at hs'; linarith
        · rw [min_eq_right hGu] at hs'; linarith
      simpa only [σ, Rat.cast_zero] using key
    · apply stullCircleSeparation_of_two_baselines A x y a b ε η σ F G P hbase hbase2 hGe
      · linarith only [hmargin, hκb]
      · exact hcomp
  have hword : (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) ≤ CP := by
    exact_mod_cast hηcost
  let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) + CL * Real.logb 2 ((b : ℝ) + 2) + CL
  have hbudget : 0 ≤ budget := by
    dsimp only [budget]
    have : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := capLogScale_nonneg b
    positivity
  have hfirst : stullThreePrecisionComplexity B y (dist x y) b b a σ ≤
      (⌊budget⌋₊ : ENat) :=
    (hNL y η σ b a hη (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR))
      hab hcap' hsep).1
  have hMax : max 0 (F b - (η : ℝ) * (b : ℝ)) = F b - (η : ℝ) * (b : ℝ) := by
    apply max_eq_right
    rcases hηu with hzero | hmargin
    · subst η
      have hFb : 0 ≤ F b := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      simpa using hFb
    · change (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤
          F b - (ε : ℝ) * (b : ℝ) at hmargin
      linarith only [hmargin, hκb]
  have hlength : (σ.length : ℝ) ≤ F b - (η : ℝ) * (b : ℝ) + CC * Real.logb 2 ((b : ℝ) + 2) + CC := by
    have hl : (σ.length : ℝ) ≤ max 0 (F b - (η : ℝ) * (b : ℝ)) +
        CC * Real.logb 2 ((b : ℝ) + 2) + CC := hcap.1
    simpa only [hMax] using hl
  have hlength' : (σ.length : ℝ) ≤ 4 * (b : ℝ) := by
    nlinarith only [hlength, hFub, hClog, mul_nonneg hη' hbr.le,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  have hlengthlog : Real.logb 2 ((σ.length : ℝ) + 1) ≤ 2 + Real.logb 2 ((b : ℝ) + 2) := by
    have hexp : (σ.length : ℝ) + 1 ≤ 4 * ((b : ℝ) + 2) := by linarith only [hlength']
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (σ.length : ℝ) + 1 by positivity) hexp
    rw [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : (b : ℝ) + 2 ≠ 0)] at hh
    have hfour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hfour] at hh
    exact hh
  refine ⟨σ, ⌊budget⌋₊, hfirst, ?_⟩
  have hfloor : (⌊budget⌋₊ : ℝ) ≤ budget := Nat.floor_le hbudget
  have hcharge := hS σ
  change (⌊budget⌋₊ : ℝ) ≤ (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) + CL * Real.logb 2 ((b : ℝ) + 2) + CL at hfloor
  have hηloss : F b - 5 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) := by
    dsimp only [P] at hηl
    linarith only [hηl]
  change (⌊budget⌋₊ : ℝ) + (oracleComplexity B σ : ℝ) ≤ δ * (b : ℝ)
  have hlogn : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := capLogScale_nonneg b
  nlinarith only [hfloor, hword, hcharge, hlengthlog, hlength, hClog, hηloss,
    hκb, hRlog, le_abs_self CS, hlogn, hCC,
    mul_le_mul_of_nonneg_right (show 12 * (ε : ℝ) ≤ δ by linarith) hbr.le]

private theorem rounded_teal_baselines (A : Set ℕ) (y : PlanePoint)
    {d D a b deficit : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hDeficit : 0 ≤ deficit)
    (hT : Teal (rinterpolate (pinnedDistancePrecisionProfile A y)) a b)
    (hG : ∀ s ∈ Icc a b,
      rinterpolate (pinnedDistancePrecisionProfile A y) b ≤
        rinterpolate (pinnedDistancePrecisionProfile A y) s +
          (d*b-(d+1-D)*s)/D)
    (hround : pinnedDistancePrecisionProfile A y ⌈b⌉₊ -
        rinterpolate (pinnedDistancePrecisionProfile A y) b ≤ deficit * (⌈b⌉₊ : ℝ)) :
    (∀ s : ℕ, ⌈a⌉₊ ≤ s → s ≤ ⌈b⌉₊ →
      pinnedDistancePrecisionProfile A y ⌈b⌉₊ - deficit * (⌈b⌉₊ : ℝ) ≤
        pinnedDistancePrecisionProfile A y s + ((⌈b⌉₊ : ℝ) - s)) ∧
    (∀ s : ℕ, ⌈a⌉₊ ≤ s → s ≤ ⌈b⌉₊ →
      pinnedDistancePrecisionProfile A y ⌈b⌉₊ - deficit * (⌈b⌉₊ : ℝ) ≤
        pinnedDistancePrecisionProfile A y s +
          fiedlerStullTheorem16Gain d D ⌈b⌉₊ s) := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let j := ⌈b⌉₊
  have hD0 : 0 < D := by linarith
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hDeficitJ : 0 ≤ deficit * (j : ℝ) := mul_nonneg hDeficit (Nat.cast_nonneg _)
  change F j - f b ≤ deficit * (j : ℝ) at hround
  have hboth : ∀ s : ℕ, ⌈a⌉₊ ≤ s → s ≤ j →
      F j - deficit * (j : ℝ) ≤ F s + ((j : ℝ) - s) ∧
      F j - deficit * (j : ℝ) ≤ F s + fiedlerStullTheorem16Gain d D j s := by
    intro s hs hsj
    by_cases hsb : (s : ℝ) ≤ b
    · have has : a ≤ (s : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hs)
      have hm : (s : ℝ) ∈ Icc a b := ⟨has, hsb⟩
      have ht := hT hm
      have hg := hG (s : ℝ) hm
      change f b - b ≤ f (s : ℝ) - s at ht
      change f b ≤ f (s : ℝ) + (d*b-(d+1-D)*(s : ℝ))/D at hg
      have hfs : f (s : ℝ) = F s := rinterpolate_natCast F s
      rw [hfs] at ht hg
      have hgain : (d*b-(d+1-D)*(s : ℝ))/D ≤
          fiedlerStullTheorem16Gain d D j s := by
        unfold fiedlerStullTheorem16Gain
        apply div_le_div_of_nonneg_right _ hD0.le
        have hm' := mul_le_mul_of_nonneg_left hbj (show 0 ≤ d by linarith)
        linarith only [hm']
      exact ⟨by linarith only [ht,hround,hbj],
        by linarith only [hg,hgain,hround]⟩
    · have hjs : j ≤ s := Nat.ceil_le.mpr (le_of_lt (lt_of_not_ge hsb))
      have heq : s = j := le_antisymm hsj hjs
      subst s
      have hgain : 0 ≤ fiedlerStullTheorem16Gain d D j j := by
        unfold fiedlerStullTheorem16Gain
        apply div_nonneg _ hD0.le
        have hprod := mul_nonneg (show 0 ≤ D-1 by linarith)
          (Nat.cast_nonneg (α := ℝ) j)
        nlinarith only [hprod]
      exact ⟨by linarith only [hDeficitJ],by linarith only [hDeficitJ,hgain]⟩
  exact ⟨fun s hs hsj => (hboth s hs hsj).1,
    fun s hs hsj => (hboth s hs hsj).2⟩

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemma 31, p. 21.
On the actual selected teal intervals with sufficiently large left
endpoint, the fine target has sublinear three-precision recovery cost
from the distance and coarse target, without advice. Its mixed planar
self-information is consequently bounded by the mixed scalar-distance
self-information with the same prescribed linear error. The real
endpoints use upward rounding, with the resulting profile deficit
paid in the cap argument. -/
theorem fs2309_lemma31 (A : Set ℕ) (x y : PlanePoint)
    (hxy : x ≠ y) (hc2 : PinnedConditionC2 A x y)
    (hc4 : PinnedConditionC4 A x y)
    (hc5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hdx : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdy : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    let J := oracleJoin A (pointOracle x)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ a →
      FS2309SelectedTeal f d D a b →
      (∃ M : ℕ, stullThreePrecisionComplexity J y (dist x y)
        ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧ (M : ℝ) ≤ ε*b) ∧
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        J y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        J (euclideanOne (dist x y)) (euclideanOne (dist x y))
        ⌈b⌉₊ ⌈a⌉₊ : ℝ) + ε*b := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let J := oracleJoin A (pointOracle x)
  have hgap := fiedlerStullC2_lt_C hd hdD hD
  let κ := (fiedlerStullC d D - fiedlerStullC2 d D)/2
  let c := fiedlerStullC d D - κ
  have hκ : 0 < κ := by dsimp only [κ]; linarith only [hgap]
  have hcgt : fiedlerStullC2 d D < c := by
    dsimp only [c,κ]
    linarith only [hgap]
  have hc : 0 < c := (fiedlerStullC2_nonneg hd hD).trans_lt hcgt
  let q := d * (2-D)
  have hq : 0 ≤ q := mul_nonneg (by linarith) (by linarith)
  have hden : 0 < 2+q := by positivity
  have hC2eq : (2+q)*fiedlerStullC2 d D = q := by
    unfold fiedlerStullC2
    change (2+q)*(q/(2+q)) = q
    exact mul_div_cancel₀ _ hden.ne'
  let μ := ((2+q)*c-q)/4
  have hμ : 0 < μ := by
    have hm := mul_lt_mul_of_pos_left hcgt hden
    dsimp only [μ]
    linarith only [hm,hC2eq]
  obtain ⟨C₀,hC₀⟩ := exists_nat_gt (2/c)
  have hC₀c : (2 : ℝ) ≤ (C₀ : ℝ)*c :=
    ((div_lt_iff₀ hc).mp hC₀).le
  obtain ⟨Rsel,hselBound⟩ := fs2309_lemma26 A y hd hdD hD hdy hDy κ hκ
  obtain ⟨G,hG,hGrowth⟩ := intervalPrecisionGrowth_le A y
  have hmono : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  have hG2 : 0 ≤ G+2 := by positivity
  obtain ⟨P,hP,hPay⟩ := fs2309_paid_recovery_transfer J x y
    (oracle_joins_right A (pointOracle x))
  change ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ a →
    FS2309SelectedTeal f d D a b →
    (∃ M : ℕ, stullThreePrecisionComplexity J y (dist x y)
      ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧ (M : ℝ) ≤ ε*b) ∧
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      J y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤
    (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
      J (euclideanOne (dist x y)) (euclideanOne (dist x y))
      ⌈b⌉₊ ⌈a⌉₊ : ℝ) + ε*b
  intro ε hε
  obtain ⟨deficit,hDeficit,N,hRecover⟩ :=
    teal_reconstruction_with_deficit A x y hxy hc2 hc4 hc5 hd hdD hD
      hdx hDx C₀ μ hμ (ε/4) (by positivity)
  obtain ⟨Nr,hNr⟩ := pinnedLemma31LogAbsorption_proved (G+2) (G+2) deficit
    hG2 hG2 hDeficit
  obtain ⟨Np,hNp⟩ := pinnedLemma31LogAbsorption_proved P P (ε/4)
    hP hP (by positivity)
  refine ⟨max (max Rsel 4) (max (q/(2*μ))
    (max (N : ℝ) (max (Nr : ℝ) (Np : ℝ)))), ?_⟩
  intro a b hRa hsel
  simp only [max_le_iff] at hRa
  obtain ⟨⟨hRsel,h4⟩,hqμ,hN,hNrA,hNpA⟩ := hRa
  have ha0 : 0 ≤ a := hsel.1
  have hab : a < b := hsel.2.1
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have h4b : 4 ≤ b := h4.trans hab.le
  have h25 := fs2309_lemma25 (continuous_rinterpolate F) hd hdD hD hsel
  obtain ⟨hhalf,hTeal,hTilt⟩ := h25
  have hca : c*b ≤ a := (hselBound a b (hRsel.trans hab.le) hsel).1
  let i := ⌈a⌉₊
  let j := ⌈b⌉₊
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hi' : (i : ℝ) < a+1 := Nat.ceil_lt_add_one ha0
  have hj' : (j : ℝ) < b+1 := Nat.ceil_lt_add_one hb0
  have hi1 : 1 ≤ i := by
    exact_mod_cast (show (1 : ℝ) ≤ (i : ℝ) by linarith only [h4,hai])
  have hij : i < j := by
    exact_mod_cast (show (i : ℝ) < (j : ℝ) by
      linarith only [hi',hhalf,h4b,hbj])
  have hj2 : (j : ℝ) ≤ 2*b := by linarith only [hj',h4b]
  have hNj : N ≤ j := by exact_mod_cast (hN.trans (hab.le.trans hbj))
  have hNrj : Nr ≤ j := by exact_mod_cast (hNrA.trans (hab.le.trans hbj))
  have hNpj : Np ≤ j := by exact_mod_cast (hNpA.trans (hab.le.trans hbj))
  have hratio : j ≤ C₀*i := by
    have h1 := mul_le_mul_of_nonneg_right hC₀c hb0
    have h2 := mul_le_mul_of_nonneg_left (hca.trans hai)
      (Nat.cast_nonneg (α := ℝ) C₀)
    exact_mod_cast (show (j : ℝ) ≤ (C₀ : ℝ)*(i : ℝ) by
      nlinarith only [h1,h2,hj2])
  have hmarginReal : q*(b-a)+4*μ*b ≤ 2*a := by
    have hm := mul_le_mul_of_nonneg_left hca hden.le
    dsimp only [μ]
    nlinarith only [hm]
  have hqbudget : q ≤ 2*μ*b := by
    have h := (div_le_iff₀ (show 0 < 2*μ by positivity)).mp
      (hqμ.trans hab.le)
    nlinarith only [h]
  have hmargin : d*(2-D)*((j : ℝ)-i)+μ*(j : ℝ) ≤ 2*(i : ℝ) := by
    change q*((j : ℝ)-i)+μ*(j : ℝ) ≤ 2*(i : ℝ)
    have hspan : (j : ℝ)-(i : ℝ) ≤ b-a+1 := by
      linarith only [hj',hai]
    have h1 := mul_le_mul_of_nonneg_left hspan hq
    have h2 := mul_le_mul_of_nonneg_left hj2 hμ.le
    nlinarith only [h1,h2,hmarginReal,hqbudget,hai]
  have hceil := fiedlerStull_ceil_profile_error F hmono G hG hGrowth
    hb0 (r := j) (show ⌈b⌉₊ ≤ j from le_rfl)
  have hlog := hNr j hNrj
  have hround : F j - f b ≤ deficit*(j : ℝ) := by
    change F j - f b ≤ (G+2)*(Real.logb 2 ((j : ℝ)+2)+1) at hceil
    rw [mul_add,mul_one] at hceil
    exact hceil.trans hlog
  obtain ⟨hbase,hbase2⟩ := rounded_teal_baselines A y hd hdD hDeficit.le
    hTeal hTilt hround
  obtain ⟨σ,M,hM,hCost⟩ :=
    hRecover i j hi1 hij hratio hNj hmargin hbase hbase2
  have hPaid := hPay i j M σ hij.le hM
  let E := (M : ℝ) + (oracleComplexity J σ : ℝ) +
    P*Real.logb 2 ((j : ℝ)+2)+P
  have hE : E ≤ ε*b := by
    have hpaylog := hNp j hNpj
    have hsize := mul_le_mul_of_nonneg_left hj2 hε.le
    change (M : ℝ) + (oracleComplexity J σ : ℝ) ≤ ε/4*(j : ℝ) at hCost
    dsimp only [E]
    linarith only [hCost,hpaylog,hsize]
  change (∃ L : ℕ, stullThreePrecisionComplexity J y (dist x y)
      j j i [] ≤ (L : ENat) ∧ (L : ℝ) ≤ E) ∧
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) J y y j i : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        J (euclideanOne (dist x y)) (euclideanOne (dist x y)) j i : ℝ) + E at hPaid
  obtain ⟨⟨L,hL,hLcost⟩,hInfo⟩ := hPaid
  refine ⟨⟨L,hL,hLcost.trans hE⟩,?_⟩
  exact hInfo.trans (add_le_add_right hE _)

end

end Kolmogorov.PointToSet
