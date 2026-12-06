/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma31Chords

/-!
# Fiedler–Stull (2309.11701), Lemma 31

On a teal interval `[a, b]` of the §4.3 partition, the three-precision term
`K^{A,x}_{b,b,a}(y | |x - y|, y)` together with the cost of the cap advice is at
most `δ b`, so `K^{A,x}_{b,a}(|x - y| | |x - y|) ≥ K^{A,x}_{b,a}(y | y) - δ b`.

The interval is described by the two conditions behind `rᵢ₊₁ = max{tᵢ, t'ᵢ}`
in (10)–(11), with the cap baseline `P = K_b(y)`:

* `K_b(y) ≤ K_s(y) + (b - s)` (teal), and
* `K_b(y) ≤ K_s(y) + (d b - (d + 1 - D) s)/D` (below the line of (10)),

for every `s ∈ [a, b]`, together with the ratio bound `b ≤ C₀ a` and the margin
`d(2 - D)(b - a) + μ b ≤ 2 a` coming from Lemma 26. The competitor bound is
`fiedlerStullLemma31Competitors` (short chords by C5, long chords by Theorem 16).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

private def tealLog (b : ℕ) : ℝ := Real.logb 2 ((b : ℝ) + 2)

private theorem tealLog_nonneg (b : ℕ) : 0 ≤ tealLog b :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) b])

/-- **Fiedler–Stull (2309.11701), Lemma 31** (via Lemma 15 = Stull's Lemma 12):
on a teal interval `[a, b]` of the §4.3 partition, the three-precision term plus
the cost of the cap advice is at most `δ b`. -/
theorem fiedlerStullLemma31 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ C₀ * a → R ≤ b →
      d * (2 - D) * ((b : ℝ) - a) + μ * b ≤ 2 * a →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y s + ((b : ℝ) - s)) →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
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
  refine ⟨max (max NL NH) (max NG (max NC NR)), ?_⟩
  intro a b ha hab hbC hR hmarg hbase hbase2
  have hB : 0 < b := by omega
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hB
  have hG' : ∀ i : ℕ, i ≤ b →
      F b - F i ≤ 2 * ((b : ℝ) - i) + CG * tealLog b + CG := by
    intro i hi
    exact hG i b hi
  have hGlog : CG * tealLog b + (CG + F 0) ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNG b (by omega)
  have hClog : CC * tealLog b + CC ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNC b (by omega)
  have hRlog : (CL + 2) * tealLog b + (CL + (CP : ℝ) + |CS| + 4) ≤
      (ε : ℝ) * (b : ℝ) := hNR b (by omega)
  have hFub : F b ≤ 3 * (b : ℝ) := by
    have hg := hG' 0 (Nat.zero_le b)
    push_cast at hg
    nlinarith only [hg, hGlog,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  let P := F b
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
    · obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hP P b hB hlarge hFub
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
      min ((η : ℝ) * (b : ℝ)) (F b)| ≤ CC * tealLog b + CC :=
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
    3 * (ε : ℝ) * (b : ℝ) + CL * tealLog b + CL
  have hbudget : 0 ≤ budget := by
    dsimp only [budget]; have := tealLog_nonneg b; positivity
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
    · change (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ F b at hmargin
      linarith only [hmargin, hκb]
  have hlength : (σ.length : ℝ) ≤ F b - (η : ℝ) * (b : ℝ) + CC * tealLog b + CC := by
    have hl : (σ.length : ℝ) ≤ max 0 (F b - (η : ℝ) * (b : ℝ)) +
        CC * tealLog b + CC := hcap.1
    simpa only [hMax] using hl
  have hlength' : (σ.length : ℝ) ≤ 4 * (b : ℝ) := by
    nlinarith only [hlength, hFub, hClog, mul_nonneg hη' hbr.le,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  have hlengthlog : Real.logb 2 ((σ.length : ℝ) + 1) ≤ 2 + tealLog b := by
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
    3 * (ε : ℝ) * (b : ℝ) + CL * tealLog b + CL at hfloor
  change F b - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) at hηl
  change (⌊budget⌋₊ : ℝ) + (oracleComplexity B σ : ℝ) ≤ δ * (b : ℝ)
  have hlogn : 0 ≤ tealLog b := tealLog_nonneg b
  nlinarith only [hfloor, hword, hcharge, hlengthlog, hlength, hClog, hηl,
    hκb, hRlog, le_abs_self CS, hlogn, hCC,
    mul_le_mul_of_nonneg_right (show 12 * (ε : ℝ) ≤ δ by linarith) hbr.le]

end

end Kolmogorov.PointToSet
