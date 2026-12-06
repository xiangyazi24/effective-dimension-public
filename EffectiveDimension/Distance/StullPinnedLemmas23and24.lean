/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedTheorem22
import EffectiveDimension.Projections.StullPinnedLemma4
import EffectiveDimension.Line.LocalizedEnumerationInformation

/-!
# Stull, pinned distances, Lemmas 23 and 24 (printed hypotheses)

Stull, "Pinned Distance Sets Using Effective Dimension" (arXiv:2207.12501v2), Section 4.
Let `x, y ∈ ℝ²`, `e = (x - y)/‖x - y‖`, `ε ∈ ℚ₊`, and integers `t < r ≤ 2t`, with `r`
sufficiently large. Assume

* (i) `K_{s,r}(e | y) ≥ s - εr/2` for all `s ≤ r - t`.

* **Lemma 23.** If also (ii) `K_{s,t}(y | y) ≥ s - t - εr` for `t ≤ s ≤ r`, then
  `K^x_{r,r,t}(y | ‖x - y‖, y) ≤ K_{r,t}(y | y) - (r - t) + 7εr`.
* **Lemma 24.** If also (ii') `K_{r,s}(y | y) ≤ r - s + εr` for `t ≤ s ≤ r`, then
  `K^x_{r,r,t}(y | ‖x - y‖, y) ≤ 7εr`.

`K^x_{r,r,t}(y | ‖x - y‖, y)` is the three-precision max–min complexity
`stullThreePrecisionComplexity (A ⊕ x) y ‖x - y‖ r r t []`: the worst case over rational
centres within `2^{-r}` of `‖x - y‖` and within `2^{-t}` of `y` of the least prefix
complexity of a rational point within `2^{-r}` of `y`. Everything is relativized to a base
oracle `A` (`A = ∅` is the print). The statements were read through a web fetch of the arXiv
PDF; minus signs were restored from context.

Route (the printed proof): a cap advice `σ` of the profile `K_s(y)` at height `ηr`, a
competitor row on the circle from the signed-chord coding and (i), the circle enumeration
Lemma 12, and finally removal of the advice at the price `K(σ) ≈ K_r(y) - ηr`. The cap
height is taken just below a baseline `P` with `P ≤ K_s(y) + (r - s)` on `[t, r]`; (ii) or
(ii') supply `P`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-! ## Competitor row at a single interval -/

/-- At a single interval `[a, b]` with `b ≤ 2a`, a slope-`τ` mixed lower bound for the radial
direction with slack `κ` gives the slope-`τ` clipped competitor row with slack `κ + O(log b)`
(`τ = 1` is Stull's print; general `τ` is Fiedler–Stull 2408.00889, proof of Lemma 21). -/
theorem pinnedDistance_localCompetitors (A : Set ℕ) (x y : PlanePoint)
    (hChord : PinnedDistanceSignedChordCoding A x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (a b : ℕ) (κ : ℝ) (η : ℚ), 0 ≤ τ → τ ≤ 1 → 0 ≤ η →
      a ≤ b → b ≤ 2 * a →
      (∀ u : ℕ, u ≤ b - a → τ * (u : ℝ) - κ ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedRadialDirection x y) y u b : ℝ)) →
      let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
      ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
        ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (pinnedDistancePrecisionProfile A y s) ((η : ℝ) * (b : ℝ)) +
            τ * ((b : ℝ) + Real.logb 2 (dist w y)) -
              (κ + C * Real.logb 2 ((b : ℝ) + 2) + C) ≤
          (advisedPrecisionComplexityNat 2 A w b σ : ℝ) := by
  obtain ⟨C₀, hC₀, h0⟩ := hChord
  obtain ⟨C₁, hC₁, h1⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨C₂, hC₂, h2⟩ := advisedCap_condition_preservation_uniform 2 2
    (by decide) (by decide) A y
  refine ⟨C₀ + C₁ + C₂ + 1, by positivity, ?_⟩
  intro τ a b κ η hτ hτ1 hη hab hba hI σ₀ w hwy hnear hcircle hdeep
  let F := pinnedDistancePrecisionProfile A y
  let dep := -Real.logb 2 (dist w y)
  let s := ⌈dep⌉₊
  obtain ⟨has, hsb, hceil, hround, hd₀, hd₁⟩ :=
    interval_roundChordDepth a b (dist w y) (dist_pos.mpr hwy) hnear hdeep
  change a ≤ s at has
  change s ≤ b at hsb
  change (s : ℝ) ≤ -Real.logb 2 (dist w y) + 1 at hround
  have hus : b - s ≤ s := by omega
  have hua : b - s ≤ b - a := by omega
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
  let L := Real.logb 2 ((b : ℝ) + 2)
  have hL : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])
  let Y := (advisedPrecisionComplexityNat 2 A y s σ : ℝ)
  let E := (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
    A (pinnedRadialDirection x y) y (b - s) b σ : ℝ)
  let E₀ := (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
    A (pinnedRadialDirection x y) y (b - s) b : ℝ)
  let K := (advisedPrecisionComplexityNat 2 A w b σ : ℝ)
  have hz : Y + E ≤ K + C₀ * L + C₀ := h0 w b s σ hwy hcircle hsb hus hd₀ hd₁
  have hY' : |Y - min ((η : ℝ) * (b : ℝ)) (F s)| ≤ C₁ * L + C₁ :=
    (h1 (η : ℝ) hη' b).2 s hsb
  have hY : min (F s) ((η : ℝ) * (b : ℝ)) ≤ Y + C₁ * L + C₁ := by
    rw [min_comm]
    linarith only [(abs_le.mp hY').1]
  have hE : E₀ ≤ E + C₂ * L + C₂ := h2 (η : ℝ) hη' _ (b - s) b
  have hsub : ((b - s : ℕ) : ℝ) = (b : ℝ) - (s : ℝ) := Nat.cast_sub hsb
  have hM : τ * ((b : ℝ) - (s : ℝ)) - κ ≤ E₀ := by
    rw [← hsub]
    exact hI (b - s) hua
  have hτu : τ * ((b : ℝ) + Real.logb 2 (dist w y)) ≤ τ * ((b : ℝ) - (s : ℝ)) + 1 := by
    have h := mul_le_mul_of_nonneg_left
      (show (b : ℝ) + Real.logb 2 (dist w y) ≤ ((b : ℝ) - (s : ℝ)) + 1 by
        linarith only [hround]) hτ
    have e : τ * (((b : ℝ) - (s : ℝ)) + 1) = τ * ((b : ℝ) - (s : ℝ)) + τ := by ring
    linarith only [h, hτ1, e]
  refine ⟨s, has, hsb, hceil, ?_⟩
  change min (F s) ((η : ℝ) * (b : ℝ)) + τ * ((b : ℝ) + Real.logb 2 (dist w y)) -
      (κ + (C₀ + C₁ + C₂ + 1) * L + (C₀ + C₁ + C₂ + 1)) ≤ K
  have hexp : (C₀ + C₁ + C₂ + 1) * L = C₀ * L + C₁ * L + C₂ * L + L := by ring
  linarith only [hz, hY, hE, hM, hτu, hL, hexp]

/-! ## Paid reconstruction from a baseline -/

/-- The cap-advice reconstruction with an arbitrary baseline `P` below
`K_s(y) + τ (b - s)` on `[a, b]`, `τ ∈ (0,1]`: the three-precision complexity with the cap
advice, plus the complexity of the advice, is at most `K_b(y) - P + 7εb/τ + O(log b)/τ`.
The slope-`τ` competitor row for this one interval is a hypothesis. -/
theorem pinnedDistance_baseline_reconstruction (A : Set ℕ) (x y : PlanePoint) :
    ∀ ε : ℚ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (τ : ℝ) (a b : ℕ) (P : ℝ),
      0 < τ → τ ≤ 1 → a < b → N ≤ b →
      (∀ s : ℕ, a ≤ s → s ≤ b →
        P ≤ pinnedDistancePrecisionProfile A y s + τ * ((b : ℝ) - s)) →
      (∀ η : ℚ, 0 ≤ η →
        let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
        ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
          dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
          ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
            min (pinnedDistancePrecisionProfile A y s) ((η : ℝ) * (b : ℝ)) +
              τ * ((b : ℝ) + Real.logb 2 (dist w y)) - (ε : ℝ) * (b : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A w b σ : ℝ)) →
      ∃ (σ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) b b a σ ≤
          (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) σ : ℝ) ≤
          pinnedDistancePrecisionProfile A y b - P + 7 * (ε : ℝ) * (b : ℝ) / τ +
            (C * Real.logb 2 ((b : ℝ) + 2) + C) / τ := by
  intro ε hε
  let F := pinnedDistancePrecisionProfile A y
  let B := oracleJoin A (pointOracle x)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨CC, hCC, hC⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨CL, hCL, hL⟩ := stull_pinnedLemma12_slope A x
  obtain ⟨CS, hS⟩ := oracleComplexity_le_length_add_log B
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨CP₀, hP⟩ := interval_cap_parameter ε hε
  let Czero := oracleComplexity ∅ (stullParameterWord ε (0 : ℚ))
  let CP := max CP₀ Czero
  obtain ⟨NL, hNL⟩ := hL ε hε
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  obtain ⟨NG, hNG⟩ := pinnedLemma31LogAbsorption_proved (CG + CC) (CG + F 0 + CC + 1) 1
    (by positivity) (by positivity) one_pos
  obtain ⟨NC, hNC⟩ := pinnedLemma31LogAbsorption_proved CC CC ((ε : ℝ) / 2)
    hCC hCC (by positivity)
  let Cfin : ℝ := CL + CC + 2 + (CP : ℝ) + 4 + |CS|
  refine ⟨Cfin, by positivity, max NL (max NG NC), ?_⟩
  intro τ a b P hτ hτ1 hab hN hbase hcomp
  have hNLb : NL ≤ b := le_trans (le_max_left _ _) hN
  have hNGb : NG ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNCb : NC ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hB : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hB
  let L := Real.logb 2 ((b : ℝ) + 2)
  have hL0 : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hGlog : (CG + CC) * L + (CG + F 0 + CC + 1) ≤ 1 * (b : ℝ) := hNG b hNGb
  have hClog : CC * L + CC ≤ (ε : ℝ) / 2 * (b : ℝ) := hNC b hNCb
  have hg := hG 0 b (Nat.zero_le b)
  change F b - F 0 ≤ 2 * ((b : ℝ) - ((0 : ℕ) : ℝ)) + CG * L + CG at hg
  push_cast at hg
  have hFb0 : 0 ≤ F b := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  have hFub : F b ≤ 3 * (b : ℝ) := by nlinarith only [hg, hGlog, hL0, hCC]
  have hPb : P ≤ F b := by
    have h := hbase b hab.le le_rfl
    simpa using h
  have hparam : ∃ η : ℚ, 0 ≤ η ∧
      P - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) ∧
      (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) ∧
      oracleComplexity ∅ (stullParameterWord ε η) ≤ CP := by
    by_cases hlarge : 4 * (ε : ℝ) * (b : ℝ) ≤ P
    · obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hP P b hB hlarge (hPb.trans hFub)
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
      min ((η : ℝ) * (b : ℝ)) (F b)| ≤ CC * L + CC := hcap.2 b le_rfl
    nlinarith only [hf, hu, hClog, min_le_left ((η : ℝ) * (b : ℝ)) (F b)]
  have hcompη := hcomp η hη
  have hsep : StullCircleSeparationSlope A x y b a τ ε η σ := by
    rcases hηu with hzero | hmargin
    · subst η
      intro w hwy hnear hwcircle hdeep
      obtain ⟨s, _, _, _, hs⟩ := hcompη w hwy hnear hwcircle hdeep
      have hFs : 0 ≤ F s := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      change 0 ≤ pinnedDistancePrecisionProfile A y s at hFs
      simp only [Rat.cast_zero, zero_mul, min_eq_right hFs, zero_add] at hs ⊢
      exact (min_le_right _ _).trans (by simpa only [σ, Rat.cast_zero] using hs)
    · apply stullCircleSeparation_of_capped_profile_slope A x y a b τ hτ.le ε η σ F P hbase
      · linarith only [hmargin, hκb]
      · exact hcompη
  have hword : (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) ≤ CP := by
    exact_mod_cast hηcost
  let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) / τ + (CL * L + CL) / τ
  have hbudget : 0 ≤ budget := by dsimp only [budget]; positivity
  have hfirst : stullThreePrecisionComplexity B y (dist x y) b b a σ ≤
      (⌊budget⌋₊ : ENat) := (hNL τ y η σ b a hτ hτ1 hη hNLb hab hcap' hsep).1
  have hMax : max 0 (F b - (η : ℝ) * (b : ℝ)) = F b - (η : ℝ) * (b : ℝ) := by
    apply max_eq_right
    rcases hηu with hzero | hmargin
    · subst η
      simpa using hFb0
    · linarith only [hPb, hmargin, hκb]
  have hlength : (σ.length : ℝ) ≤ F b - (η : ℝ) * (b : ℝ) + CC * L + CC := by
    have hl : (σ.length : ℝ) ≤ max 0 (F b - (η : ℝ) * (b : ℝ)) + CC * L + CC := hcap.1
    simpa only [hMax] using hl
  have hlength' : (σ.length : ℝ) + 1 ≤ 4 * ((b : ℝ) + 2) := by
    have hηb : 0 ≤ (η : ℝ) * (b : ℝ) := mul_nonneg hη' hbr.le
    nlinarith only [hlength, hFub, hGlog, hηb, hL0, hCG, hF₀]
  have hlengthlog : Real.logb 2 ((σ.length : ℝ) + 1) ≤ 2 + L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (σ.length : ℝ) + 1 by positivity) hlength'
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
  change (⌊budget⌋₊ : ℝ) + (oracleComplexity B σ : ℝ) ≤
    F b - P + 7 * (ε : ℝ) * (b : ℝ) / τ + (Cfin * L + Cfin) / τ
  let Rr : ℝ := CC + 2 + (CP : ℝ) + 4 + |CS|
  have hCP0 : (0 : ℝ) ≤ CP := Nat.cast_nonneg _
  have hRr0 : 0 ≤ Rr := by dsimp only [Rr]; positivity
  have hRrL : 0 ≤ Rr * L + Rr := by positivity
  have hdiv1 : Rr * L + Rr ≤ (Rr * L + Rr) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hRrL hτ1)
  have h4 : 0 ≤ 4 * (ε : ℝ) * (b : ℝ) := by positivity
  have hdiv2 : 4 * (ε : ℝ) * (b : ℝ) ≤ 4 * (ε : ℝ) * (b : ℝ) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right h4 hτ1)
  have hsplit : 7 * (ε : ℝ) * (b : ℝ) / τ =
      3 * (ε : ℝ) * (b : ℝ) / τ + 4 * (ε : ℝ) * (b : ℝ) / τ := by ring
  have hsplit2 : (Cfin * L + Cfin) / τ = (CL * L + CL) / τ + (Rr * L + Rr) / τ := by
    rw [← add_div]; congr 1; dsimp only [Cfin, Rr]; ring
  have hextra : 0 ≤ ((CP : ℝ) + 4 + |CS|) * L := mul_nonneg (by positivity) hL0
  have hRrexp : Rr * L = (CC + 2) * L + ((CP : ℝ) + 4 + |CS|) * L := by dsimp only [Rr]; ring
  dsimp only [budget] at hfloor
  linarith only [hfloor, hword, hcharge, hlengthlog, hlength, hηl, hdiv1, hdiv2, hsplit,
    hsplit2, hextra, hRrexp, le_abs_self CS, hL0]

/-! ## Removing finite advice from the three-precision complexity -/

/-- Removing the advice word from the condition costs its complexity. -/
theorem stullThreePrecisionComplexity_remove_advice (B : Set ℕ) :
    ∃ c : ℕ, ∀ (y : PlanePoint) (d : ℝ) (r s t : ℕ) (σ : BitString) (M : ℕ),
      stullThreePrecisionComplexity B y d r s t σ ≤ (M : ENat) →
      stullThreePrecisionComplexity B y d r s t [] ≤
        ((M + oracleComplexity B σ + c : ℕ) : ENat) := by
  obtain ⟨cRem, hRem⟩ := oracle_conditional_remove_short_info B
  obtain ⟨cMap, hMap⟩ := oracle_condition_map_le B decodeFirst decodeFirst_computable
  refine ⟨cRem + cMap, ?_⟩
  intro y d r s t σ M h
  unfold stullThreePrecisionComplexity at h ⊢
  refine iSup_le (fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_)
  have hjk := (le_iSup_of_le j (le_iSup_of_le hj (le_iSup_of_le k (le_iSup_of_le hk le_rfl
    (f := fun _ => ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation 2).ι i) y <
        dyadicRadius r),
      (oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i))
        (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
          (natBits (euclideanCanonicalIndex 2 j))) σ) : ENat)))))).trans h
  obtain ⟨i, hi, hiK⟩ : ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) y < dyadicRadius r ∧
      oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i))
        (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
          (natBits (euclideanCanonicalIndex 2 j))) σ) ≤ M := by
    by_contra hno
    push Not at hno
    have hge : ((M + 1 : ℕ) : ENat) ≤ ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation 2).ι i) y <
        dyadicRadius r),
      (oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i))
        (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
          (natBits (euclideanCanonicalIndex 2 j))) σ) : ENat) := by
      refine le_iInf (fun i => le_iInf fun hi => ?_)
      exact ENat.natCast_le_natCast.mpr (hno i hi)
    have := hge.trans hjk
    have := ENat.natCast_le_natCast.mp this
    omega
  refine iInf_le_of_le i (iInf_le_of_le hi ?_)
  apply ENat.natCast_le_natCast.mpr
  let c := pairCode (natBits (euclideanCanonicalIndex 1 k)) (natBits (euclideanCanonicalIndex 2 j))
  have h1 := hMap (natBits (euclideanCanonicalIndex 2 i)) (pairCode c [])
  rw [decodeFirst_pairCode] at h1
  have h2 := hRem (natBits (euclideanCanonicalIndex 2 i)) c σ
  change oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i)) (pairCode c []) ≤
    M + oracleComplexity B σ + (cRem + cMap)
  change oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i)) (pairCode c σ) ≤ M
    at hiK
  omega

/-! ## Lemmas 23 and 24 -/

/-- Shared core: under the slope-`τ` hypothesis (i), any baseline `P` below
`K_s(y) + τ (r - s)` gives the advice-free three-precision bound
`K_r(y) - P + (21/4)εr/τ + O(log r)/τ`. -/
private theorem lemma23_core (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    ∀ ε : ℚ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ (τ : ℝ) (t r : ℕ) (P : ℝ),
      0 < τ → τ ≤ 1 → t < r → r ≤ 2 * t → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → τ * (s : ℝ) - (ε : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        P ≤ pinnedDistancePrecisionProfile A y s + τ * ((r : ℝ) - s)) →
      ∃ M : ℕ, stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          r r t [] ≤ (M : ENat) ∧
        (M : ℝ) ≤ pinnedDistancePrecisionProfile A y r - P + 21 / 4 * (ε : ℝ) * r / τ +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / τ := by
  intro ε hε
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨Ccomp, hCcomp, hComp⟩ :=
    pinnedDistance_localCompetitors A x y (pinnedDistanceSignedChordCoding_of_distinct A x y hxy)
  obtain ⟨D, hD, hneg⟩ := conditionalPrecisionComplexityNat_neg_le A
  let ε' : ℚ := 3 * ε / 4
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨Crec, hCrec, N, hRec⟩ := pinnedDistance_baseline_reconstruction A x y ε' hε'
  obtain ⟨cR, hcR⟩ := stullThreePrecisionComplexity_remove_advice (oracleJoin A (pointOracle x))
  obtain ⟨R1, hR1⟩ := eventually_logarithmic_precision_bound (D + Ccomp) ((ε : ℝ) / 4) (by positivity)
  refine ⟨Crec + cR, by positivity, max N R1, ?_⟩
  intro τ t r P hτ hτ1 htr hrt hR hI hbase
  have hNr : N ≤ r := le_trans (le_max_left _ _) hR
  have hlog := hR1 r (le_trans (le_max_right _ _) hR)
  have hε'r : ((ε' : ℚ) : ℝ) = 3 * (ε : ℝ) / 4 := by dsimp [ε']; push_cast; ring
  -- (i) for the radial direction
  have hI' : ∀ u : ℕ, u ≤ r - t → τ * (u : ℝ) - ((ε : ℝ) * r / 2 +
      D * Real.logb 2 ((r : ℝ) + 2) + D) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y u r : ℝ) := by
    intro u hu
    have h1 := hI u hu
    have h2 := hneg (pinnedRadialDirection x y) y u r
    have hmono : Real.logb 2 ((u : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by have : (u : ℝ) ≤ r := by exact_mod_cast le_trans hu (Nat.sub_le r t)
            linarith)
    simp only [pinnedOppositeRadialDirection] at h1
    nlinarith
  have hcomp : ∀ η : ℚ, 0 ≤ η →
      let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
      ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius t →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (r : ℝ) →
        ∃ s : ℕ, t ≤ s ∧ s ≤ r ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (pinnedDistancePrecisionProfile A y s) ((η : ℝ) * (r : ℝ)) +
            τ * ((r : ℝ) + Real.logb 2 (dist w y)) - ((ε' : ℚ) : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A w r σ : ℝ) := by
    intro η hη σ w hwy hnear hcircle hdeep
    obtain ⟨s, hts, hsr, hround, hs⟩ :=
      hComp τ t r _ η hτ.le hτ1 hη htr.le hrt hI' w hwy hnear hcircle hdeep
    refine ⟨s, hts, hsr, hround, ?_⟩
    rw [hε'r]
    nlinarith
  obtain ⟨σ, M, hthree, hM⟩ := hRec τ t r P hτ hτ1 htr hNr hbase hcomp
  refine ⟨M + oracleComplexity (oracleJoin A (pointOracle x)) σ + cR,
    hcR y (dist x y) r r t σ M hthree, ?_⟩
  push_cast
  rw [hε'r] at hM
  have hcR0 : (0 : ℝ) ≤ cR := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcRL : 0 ≤ (cR : ℝ) * Real.logb 2 ((r : ℝ) + 2) + cR := by positivity
  have hdiv : (cR : ℝ) * Real.logb 2 ((r : ℝ) + 2) + cR ≤
      ((cR : ℝ) * Real.logb 2 ((r : ℝ) + 2) + cR) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hcRL hτ1)
  have hsplit : ((Crec + cR) * Real.logb 2 ((r : ℝ) + 2) + (Crec + cR)) / τ =
      (Crec * Real.logb 2 ((r : ℝ) + 2) + Crec) / τ +
        ((cR : ℝ) * Real.logb 2 ((r : ℝ) + 2) + cR) / τ := by
    rw [← add_div]; congr 1; ring
  have hseven : 7 * (3 * (ε : ℝ) / 4) * (r : ℝ) / τ = 21 / 4 * (ε : ℝ) * r / τ := by ring
  have hcRL' : 0 ≤ (cR : ℝ) * Real.logb 2 ((r : ℝ) + 2) := by positivity
  linarith only [hM, hdiv, hsplit, hseven, hcRL']

/-- Slope-`τ` yellow interval for distances: Fiedler–Stull (2408.00889), Lemma 21(1), in the
conditional form of Stull's Lemma 23 (`τ = 1`). -/
theorem stull_pinned_lemma23_slope (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ (τ : ℝ) (t r : ℕ), 0 < τ → τ ≤ 1 →
      t < r → r ≤ 2 * t → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → τ * (s : ℝ) - (ε : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r → τ * ((s : ℝ) - t) - (ε : ℝ) * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y s t : ℝ)) →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
        (⌊(conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r t : ℝ) -
          τ * ((r : ℝ) - t) + 7 * (ε : ℝ) * r / τ⌋₊ : ENat) := by
  intro ε hε
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨C, hC, R₀, hcore⟩ := lemma23_core A x y hxy ε hε
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨cU, hcU, hU⟩ :=
    precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨R1, hR1⟩ := eventually_logarithmic_precision_bound (C + cU + |cL|)
    ((ε : ℝ) * 3 / 4) (by positivity)
  refine ⟨max R₀ R1, ?_⟩
  intro τ t r hτ hτ1 htr hrt hR hI hII
  have hlog := hR1 r (le_trans (le_max_right _ _) hR)
  let F := pinnedDistancePrecisionProfile A y
  let Lr := Real.logb 2 ((r : ℝ) + 2)
  have hL0 : 0 ≤ Lr :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  let P : ℝ := F t + τ * ((r : ℝ) - t) - (ε : ℝ) * r - cU * Lr - cU
  have hbase : ∀ s : ℕ, t ≤ s → s ≤ r → P ≤ F s + τ * ((r : ℝ) - s) := by
    intro s hts hsr
    have h1 := hII s hts hsr
    have h2 := hU s t hts
    have hmono : Real.logb 2 ((s : ℝ) + 2) ≤ Lr :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by have : (s : ℝ) ≤ r := by exact_mod_cast hsr
            linarith)
    have hm := mul_le_mul_of_nonneg_left hmono hcU
    dsimp only [P, F, pinnedDistancePrecisionProfile]
    linarith
  obtain ⟨M, hthree, hM⟩ :=
    hcore τ t r P hτ hτ1 htr hrt (le_trans (le_max_left _ _) hR) hI hbase
  have hchain := hL y r t
  refine hthree.trans (ENat.natCast_le_natCast.mpr (Nat.le_floor ?_))
  change (M : ℝ) ≤ F r - P + 21 / 4 * (ε : ℝ) * r / τ + (C * Lr + C) / τ at hM
  dsimp only [P] at hM
  change F r ≤ F t + _ + cL at hchain
  have hcabs : cL ≤ |cL| := le_abs_self cL
  change (C + cU + |cL|) * Lr + (C + cU + |cL|) ≤ (ε : ℝ) * 3 / 4 * r at hlog
  have hX0 : 0 ≤ cU * Lr + cU + |cL| := by positivity
  have hX : cU * Lr + cU + |cL| ≤ (cU * Lr + cU + |cL|) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hX0 hτ1)
  have hεr0 : 0 ≤ (ε : ℝ) * r := by positivity
  have hεr : (ε : ℝ) * r ≤ (ε : ℝ) * r / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hεr0 hτ1)
  have hQ : (C * Lr + C) / τ + (cU * Lr + cU + |cL|) / τ ≤ (ε : ℝ) * 3 / 4 * r / τ := by
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hτ).mpr
    have : 0 ≤ |cL| * Lr := mul_nonneg (abs_nonneg _) hL0
    nlinarith only [hlog, this]
  have hsplit : 7 * (ε : ℝ) * r / τ =
      21 / 4 * (ε : ℝ) * r / τ + (ε : ℝ) * r / τ + (ε : ℝ) * 3 / 4 * r / τ := by ring
  linarith only [hM, hchain, hcabs, hX, hεr, hQ, hsplit]

/-- Slope-`τ` teal interval for distances: Fiedler–Stull (2408.00889), Lemma 21(2), in the
conditional form of Stull's Lemma 24 (`τ = 1`). -/
theorem stull_pinned_lemma24_slope (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ (τ : ℝ) (t r : ℕ), 0 < τ → τ ≤ 1 →
      t < r → r ≤ 2 * t → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → τ * (s : ℝ) - (ε : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r s : ℝ) ≤
          τ * ((r : ℝ) - s) + (ε : ℝ) * r) →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
        (⌊7 * (ε : ℝ) * r / τ⌋₊ : ENat) := by
  intro ε hε
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨C, hC, R₀, hcore⟩ := lemma23_core A x y hxy ε hε
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨R1, hR1⟩ := eventually_logarithmic_precision_bound (C + |cL|)
    ((ε : ℝ) * 3 / 4) (by positivity)
  refine ⟨max R₀ R1, ?_⟩
  intro τ t r hτ hτ1 htr hrt hR hI hII
  have hlog := hR1 r (le_trans (le_max_right _ _) hR)
  let F := pinnedDistancePrecisionProfile A y
  let Lr := Real.logb 2 ((r : ℝ) + 2)
  have hL0 : 0 ≤ Lr :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcabs : cL ≤ |cL| := le_abs_self cL
  let P : ℝ := F r - (ε : ℝ) * r - |cL|
  have hbase : ∀ s : ℕ, t ≤ s → s ≤ r → P ≤ F s + τ * ((r : ℝ) - s) := by
    intro s hts hsr
    have h1 := hII s hts hsr
    have h2 := hL y r s
    dsimp only [P, F, pinnedDistancePrecisionProfile]
    linarith
  obtain ⟨M, hthree, hM⟩ :=
    hcore τ t r P hτ hτ1 htr hrt (le_trans (le_max_left _ _) hR) hI hbase
  refine hthree.trans (ENat.natCast_le_natCast.mpr (Nat.le_floor ?_))
  change (M : ℝ) ≤ F r - P + 21 / 4 * (ε : ℝ) * r / τ + (C * Lr + C) / τ at hM
  dsimp only [P] at hM
  change (C + |cL|) * Lr + (C + |cL|) ≤ (ε : ℝ) * 3 / 4 * r at hlog
  have hX0 : 0 ≤ (ε : ℝ) * r + |cL| := by positivity
  have hX : (ε : ℝ) * r + |cL| ≤ ((ε : ℝ) * r + |cL|) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hX0 hτ1)
  have hQ : (C * Lr + C) / τ + ((ε : ℝ) * r + |cL|) / τ ≤
      ((ε : ℝ) * 3 / 4 * r + (ε : ℝ) * r) / τ := by
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hτ).mpr
    have : 0 ≤ |cL| * Lr := mul_nonneg (abs_nonneg _) hL0
    nlinarith only [hlog, this]
  have hsplit : 7 * (ε : ℝ) * r / τ =
      21 / 4 * (ε : ℝ) * r / τ + ((ε : ℝ) * 3 / 4 * r + (ε : ℝ) * r) / τ := by ring
  linarith only [hM, hX, hQ, hsplit]

/-- **Stull (2022), Lemma 23** (yellow intervals for distances, printed hypotheses). -/
theorem stull_pinned_lemma23 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ t r : ℕ, t < r → r ≤ 2 * t → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → (s : ℝ) - (ε : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r → (s : ℝ) - t - (ε : ℝ) * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y s t : ℝ)) →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
        (⌊(conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r t : ℝ) -
          ((r : ℝ) - t) + 7 * (ε : ℝ) * r⌋₊ : ENat) := by
  intro ε hε
  obtain ⟨R, hR⟩ := stull_pinned_lemma23_slope A x y hxy ε hε
  refine ⟨R, fun t r htr hrt hRr hI hII => ?_⟩
  have h := hR 1 t r one_pos le_rfl htr hrt hRr
    (fun s hs => by simpa only [one_mul] using hI s hs)
    (fun s h1 h2 => by simpa only [one_mul, sub_eq_add_neg, add_assoc] using hII s h1 h2)
  simpa only [one_mul, div_one] using h

/-- **Stull (2022), Lemma 24** (teal intervals for distances, printed hypotheses). The print
writes `<`; its proof ends with `≤`. -/
theorem stull_pinned_lemma24 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ t r : ℕ, t < r → r ≤ 2 * t → R ≤ r →
      (∀ s : ℕ, s ≤ r - t → (s : ℝ) - (ε : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ)) →
      (∀ s : ℕ, t ≤ s → s ≤ r →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r s : ℝ) ≤
          (r : ℝ) - s + (ε : ℝ) * r) →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
        (⌊7 * (ε : ℝ) * r⌋₊ : ENat) := by
  intro ε hε
  obtain ⟨R, hR⟩ := stull_pinned_lemma24_slope A x y hxy ε hε
  refine ⟨R, fun t r htr hrt hRr hI hII => ?_⟩
  have h := hR 1 t r one_pos le_rfl htr hrt hRr
    (fun s hs => by simpa only [one_mul] using hI s hs)
    (fun s h1 h2 => by simpa only [one_mul] using hII s h1 h2)
  simpa only [div_one] using h

/-! ## Corollary 25 -/

/-- At equal output and spatial-condition precision the three-precision complexity is
bounded: the condition centre itself is an admissible output. -/
theorem stullThreePrecisionComplexity_diagonal_bounded (B : Set ℕ) :
    ∃ c : ℕ, ∀ (y : PlanePoint) (d : ℝ) (r s : ℕ),
      stullThreePrecisionComplexity B y d r s r [] ≤ (c : ENat) := by
  obtain ⟨C, hC, hself⟩ := oraclePrefixComplexityNat_self_bound B
  have hf : Computable (fun z : BitString => decodeSecond (decodeFirst z)) :=
    decodeSecond_computable.comp decodeFirst_computable
  obtain ⟨cMap, hMap⟩ := oracle_condition_map_le B _ hf
  refine ⟨⌈C⌉₊ + cMap, ?_⟩
  intro y d r s
  unfold stullThreePrecisionComplexity
  refine iSup_le (fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_)
  refine iInf_le_of_le j (iInf_le_of_le hj ?_)
  apply ENat.natCast_le_natCast.mpr
  have h1 := hMap (natBits (euclideanCanonicalIndex 2 j))
    (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
      (natBits (euclideanCanonicalIndex 2 j))) [])
  simp only [decodeFirst_pairCode, decodeSecond_pairCode] at h1
  have h2 := hself (natBits (euclideanCanonicalIndex 2 j))
  have h3 : oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 j))
      (natBits (euclideanCanonicalIndex 2 j)) ≤ ⌈C⌉₊ := by
    have := h2.trans (Nat.le_ceil C)
    exact_mod_cast this
  omega

/-- **Stull (2022), Corollary 25** (printed hypotheses D1–D3, relativized to `A`). With
`f(s) = K_s(y)`, for every positive rational `ε` and all large `r`, whenever `t ≤ r ≤ 2t`:
a yellow `[t, r]` gives `K^x_{r,r,t}(y | ‖x - y‖, y) ≤ K_{r,t}(y | y) - (r - t) + εr`, and
a teal `[t, r]` gives `K^x_{r,r,t}(y | ‖x - y‖, y) ≤ εr`. Only `x ≠ y` and D3 are used,
as in the printed proof (D3 enters through Lemmas 23 and 24). -/
theorem stull_pinned_corollary25_of_D3 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hD3 : PinnedDistanceD3 A x y) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ t r : ℕ, t ≤ r → r ≤ 2 * t → R ≤ r →
      (PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
          (⌊(conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r t : ℝ) -
            ((r : ℝ) - t) + (ε : ℝ) * r⌋₊ : ENat)) ∧
      (PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
          (⌊(ε : ℝ) * r⌋₊ : ENat)) := by
  intro ε hε
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  let ε₇ : ℚ := ε / 7
  have hε₇ : 0 < ε₇ := by dsimp [ε₇]; positivity
  have hε₇r : ((ε₇ : ℚ) : ℝ) = (ε : ℝ) / 7 := by dsimp [ε₇]; push_cast; ring
  have hunit : ‖pinnedOppositeRadialDirection x y‖ = 1 := by
    simp only [pinnedOppositeRadialDirection, norm_neg]
    exact pinnedRadialDirection_unit x y hxy
  obtain ⟨Rm, hmix⟩ := pinnedConditionC5_mixed_lower hunit hD3 ((ε : ℝ) / 14) (by positivity)
  obtain ⟨R23, h23⟩ := stull_pinned_lemma23 A x y hxy ε₇ hε₇
  obtain ⟨R24, h24⟩ := stull_pinned_lemma24 A x y hxy ε₇ hε₇
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨cU, hcU, hU⟩ :=
    precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨c0, hc0⟩ :=
    stullThreePrecisionComplexity_diagonal_bounded (oracleJoin A (pointOracle x))
  obtain ⟨Rl, hRl⟩ := eventually_logarithmic_precision_bound (cU + |cL| + c0)
    ((ε : ℝ) / 7) (by positivity)
  refine ⟨max (max Rm Rl) (max R23 R24), ?_⟩
  intro t r htr hrt hR
  have hRm : Rm ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRl' : Rl ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR23 : R23 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR24 : R24 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hlog := hRl r hRl'
  let Lr := Real.logb 2 ((r : ℝ) + 2)
  have hL0 : 0 ≤ Lr :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change (cU + |cL| + (c0 : ℝ)) * Lr + (cU + |cL| + c0) ≤ (ε : ℝ) / 7 * r at hlog
  have hexp : (cU + |cL| + (c0 : ℝ)) * Lr = cU * Lr + |cL| * Lr + c0 * Lr := by ring
  have hp1 : 0 ≤ |cL| * Lr := mul_nonneg (abs_nonneg _) hL0
  have hp2 : 0 ≤ (c0 : ℝ) * Lr := mul_nonneg (Nat.cast_nonneg _) hL0
  have hp3 : 0 ≤ cU * Lr := mul_nonneg hcU hL0
  have hcabs : cL ≤ |cL| := le_abs_self cL
  have hcabs0 : 0 ≤ |cL| := abs_nonneg cL
  have hc00 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
  have hc0r : (c0 : ℝ) ≤ (ε : ℝ) * r := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  rcases Nat.eq_or_lt_of_le htr with heq | hlt
  · -- t = r: the condition centre is an admissible output.
    subst heq
    have hbound := hc0 y (dist x y) t t
    have hc0floor : c0 ≤ ⌊(ε : ℝ) * t⌋₊ := Nat.le_floor hc0r
    refine ⟨fun _ => hbound.trans (ENat.natCast_le_natCast.mpr (hc0floor.trans ?_)),
      fun _ => hbound.trans (ENat.natCast_le_natCast.mpr hc0floor)⟩
    apply Nat.floor_le_floor
    have : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A y y t t : ℝ) := Nat.cast_nonneg _
    linarith
  · have hI : ∀ s : ℕ, s ≤ r - t → (s : ℝ) - ((ε₇ : ℚ) : ℝ) * r / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ) := by
      intro s hs
      have := hmix s r (le_trans hs (Nat.sub_le r t)) hRm
      rw [hε₇r]
      linarith
    refine ⟨fun hY => ?_, fun hT => ?_⟩
    · have hII : ∀ s : ℕ, t ≤ s → s ≤ r → (s : ℝ) - t - ((ε₇ : ℚ) : ℝ) * r ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y s t : ℝ) := by
        intro s hts hsr
        have hy := hY.2 s hts hsr
        have hc := hL y s t
        simp only [pinnedDistancePrecisionProfile] at hy
        rw [hε₇r]
        linarith
      have h := h23 t r hlt hrt hR23 hI hII
      rw [hε₇r] at h
      have h7 : 7 * ((ε : ℝ) / 7) * r = (ε : ℝ) * r := by ring
      rw [h7] at h
      exact h
    · have hII : ∀ s : ℕ, t ≤ s → s ≤ r →
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r s : ℝ) ≤
            (r : ℝ) - s + ((ε₇ : ℚ) : ℝ) * r := by
        intro s hts hsr
        have ht := hT.2 s hts hsr
        have hu := hU r s hsr
        simp only [pinnedDistancePrecisionProfile] at ht
        change _ + _ ≤ _ + cU * Lr + cU at hu
        rw [hε₇r]
        linarith
      have h := h24 t r hlt hrt hR24 hI hII
      rw [hε₇r] at h
      have h7 : 7 * ((ε : ℝ) / 7) * r = (ε : ℝ) * r := by ring
      rw [h7] at h
      exact h

/-- **Stull (2022), Corollary 25** with the printed hypotheses D1–D3. D1 and D2 are
carried but unused. -/
theorem stull_pinned_corollary25 (A : Set ℕ) (x y : PlanePoint) (C : ℕ)
    (h : PinnedDistanceTheorem22Hypotheses A x y C) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ t r : ℕ, t ≤ r → r ≤ 2 * t → R ≤ r →
      (PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
          (⌊(conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r t : ℝ) -
            ((r : ℝ) - t) + (ε : ℝ) * r⌋₊ : ENat)) ∧
      (PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
          (⌊(ε : ℝ) * r⌋₊ : ENat)) :=
  stull_pinned_corollary25_of_D3 A x y h.1 h.2.2.2

end

end Kolmogorov.PointToSet
