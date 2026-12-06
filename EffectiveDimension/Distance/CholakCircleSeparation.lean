/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakLongChord

/-!
# Separation on the capped circle

Cholak et al., arXiv:2509.05211v2, §6, Theorem 11. In the shallow branch,
the coarse threshold for the endpoint pays half the complexity of the
competitor. In the deep branch the direction condition pays the remaining
fractional slope up to the chord depth.
-/

namespace Kolmogorov.PointToSet.Cholak

open scoped ENNReal

/-- The separation premise of Lemma 9, from the moving-direction
projection estimate and the coarse precision in (35). -/
theorem cholak_separation_of_projection (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdimy : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A y).1)
    (C₀ : ℕ) (ε : ℚ) (hε : 0 < ε)
    (hproj : ∀ Ddir : ℝ, 0 ≤ Ddir → ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r →
      t ≤ r → r ≤ (2 * C₀) * t → ‖v‖ = 1 → FractionalDirectionProfile A x Ddir σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ * ((r : ℝ) + t) / 2 + (ε : ℝ) / 2 / 4 * (r : ℝ)) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → 2 * a ≤ b + 1 → b ≤ C₀ * a → R ≤ b →
      σ * (b : ℝ) / 2 - (ε : ℝ) * b ≤ pinnedDistancePrecisionProfile A y a →
      ∀ η : ℚ, 0 ≤ η → (η : ℝ) ≤ σ - 4 * (ε : ℝ) →
        StullCircleSeparationSlope A x y b a σ ε η
          (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) := by
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨NL, hNL⟩ := cholak_long_chord_of_projection A x y hxy hσ1 hc2 hc4 C₀
    ((ε : ℝ) / 2) (by positivity) hproj
  obtain ⟨Cl, hCl, hloc⟩ :=
    pinnedDistance_localCompetitors A x y (pinnedDistanceSignedChordCoding_of_distinct A x y hxy)
  obtain ⟨C4, hC4c, R4, h4⟩ := hC4
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved (C4 + Cl) (C4 + Cl) ((ε : ℝ) / 2)
    (by positivity) (by positivity) (by positivity)
  obtain ⟨Ny, hNy⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    hdimy
  refine ⟨max NL (max R4 (max NA (C₀ * Ny))), ?_⟩
  intro a b ha hab ha2 hbC hR hcoarse η hη hηu w hwy hnear hcircle hdeep
  let F := pinnedDistancePrecisionProfile A y
  have hNLb : NL ≤ b := le_trans (le_max_left _ _) hR
  have hR4b : R4 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hNAb : NA ≤ b :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR
  have hNyb : C₀ * Ny ≤ b :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR
  have hC₀ : 0 < C₀ := by
    rcases Nat.eq_zero_or_pos C₀ with h | h
    · rw [h] at hbC; omega
    · exact h
  have hNya : Ny ≤ a := Nat.le_of_mul_le_mul_left (hNyb.trans hbC) hC₀
  have hFs : ∀ s : ℕ, a ≤ s → σ * (s : ℝ) ≤ F s := fun s hs => hNy s (hNya.trans hs)
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hεb : 0 ≤ (ε : ℝ) * b := by positivity
  set K := (advisedPrecisionComplexityNat 2 A w b
    (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ) with hK
  set u := σ * ((b : ℝ) + Real.logb 2 (dist w y)) with hu
  have hm1 := min_le_left ((ε : ℝ) * b) (u - (ε : ℝ) * b)
  have hm2 := min_le_right ((ε : ℝ) * b) (u - (ε : ℝ) * b)
  change (η : ℝ) * (b : ℝ) + min ((ε : ℝ) * (b : ℝ)) (u - (ε : ℝ) * (b : ℝ)) ≤ K
  -- the cap level below `σ b`
  have hcap : ∀ v : ℝ, σ * (b : ℝ) - (ε : ℝ) / 2 * b ≤ v →
      (η : ℝ) * (b : ℝ) + (ε : ℝ) * b ≤ v := by
    intro v hv
    nlinarith only [hv, mul_le_mul_of_nonneg_right hηu hbR, hεb]
  set a' := (b + 1) / 2 with ha'
  by_cases hdw : dist w y < stullRadius a'
  · -- deep competitors: (C4) through the signed-chord coding
    have hI : ∀ v : ℕ, v ≤ b - a' → σ * (v : ℝ) -
        (C4 * Real.logb 2 ((b : ℝ) + 2) + C4) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedRadialDirection x y) y v b : ℝ) := by
      intro v hv
      have := h4 v b hR4b (by omega)
      linarith
    obtain ⟨s, has, hsb, hds, hrow⟩ := hloc σ a' b _ η hσ.le hσ1 hη (by omega) (by omega) hI
      w hwy hdw hcircle hdeep
    change min (F s) ((η : ℝ) * (b : ℝ)) + u -
      (C4 * Real.logb 2 ((b : ℝ) + 2) + C4 + Cl * Real.logb 2 ((b : ℝ) + 2) + Cl) ≤ K at hrow
    have habs := hNA b hNAb
    have hus : σ * ((b : ℝ) - s) ≤ u := by
      rw [hu]; exact mul_le_mul_of_nonneg_left (by linarith) hσ.le
    have hFs' := hFs s (by omega)
    have hlog : C4 * Real.logb 2 ((b : ℝ) + 2) + C4 + Cl * Real.logb 2 ((b : ℝ) + 2) + Cl ≤
        (ε : ℝ) / 2 * b := by linarith
    rcases le_total (F s) ((η : ℝ) * b) with hFsη | hFsη
    · rw [min_eq_left hFsη] at hrow
      have hh := hcap K (by nlinarith)
      linarith only [hh, hm1]
    · rw [min_eq_right hFsη] at hrow
      linarith
  · -- Shallow competitors use the truncated projection estimate.
    push Not at hdw
    have hyw : y ≠ w := hwy.symm
    have hpos : 0 < dist w y := dist_pos.mpr hwy
    have hlogRadius (n : ℕ) : Real.logb 2 (dyadicRadius n) = -(n : ℝ) := by
      simp [dyadicRadius, Real.logb_pow, Real.logb_inv]
    have hrad (n : ℕ) : stullRadius n = dyadicRadius n := by
      simp [stullRadius, dyadicRadius, inv_pow]
    have hradius : stullRadius a ≤ (1 / 2 : ℝ) := by
      have : stullRadius a ≤ stullRadius 1 := by
        unfold stullRadius
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      simpa [stullRadius] using this
    have hsmall : dist y w < 1 := by rw [dist_comm]; linarith
    have hrz : dyadicRadius b ≤ dist y w := by
      rw [dist_comm]
      have hb' : Real.logb 2 (dyadicRadius b) ≤ Real.logb 2 (dist w y) := by
        rw [hlogRadius]; linarith
      exact (Real.logb_le_logb (by norm_num) (dyadicRadius_pos b) hpos).mp hb'
    set t := pinnedChordDyadicPrecision y w hyw b hsmall hrz with ht_def
    obtain ⟨htlo, hthi⟩ := pinnedChordDyadicPrecision_log y w hyw b hsmall hrz
    rw [dist_comm] at htlo hthi
    change (t : ℝ) ≤ -Real.logb 2 (dist w y) at htlo
    have hta' : t ≤ a' := by
      have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by rw [hrad]; exact dyadicRadius_pos _) hdw
      rw [hrad, hlogRadius] at hm
      have : (t : ℝ) ≤ a' := by linarith
      exact_mod_cast this
    have hat : a ≤ t := by
      have hm := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos
        (show dist w y < dyadicRadius a by rw [← hrad]; exact hnear)
      rw [hlogRadius] at hm
      have : (a : ℝ) < (t : ℝ) + 1 := by linarith
      have : a < t + 1 := by exact_mod_cast this
      omega
    have h2t : 2 * t ≤ b + 1 := by omega
    have hrow := hNL b hNLb w hyw hsmall hrz hcircle h2t
      (hbC.trans (Nat.mul_le_mul_left C₀ hat)) (η : ℝ) hη'
    rw [← ht_def] at hrow
    change min ((η : ℝ) * (b : ℝ)) (F t) + σ * (b : ℝ) / 2 - (ε : ℝ) / 2 * b ≤ K at hrow
    have hFt : F a ≤ F t := pinnedDistancePrecisionProfile_monotone A y hat
    change σ * (b : ℝ) / 2 - (ε : ℝ) * b ≤ F a at hcoarse
    have hηb := mul_le_mul_of_nonneg_right hηu hbR
    by_cases hcase : (η : ℝ) * b ≤ F t
    · rw [min_eq_left hcase] at hrow
      have hhalf : (ε : ℝ) ≤ σ / 4 := by linarith
      nlinarith only [hrow, hm1, mul_le_mul_of_nonneg_right hhalf hbR, hεb]
    · rw [min_eq_right (le_of_not_ge hcase)] at hrow
      nlinarith only [hrow, hFt, hcoarse, hηb, hm1, hεb]


end Kolmogorov.PointToSet.Cholak
