/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceIntervalPayment

namespace Kolmogorov.PointToSet

noncomputable section

/-- The signed-chord coding row. At rounded depth s, a fine description
of a competitor pays for the coarse information of y and the remaining
direction information. The scale and all advice strings share one
logarithmic constant. -/
def PinnedDistanceSignedChordCoding (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : PlanePoint) (b s : ℕ) (σ : BitString),
    w ≠ y → dist x w = dist x y → s ≤ b → b - s ≤ s →
    dyadicRadius s ≤ dist w y → dist w y < 2 * dyadicRadius s →
    (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y (b - s) b σ : ℝ) ≤
    (advisedPrecisionComplexityNat 2 A w b σ : ℝ) +
      C * Real.logb 2 ((b : ℝ) + 2) + C

theorem interval_roundChordDepth (a b : ℕ) (h : ℝ)
    (hh : 0 < h) (hnear : h < stullRadius a)
    (hdeep : -Real.logb 2 h ≤ (b : ℝ)) :
    let τ := -Real.logb 2 h
    let s := ⌈τ⌉₊
    a ≤ s ∧ s ≤ b ∧ τ ≤ (s : ℝ) ∧ (s : ℝ) ≤ τ + 1 ∧
      dyadicRadius s ≤ h ∧ h < 2 * dyadicRadius s := by
  let τ := -Real.logb 2 h
  let s := ⌈τ⌉₊
  have hlogRadius (n : ℕ) : Real.logb 2 (dyadicRadius n) = -(n : ℝ) := by
    simp [dyadicRadius, Real.logb_pow, Real.logb_inv]
  have hrad : stullRadius a = dyadicRadius a := by simp [stullRadius, dyadicRadius, inv_pow]
  rw [hrad] at hnear
  have ht : (a : ℝ) ≤ τ := by
    have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hh hnear.le
    rw [hlogRadius] at hm
    dsimp [τ]
    linarith
  have htn : 0 ≤ τ := le_trans (Nat.cast_nonneg a) ht
  have hceil : τ ≤ (s : ℝ) := Nat.le_ceil τ
  have hfloor : (s : ℝ) ≤ τ + 1 := (Nat.ceil_lt_add_one htn).le
  have ha : a ≤ s := by exact_mod_cast ht.trans hceil
  have hb : s ≤ b := Nat.ceil_le.mpr hdeep
  have hl : dyadicRadius s ≤ h := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (dyadicRadius_pos s) hh).mp
    rw [hlogRadius]
    dsimp [τ] at hceil
    linarith
  have hu : h < 2 * dyadicRadius s := by
    apply (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hh (mul_pos (by norm_num) (dyadicRadius_pos s))).mp
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (dyadicRadius_pos s).ne',
      Real.logb_self_eq_one (by norm_num), hlogRadius]
    have hstrict := Nat.ceil_lt_add_one htn
    change (s : ℝ) < τ + 1 at hstrict
    dsimp [τ] at hstrict
    linarith
  exact ⟨ha, hb, hceil, hfloor, hl, hu⟩

/-- Conditional cap preservation and the pointwise clipped profile turn
the signed-chord inequality into the local competitor row. Only the
unadvised mixed-scale lower bound is required as direction input. -/
theorem pinnedDistanceClippedCompetitors_of_signedChordCoding
    (A : Set ℕ) (x y : PlanePoint)
    (hMixed : ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ u b : ℕ, u ≤ b → R ≤ b →
      (u : ℝ) - δ * (b : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedRadialDirection x y) y u b : ℝ))
    (hChord : PinnedDistanceSignedChordCoding A x y) :
    PinnedDistanceClippedCompetitors A x y := by
  let F := pinnedDistancePrecisionProfile A y
  obtain ⟨C₀, hC₀, h0⟩ := hChord
  obtain ⟨C₁, hC₁, h1⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨C₂, hC₂, h2⟩ := advisedCap_condition_preservation_uniform 2 2
    (by decide) (by decide) A y
  intro ε hε
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨NM, hNM⟩ := hMixed ((ε : ℝ) / 2) (by positivity)
  obtain ⟨NL, hNL⟩ := pinnedLemma31LogAbsorption_proved
    (C₀ + C₁ + C₂) (C₀ + C₁ + C₂ + 1) ((ε : ℝ) / 2)
    (by positivity) (by positivity) (by positivity)
  refine ⟨max NM NL, ?_⟩
  intro a b ha hab hba hb hg η hη σ₀ w hwy hnear hcircle hdeep
  let τ := -Real.logb 2 (dist w y)
  let s := ⌈τ⌉₊
  obtain ⟨has, hsb, hceil, hround, hd₀, hd₁⟩ :=
    interval_roundChordDepth a b (dist w y) (dist_pos.mpr hwy) hnear hdeep
  change a ≤ s at has
  change s ≤ b at hsb
  change (s : ℝ) ≤ -Real.logb 2 (dist w y) + 1 at hround
  have hus : b - s ≤ s := by omega
  have hub : b - s ≤ b := Nat.sub_le _ _
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
  let L := Real.logb 2 ((b : ℝ) + 2)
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
  have hM : (b : ℝ) - (s : ℝ) - (ε : ℝ) / 2 * (b : ℝ) ≤ E₀ := by
    rw [← hsub]
    exact hNM (b - s) b hub (by omega)
  have hL : (C₀ + C₁ + C₂) * L + (C₀ + C₁ + C₂ + 1) ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNL b (by omega)
  refine ⟨s, has, hsb, hceil, ?_⟩
  change min (F s) ((η : ℝ) * (b : ℝ)) + ((b : ℝ) + Real.logb 2 (dist w y)) -
      (ε : ℝ) * (b : ℝ) ≤ K
  nlinarith only [hz, hY, hE, hM, hL, hround]

end

end Kolmogorov.PointToSet
