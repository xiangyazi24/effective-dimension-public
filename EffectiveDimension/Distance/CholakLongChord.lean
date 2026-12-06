/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408TealChords
import EffectiveDimension.Distance.PinnedTheorem28ChordCutoff
import EffectiveDimension.Distance.PinnedTheorem28Noninterference
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Long chords for the pointwise pinned distance bound

Cholak et al., arXiv:2509.05211v2, §6, Theorem 11, inequality (38).
The direction retains its information only to the dyadic chord depth
minus a fixed number of bits. The fractional projection gain uses both
that horizon and the remaining precision.
-/

namespace Kolmogorov.PointToSet.Cholak

/-- Inequality (38) and the truncated projection estimate imply the
long-chord lower bound, uniformly over cap heights and competitors. -/
theorem cholak_long_chord_of_projection (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (C₀ : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hproj : ∀ Ddir : ℝ, 0 ≤ Ddir → ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r →
      t ≤ r → r ≤ (2 * C₀) * t → ‖v‖ = 1 → FractionalDirectionProfile A x Ddir σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ * ((r : ℝ) + t) / 2 + ε / 4 * (r : ℝ)) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r + 1 →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            σ * (r : ℝ) / 2 -
              ε * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  obtain ⟨k, Cc, _, hdir⟩ := pinned28ChordPrefix_of_slope A x y hxy hσ1 hc2
  obtain ⟨Np, hNp⟩ := hproj (Cc : ℝ) (Nat.cast_nonneg _)
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨cM, hcM, NM, hmix⟩ := pinned28AdvisedMixedNoninterference A x y hc4
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let E := cL + (cF : ℝ) + cM + p + (k + 2 : ℕ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨NE, hNE⟩ := pinnedLemma31LogAbsorption_proved E E (ε / 4) hE hE (by positivity)
  refine ⟨max (4 * (k + 2) * (C₀ + 1)) (max (2 * Np + 2) (max NM NE)), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC η hη
  let σa := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - (k + 2)
  let v := pinnedChordDirection y z
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hr1 : 4 * (k + 2) * (C₀ + 1) ≤ r := (le_max_left _ _).trans hr
  have hrNp : 2 * Np + 2 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrNM : NM ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrNE : NE ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  change 2 * s ≤ r + 1 at hs2
  change r ≤ C₀ * s at hsC
  have hks : 2 * (k + 2) ≤ s := by
    by_contra hbad
    push Not at hbad
    have : C₀ * s ≤ C₀ * (2 * (k + 2)) := Nat.mul_le_mul_left _ hbad.le
    nlinarith
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRN : Np ≤ R := by dsimp [R]; omega
  have hRT : R ≤ (2 * C₀) * T := by
    have h1 : R ≤ C₀ * s := by dsimp [R]; omega
    have h2 : s ≤ 2 * T := by dsimp [T]; omega
    calc R ≤ C₀ * s := h1
      _ ≤ C₀ * (2 * T) := Nat.mul_le_mul_left _ h2
      _ = 2 * C₀ * T := by ring
  have hRr : (R : ℝ) = (r : ℝ) - (s : ℝ) := by
    dsimp [R]; push_cast [hsr]; ring
  have hRand : FractionalDirectionProfile A x (Cc : ℝ) σ T v := by
    intro u hu
    exact hdir z hyz heq.symm r hsmall hrz u (by dsimp [T] at hu; omega)
  have hP := hNp R T v hRN (by dsimp [T, R]; omega) hRT (pinnedChordDirection_unit y z hyz) hRand
  let w := euclideanAppend (euclideanOne (projectionScalar v x)) v
  have hFσ : (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
      A x w R R σa : ℝ) ≤ stullProjectionConditionalInformation A x v R + (cF : ℝ) := by
    simp only [stullProjectionConditionalInformation, stullProjectionConditionPoint]
    exact_mod_cast hF σa x w R R
  have hL' : (advisedPrecisionComplexityNat 2 A y s σa : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y R r σa : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          A x w R R σa : ℝ) + pinned28Log cL r := by
    simpa only [pinned28Log, add_assoc] using hL z σa r hyz heq.symm hsmall hrz
  have hMix := hmix η hη R r hrNM (Nat.sub_le _ _)
  change pinned28PointK A x R - pinned28Log cM r ≤
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x y R r σa : ℝ) at hMix
  have hProf := (abs_le.mp ((hprofile η hη r).2 s hsr)).1
  change -pinned28Log p r ≤ (advisedPrecisionComplexityNat 2 A y s σa : ℝ) -
    min (η * (r : ℝ)) (pinned28PointK A y s) at hProf
  have hErr := hNE r hrNE
  change pinned28Log E r ≤ ε / 4 * (r : ℝ) at hErr
  have hLogE : pinned28Log E r = pinned28Log cL r + pinned28Log (cF : ℝ) r +
      pinned28Log cM r + pinned28Log p r + pinned28Log (k + 2 : ℕ) r := by dsimp [E, pinned28Log]; ring
  rw [hLogE] at hErr
  have hcF : (cF : ℝ) ≤ pinned28Log (cF : ℝ) r := by
    have hq : 0 ≤ (cF : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _)
        (Real.logb_nonneg (by norm_num) (by linarith only [hrR]))
    unfold pinned28Log; linarith only [hq]
  have hRle : (R : ℝ) ≤ r := by rw [hRr]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hδR := mul_le_mul_of_nonneg_left hRle (show (0:ℝ) ≤ ε / 4 by positivity)
  have hPK : pinnedDistancePrecisionProfile A x R = pinned28PointK A x R := rfl
  rw [hPK] at hP
  change min (η * (r : ℝ)) (pinned28PointK A y s) + σ * (r : ℝ) / 2 -
    ε * (r : ℝ) ≤ (advisedPrecisionComplexityNat 2 A z r σa : ℝ)
  have hsum : (advisedPrecisionComplexityNat 2 A y s σa : ℝ) + pinned28PointK A x R ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ) +
        stullProjectionConditionalInformation A x v R + (cF : ℝ) +
          pinned28Log cL r + pinned28Log cM r := by
    linarith only [hFσ, hL', hMix]
  have hT : (T : ℝ) = (s : ℝ) - ((k + 2 : ℕ) : ℝ) := by
    dsimp [T]; rw [Nat.cast_sub (by omega)]
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := capLogScale_nonneg r
  have hk : ((k + 2 : ℕ) : ℝ) ≤ pinned28Log (k + 2 : ℕ) r := by
    unfold pinned28Log
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 2)) hL]
  have herr := mul_le_mul_of_nonneg_right hσ1 (Nat.cast_nonneg (α := ℝ) (k + 2))
  rw [hRr] at hδR
  rw [hRr, hT] at hP
  nlinarith only [hsum, hP, hProf, hErr, hcF, hδR, hk, herr,
    mul_nonneg (show 0 ≤ ε / 4 by positivity) hrR, Nat.cast_nonneg (α := ℝ) (k + 2)]

end Kolmogorov.PointToSet.Cholak
