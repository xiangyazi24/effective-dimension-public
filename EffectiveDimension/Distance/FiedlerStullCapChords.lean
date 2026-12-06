/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapChordSeparation
import EffectiveDimension.Distance.PinnedTheorem28CapOuterProjection
import EffectiveDimension.Projections.UniformSummation

/-!
# Fiedler–Stull (2309.11701), Lemma 42: the competitor bounds with any cap

Lemma 42 of Fiedler–Stull bounds the complexity of every competitor z on the
circle through y around the pin x, relative to the cap advice
`D(r, y, η)` (`advisedCapAdvice`). Unlike Stull's Theorem 28, the cap height
`η` is not tied to a dimension: here both chord ranges give

  min(η r, K_s(y)) + (r - s) - ε r ≤ K^{A, D}_r(z),

where `2^{-s}` is the chord length `|y - z|`.

* Short chords (`r ≤ 2 s`) use C5 and the finite short-chord coding, as in
  Stull's Theorem 28.
* Long chords (`2 s ≤ r ≤ C₀ s`) use Lemma 29 and a projection estimate with
  the optimal saving `R - δ R` (Fiedler–Stull Proposition 40), passed in as a
  hypothesis on the scale ratio.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

private theorem capChord_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])

/-- Short chords with an arbitrary cap height. -/
theorem fiedlerStullCapShort (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        r ≤ 2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) - ε * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmix := pinnedConditionC5_mixed_lower (pinnedRadialDirection_unit x y hxy) hC5
  obtain ⟨N₂, hN₂⟩ := hmix δ hδ
  obtain ⟨k, c, hc, hCode⟩ := pinned28ShortChordCoding_proved A x y hxy
  obtain ⟨a, ha, hPA⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨b, hb, hCA⟩ := advisedCap_condition_preservation_uniform 2 2 (by decide) (by decide) A y
  let E := a + b + c + (k : ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨N₃, hN₃⟩ := pinnedLemma31LogAbsorption_proved E E δ hE hE hδ
  refine ⟨max 1 (max N₂ N₃), ?_⟩
  intro r hr z hyz hsmall hrz heq hs η hη
  let σ := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let u := r - s - k
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hur : u ≤ r := by dsimp [u]; omega
  have hC5low := hN₂ u r hur (by omega)
  have hCode' := hCode z σ r hyz hsmall hrz heq hs
  change (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A (pinnedRadialDirection x y) y u r σ : ℝ) ≤
    (advisedPrecisionComplexityNat 2 A z r σ : ℝ) + pinned28Log c r at hCode'
  have hAdvis : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A (pinnedRadialDirection x y) y u r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y u r σ : ℝ) + pinned28Log b r := by
    simpa only [pinned28Log, add_assoc] using hCA η hη (pinnedRadialDirection x y) u r
  have hProfile := (abs_le.mp ((hPA η hη r).2 s hsr)).1
  change -pinned28Log a r ≤ (advisedPrecisionComplexityNat 2 A y s σ : ℝ) -
    min (η * (r : ℝ)) (pinned28PointK A y s) at hProfile
  have hLog := hN₃ r (by omega)
  change pinned28Log E r ≤ δ * (r : ℝ) at hLog
  have hLogSplit : pinned28Log E r = pinned28Log a r + pinned28Log b r +
      pinned28Log c r + pinned28Log (k : ℝ) r := by dsimp [pinned28Log, E]; ring
  rw [hLogSplit] at hLog
  have hk : (k : ℝ) ≤ pinned28Log (k : ℝ) r := by
    have hp : 0 ≤ (k : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (by positivity) (capChord_log_nonneg r)
    unfold pinned28Log
    linarith only [hp]
  have hu : (r : ℝ) - (s : ℝ) - (k : ℝ) ≤ (u : ℝ) := by
    have hNat : r ≤ u + s + k := by dsimp [u]; omega
    have hReal : (r : ℝ) ≤ (u : ℝ) + (s : ℝ) + (k : ℝ) := by exact_mod_cast hNat
    linarith only [hReal]
  change min (η * (r : ℝ)) (pinned28PointK A y s) + ((r : ℝ) - (s : ℝ)) - ε * (r : ℝ) ≤
    (advisedPrecisionComplexityNat 2 A z r σ : ℝ)
  dsimp [δ] at hLog hC5low
  linarith only [hLog, hC5low, hCode', hProfile, hAdvis, hu, hk]

/-- Long chords with an arbitrary cap height, from a projection estimate
with saving `R - δ R` at scale ratio `2 C₀`. -/
theorem fiedlerStullCapLong (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y) (C₀ : ℕ)
    (hProj : ∀ (Cdir : ℕ) (δ : ℚ), 0 < δ → ∃ N : ℕ, ∀ (R T : ℕ) (v : PlanePoint),
      N ≤ R → T ≤ R → R ≤ (2 * C₀) * T → ‖v‖ = 1 →
      (∀ u : ℕ, u ≤ T →
        (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)) →
      stullProjectionConditionalInformation A x v R ≤
        pinnedDistancePrecisionProfile A x R - (R : ℝ) + (δ : ℝ) * (R : ℝ))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) -
              (ε : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨k, Cc, _, hdir⟩ := pinned28ChordPrefix_of_C2 A x y hxy hc2
  obtain ⟨Np, hNp⟩ := hProj Cc (ε / 2) (by positivity)
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨cM, hcM, NM, hmix⟩ := pinned28AdvisedMixedNoninterference A x y hc4
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let E := cL + (cF : ℝ) + cM + p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨NE, hNE⟩ := pinnedLemma31LogAbsorption_proved E E ((ε : ℝ) / 2) hE hE (by positivity)
  refine ⟨max (4 * (k + 1) * (C₀ + 1)) (max (2 * Np + 2) (max NM NE)), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC η hη
  let σ := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - k
  let v := pinnedChordDirection y z
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hr1 : 4 * (k + 1) * (C₀ + 1) ≤ r := (le_max_left _ _).trans hr
  have hrNp : 2 * Np + 2 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrNM : NM ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrNE : NE ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  change 2 * s ≤ r at hs2
  change r ≤ C₀ * s at hsC
  -- s is large compared to k
  have hks : 2 * k ≤ s := by
    by_contra hbad
    push Not at hbad
    have : C₀ * s ≤ C₀ * (2 * k) := Nat.mul_le_mul_left _ hbad.le
    nlinarith
  have hRN : Np ≤ R := by dsimp [R]; omega
  have hTR : T ≤ R := by dsimp [T, R]; omega
  have hRT : R ≤ (2 * C₀) * T := by
    have h1 : R ≤ C₀ * s := by dsimp [R]; omega
    have h2 : s ≤ 2 * T := by dsimp [T]; omega
    calc R ≤ C₀ * s := h1
      _ ≤ C₀ * (2 * T) := Nat.mul_le_mul_left _ h2
      _ = 2 * C₀ * T := by ring
  have hRand : ∀ u : ℕ, u ≤ T →
      (u : ℝ) - (Cc : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) := by
    intro u hu
    exact hdir z hyz heq.symm r hsmall hrz u hu
  have hP := hNp R T v hRN hTR hRT (pinnedChordDirection_unit y z hyz) hRand
  let w := euclideanAppend (euclideanOne (projectionScalar v x)) v
  have hFσ : (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
      A x w R R σ : ℝ) ≤ stullProjectionConditionalInformation A x v R + (cF : ℝ) := by
    simp only [stullProjectionConditionalInformation, stullProjectionConditionPoint]
    exact_mod_cast hF σ x w R R
  have hL' : (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y R r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          A x w R R σ : ℝ) + pinned28Log cL r := by
    simpa only [pinned28Log, add_assoc] using hL z σ r hyz heq.symm hsmall hrz
  have hMix := hmix η hη R r hrNM (Nat.sub_le _ _)
  change pinned28PointK A x R - pinned28Log cM r ≤
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x y R r σ : ℝ) at hMix
  have hProf := (abs_le.mp ((hprofile η hη r).2 s hsr)).1
  change -pinned28Log p r ≤ (advisedPrecisionComplexityNat 2 A y s σ : ℝ) -
    min (η * (r : ℝ)) (pinned28PointK A y s) at hProf
  have hErr := hNE r hrNE
  change pinned28Log E r ≤ (ε : ℝ) / 2 * (r : ℝ) at hErr
  have hLogE : pinned28Log E r = pinned28Log cL r + pinned28Log (cF : ℝ) r +
      pinned28Log cM r + pinned28Log p r := by dsimp [E, pinned28Log]; ring
  rw [hLogE] at hErr
  have hcF : (cF : ℝ) ≤ pinned28Log (cF : ℝ) r := by
    have hq : 0 ≤ (cF : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (capChord_log_nonneg r)
    unfold pinned28Log; linarith only [hq]
  have hRr : (R : ℝ) = (r : ℝ) - (s : ℝ) := by
    dsimp [R]; push_cast [hsr]; ring
  have hRle : (R : ℝ) ≤ r := by rw [hRr]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hδR := mul_le_mul_of_nonneg_left hRle (show (0:ℝ) ≤ (ε:ℝ)/2 by positivity)
  have hPK : pinnedDistancePrecisionProfile A x R = pinned28PointK A x R := rfl
  change min (η * (r : ℝ)) (pinned28PointK A y s) + ((r : ℝ) - (s : ℝ)) - (ε : ℝ) * (r : ℝ) ≤
    (advisedPrecisionComplexityNat 2 A z r σ : ℝ)
  push_cast at hP
  rw [hPK] at hP
  linarith only [hP, hFσ, hL', hMix, hProf, hErr, hcF, hRr, hδR]

end

end Kolmogorov.PointToSet
