/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapParameter
import EffectiveDimension.Distance.PinnedLemma29
import EffectiveDimension.Distance.PinnedTheorem28Limit

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- The short-chord coding estimate with the *same* finite advice.
The additive cutoff is allowed to depend on the fixed pin and source.
This proposition does not assume a projection theorem, C5 or a cap
profile; it is just the finite coding step for the radial direction. -/
def Pinned28ShortChordCoding (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : PlanePoint) (σ : BitString) (r : ℕ) (hyz : y ≠ z)
      (hsmall : dist y z < 1) (hrz : dyadicRadius r ≤ dist y z),
      dist x z = dist x y →
      let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
      r ≤ 2 * s →
      (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedRadialDirection x y) y (r-s-k) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ) + pinned28Log C r

/-- Mixed precision below the C5 diagonal, kept separate here from
the finite coding inequality and the canonical cap profile. -/
def Pinned28MixedC5 (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ u r : ℕ, u ≤ r → N ≤ r →
    (u : ℝ) - δ * (r : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y u r : ℝ)

/-- Short-chord outer bound from a finite coding estimate and mixed
C5. The C3 profile supplies the unsaturated cap case, and for the
saturated case the annular floor yields exactly the second arm of the
decoder minimum. -/
theorem pinned28CapShort_of_coding
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h3 : PinnedConditionC3 d A y) (hC5 : Pinned28MixedC5 A x y)
    (hCoding : Pinned28ShortChordCoding A x y)
    (ε : ℚ) (hε : 0 < ε) (hεsmall : ε < 1/40) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        r ≤ 2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        let η := pinned28CapParameter d ε r
        let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
        (η : ℝ) * (r : ℝ) + min ((ε : ℝ) * (r : ℝ))
          ((r : ℝ) + Real.logb 2 (dist z y) - (ε : ℝ) * (r : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ) := by
  have hsε : (ε : ℝ) < 1 / 40 := by
    have hh : (ε : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr hεsmall
    norm_num at hh ⊢
    exact hh
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  let δ := (ε : ℝ) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdε : 0 ≤ d - (ε : ℝ) := by linarith only [hd, hsε]
  have hdim : ENNReal.ofReal (d - (ε : ℝ)) <
      (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdε).mpr (by linarith only [hεr]) |>.trans_le h3
  obtain ⟨N₁, hN₁⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A y hdim
  obtain ⟨N₂, hN₂⟩ := hC5 δ hδ
  obtain ⟨k, c, hc, hCode⟩ := hCoding
  obtain ⟨a, ha, hPA⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨b, hb, hCA⟩ := advisedCap_condition_preservation_uniform 2 2 (by decide) (by decide) A y
  let E := a + b + c + (k : ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨N₃, hN₃⟩ := pinnedLemma31LogAbsorption_proved E E δ hE hE hδ
  refine ⟨max 1 (max (2*N₁) (max N₂ N₃)), ?_⟩
  intro r hr z hyz hsmall hrz heq hs η σ
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let u := r - s - k
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hur : u ≤ r := by dsimp [u]; omega
  obtain ⟨hη0, _, hηtop⟩ := pinned28CapParameter_bounds d ε r hd hεsmall (by omega)
  change 0 ≤ η at hη0
  change (η : ℝ) * (r : ℝ) ≤ _ at hηtop
  have hηr : (0 : ℝ) ≤ η := by exact_mod_cast hη0
  have hKlow := hN₁ s (by omega)
  change (d - (ε : ℝ)) * (s : ℝ) ≤ pinned28PointK A y s at hKlow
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
    simpa only [pinned28Log, add_assoc] using hCA (η : ℝ) hηr (pinnedRadialDirection x y) u r
  have hProfile := (abs_le.mp ((hPA (η : ℝ) hηr r).2 s hsr)).1
  change -pinned28Log a r ≤ (advisedPrecisionComplexityNat 2 A y s σ : ℝ) -
    min ((η : ℝ) * (r : ℝ)) (pinned28PointK A y s) at hProfile
  have hLog := hN₃ r (by omega)
  change pinned28Log E r ≤ δ * (r : ℝ) at hLog
  have hLogSplit : pinned28Log E r = pinned28Log a r + pinned28Log b r +
      pinned28Log c r + pinned28Log (k : ℝ) r := by dsimp [pinned28Log, E]; ring
  rw [hLogSplit] at hLog
  have hk : (k : ℝ) ≤ pinned28Log (k : ℝ) r := by
    have hp : 0 ≤ (k : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (by positivity)
        (Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r]))
    unfold pinned28Log
    linarith only [hp]
  have hu : (r : ℝ) - (s : ℝ) - (k : ℝ) ≤ (u : ℝ) := by
    have hNat : r ≤ u + s + k := by dsimp [u]; omega
    have hReal : (r : ℝ) ≤ (u : ℝ) + (s : ℝ) + (k : ℝ) := by exact_mod_cast hNat
    linarith only [hReal]
  have hCombined :
      min ((η : ℝ) * (r : ℝ)) (pinned28PointK A y s) +
        ((r : ℝ) - (s : ℝ)) - (ε : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ) := by
    dsimp [δ] at hLog hC5low
    linarith only [hLog, hC5low, hCode', hProfile, hAdvis, hu, hk]
  rw [dist_comm z y]
  rcases le_total ((η : ℝ) * (r : ℝ)) (pinned28PointK A y s) with hmin | hmin
  · rw [min_eq_left hmin] at hCombined
    have hprec := (pinnedChordDyadicPrecision_log y z hyz r hsmall hrz).1
    have hchoose := min_le_right ((ε : ℝ) * (r : ℝ))
      ((r : ℝ) + Real.logb 2 (dist y z) - (ε : ℝ) * (r : ℝ))
    linarith only [hCombined, hprec, hchoose]
  · rw [min_eq_right hmin] at hCombined
    have hs' : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hs
    have hsr' : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
    have hmul := mul_le_mul_of_nonneg_left hs' (show 0 ≤ (d - 1) / 2 by linarith only [hd])
    have hεmul := mul_le_mul_of_nonneg_left hsr' hεr.le
    have hchoose := min_le_left ((ε : ℝ) * (r : ℝ))
      ((r : ℝ) + Real.logb 2 (dist y z) - (ε : ℝ) * (r : ℝ))
    nlinarith only [hCombined, hKlow, hmul, hεmul, hηtop, hchoose,
      mul_nonneg hεr.le (Nat.cast_nonneg (α := ℝ) r)]

end

end Kolmogorov.PointToSet
