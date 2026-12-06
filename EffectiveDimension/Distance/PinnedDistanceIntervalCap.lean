/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma12
import EffectiveDimension.Distance.PinnedIntervals

namespace Kolmogorov.PointToSet

noncomputable section

/-- On a yellow interval the base profile plus the remaining unit-rate
term is bounded below by the prescribed yellow cap baseline. -/
theorem pinnedDistanceYellow_cap_baseline
    (f : ℕ → ℝ) {a b : ℕ} (h : PinnedDistanceYellowInterval f a b)
    {s : ℕ} (has : a ≤ s) (hsb : s ≤ b) :
    f a + ((b : ℝ) - (a : ℝ)) ≤ f s + ((b : ℝ) - (s : ℝ)) := by
  linarith only [h.2 s has hsb]

/-- On a teal interval the base profile plus the remaining unit-rate
term is bounded below by the fine-scale base profile. -/
theorem pinnedDistanceTeal_cap_baseline
    (f : ℕ → ℝ) {a b : ℕ} (h : PinnedDistanceTealInterval f a b)
    {s : ℕ} (has : a ≤ s) (hsb : s ≤ b) :
    f b ≤ f s + ((b : ℝ) - (s : ℝ)) := by
  linarith only [h.2 s has hsb]

/-- Combining a clipped profile competitor bound with a margin below
its baseline gives exactly the two-branch circle-separation premise of
the native three-precision reconstruction theorem. The chord's real
scale is rounded upward, and the radius condition has not changed. -/
theorem stullCircleSeparation_of_capped_profile
    (A : Set ℕ) (x y : PlanePoint) (a b : ℕ)
    (ε η : ℚ) (σ : BitString)
    (f : ℕ → ℝ) (P : ℝ)
    (hbase : ∀ s : ℕ, a ≤ s → s ≤ b →
      P ≤ f s + ((b : ℝ) - (s : ℝ)))
    (hcap : (η : ℝ) * (b : ℝ) + 2 * (ε : ℝ) * (b : ℝ) ≤ P)
    (hComp : ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
      dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
      ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
      min (f s) ((η : ℝ) * (b : ℝ)) +
        ((b : ℝ) + Real.logb 2 (dist w y)) -
          (ε : ℝ) * (b : ℝ) ≤ (advisedPrecisionComplexityNat 2 A w b σ : ℝ)) :
    StullCircleSeparation A x y b a ε η σ := by
  intro w hwy hwnear hwcircle hwlog
  obtain ⟨s, has, hsb, hround, hcomp⟩ := hComp w hwy hwnear hwcircle hwlog
  let k := (η : ℝ) * (b : ℝ)
  let e := (ε : ℝ) * (b : ℝ)
  let u := (b : ℝ) + Real.logb 2 (dist w y)
  let K := (advisedPrecisionComplexityNat 2 A w b σ : ℝ)
  change k + min e (u - e) ≤ K
  change min (f s) k + u - e ≤ K at hcomp
  have hcap' : k + 2 * e ≤ P := by simpa only [k, e, mul_assoc] using hcap
  by_cases hsmall : f s ≤ k
  · rw [min_eq_left hsmall] at hcomp
    have hP : P ≤ f s + u := by
      dsimp only [u]
      linarith only [hbase s has hsb, hround]
    linarith only [hP, hcomp, hcap', min_le_left e (u - e)]
  · rw [min_eq_right (le_of_not_ge hsmall)] at hcomp
    linarith only [hcomp, min_le_right e (u - e)]

/-- The slope-one separation premise is the original circle separation. -/
theorem stullCircleSeparation_of_slope_one {A : Set ℕ} {x y : PlanePoint} {r t : ℕ}
    {ε η : ℚ} {σ : BitString} (h : StullCircleSeparationSlope A x y r t 1 ε η σ) :
    StullCircleSeparation A x y r t ε η σ :=
  fun z h1 h2 h3 h4 => by simpa only [one_mul] using h z h1 h2 h3 h4

/-- Slope-`τ` form of `stullCircleSeparation_of_capped_profile`: a baseline
below `f s + τ (b - s)` and the slope-`τ` clipped competitor row give the
slope-`τ` separation premise (Fiedler–Stull, 2408.00889, proof of Lemma 21). -/
theorem stullCircleSeparation_of_capped_profile_slope
    (A : Set ℕ) (x y : PlanePoint) (a b : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (ε η : ℚ) (σ : BitString)
    (f : ℕ → ℝ) (P : ℝ)
    (hbase : ∀ s : ℕ, a ≤ s → s ≤ b →
      P ≤ f s + τ * ((b : ℝ) - (s : ℝ)))
    (hcap : (η : ℝ) * (b : ℝ) + 2 * (ε : ℝ) * (b : ℝ) ≤ P)
    (hComp : ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
      dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
      ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
      min (f s) ((η : ℝ) * (b : ℝ)) +
        τ * ((b : ℝ) + Real.logb 2 (dist w y)) -
          (ε : ℝ) * (b : ℝ) ≤ (advisedPrecisionComplexityNat 2 A w b σ : ℝ)) :
    StullCircleSeparationSlope A x y b a τ ε η σ := by
  intro w hwy hwnear hwcircle hwlog
  obtain ⟨s, has, hsb, hround, hcomp⟩ := hComp w hwy hwnear hwcircle hwlog
  let k := (η : ℝ) * (b : ℝ)
  let e := (ε : ℝ) * (b : ℝ)
  let u := τ * ((b : ℝ) + Real.logb 2 (dist w y))
  let K := (advisedPrecisionComplexityNat 2 A w b σ : ℝ)
  change k + min e (u - e) ≤ K
  change min (f s) k + u - e ≤ K at hcomp
  have hcap' : k + 2 * e ≤ P := by simpa only [k, e, mul_assoc] using hcap
  have hu : τ * ((b : ℝ) - (s : ℝ)) ≤ u :=
    mul_le_mul_of_nonneg_left (by linarith only [hround]) hτ
  by_cases hsmall : f s ≤ k
  · rw [min_eq_left hsmall] at hcomp
    have hP : P ≤ f s + u := by
      linarith only [hbase s has hsb, hu]
    linarith only [hP, hcomp, hcap', min_le_left e (u - e)]
  · rw [min_eq_right (le_of_not_ge hsmall)] at hcomp
    linarith only [hcomp, min_le_right e (u - e)]

end

end Kolmogorov.PointToSet
