/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29Bounded
import EffectiveDimension.Projections.ConditionalOracleSimulation

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem emptyCharOracle_turingReducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
    funext n
    simp [charOracle]
  rw [h]
  exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn

private theorem advisedProjection_le_ordinary (A : Set ℕ) :
    ∃ c : ℕ, ∀ (x : PlanePoint) (u : EuclideanSpace ℝ (Fin 3)) (s : ℕ)
      (σ : BitString),
      advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x u s s σ ≤
        conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u s s + c := by
  obtain ⟨c₁, h₁⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨c₂, h₂⟩ := conditionalPrecisionComplexityNat_mono_oracle ∅ A
    (emptyCharOracle_turingReducible A)
  refine ⟨c₁ + c₂, ?_⟩
  intro x u s σ
  have hA := h₁ σ x u s s
  have hB := h₂ 2 3 (by decide) (by decide) s s x u
  omega

/-- The bounded chord inequality with an unrelativized projection term
and no finite advice in that term. -/
theorem pinnedLemma29_bounded_ordinary (A : Set ℕ) :
    ∀ R : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ (x y z : PlanePoint) (σ : BitString) (r : ℕ)
        (hyz : y ≠ z) (_heq : dist x y = dist x z)
        (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
        ‖x‖ ≤ (R : ℝ) → ‖y‖ ≤ (R : ℝ) → ‖z‖ ≤ (R : ℝ) →
      let s := r - pinnedChordDyadicPrecision y z hyz r hsmall hr
      let u := euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y s r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A z y r r σ : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          ∅ x u s s : ℝ) + c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨d, hd⟩ := advisedProjection_le_ordinary A
  intro R
  obtain ⟨c, hc, h⟩ := pinnedLemma29_bounded A R
  refine ⟨c + (d : ℝ), by positivity, ?_⟩
  intro x y z σ r hyz heq hsmall hr hx hy hz s u
  have h₁ := h x y z σ r hyz heq hsmall hr hx hy hz
  have h₂ :
      (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x u s s σ : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u s s : ℝ) + d := by
    exact_mod_cast hd x u s σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hslack := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog
  dsimp only [s, u] at h₂ ⊢
  rw [add_mul]
  linarith only [h₁, h₂, hslack]

/-- The fixed-point circle estimate with the ordinary projection term. -/
theorem pinnedLemma29_at_points_ordinary (A : Set ℕ) (x y : PlanePoint) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (z : PlanePoint) (σ : BitString) (r : ℕ)
        (hyz : y ≠ z) (_heq : dist x y = dist x z)
        (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
      let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
      let u := euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)
      (advisedPrecisionComplexityNat 2 A y t σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A x y (r - t) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          ∅ x u (r - t) (r - t) : ℝ) + c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨d, hd⟩ := advisedProjection_le_ordinary A
  obtain ⟨c, hc, h⟩ := pinnedLemma29_at_points A x y
  refine ⟨c + (d : ℝ), by positivity, ?_⟩
  intro z σ r hyz heq hsmall hr t u
  have h₁ := h z σ r hyz heq hsmall hr
  have h₂ :
      (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x u (r-t) (r-t) σ : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u (r-t) (r-t) : ℝ) + d := by
    exact_mod_cast hd x u (r-t) σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hslack := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog
  dsimp only [t, u] at h₁ h₂ ⊢
  rw [add_mul]
  linarith only [h₁, h₂, hslack]


end Kolmogorov.PointToSet
