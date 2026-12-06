/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformProjectionGrowth
import EffectiveDimension.Projections.UniformBootstrapPremises

/-! # Green score budget after flooring a real partition edge -/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger

private theorem score_floor_envelope
    (F : ℕ → ℕ) (hmono : Monotone F) (u : ℝ) (hu : 0 ≤ u) :
    -1 ≤ (interpolate F u - u) - ((F ⌊u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) ∧
    (interpolate F u - u) - ((F ⌊u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ))
      ≤ (F (⌊u⌋₊ + 1) : ℝ) - (F ⌊u⌋₊ : ℝ) := by
  let n : ℕ := ⌊u⌋₊
  have hl : (n : ℝ) ≤ u := Nat.floor_le hu
  have hr : u ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one u).le
  have hs : 0 ≤ (F (n + 1) : ℝ) - (F n : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hmono (Nat.le_succ n))
  have cell := interpolate_cell F (n : ℤ) (x := u)
    ⟨by simpa using hl, by simpa using hr⟩
  rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast] at cell
  change -1 ≤ (interpolate F u - u) - ((F n : ℝ) - n) ∧
    (interpolate F u - u) - ((F n : ℝ) - n) ≤ (F (n + 1) : ℝ) - F n
  rw [cell]
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) hs
  have h₂ := mul_le_mul_of_nonneg_right (show u - (n : ℝ) ≤ 1 by linarith) hs
  constructor <;> linarith only [hl, hr, h₁, h₂]

private theorem floor_step_upper_le (u : ℝ) (hu : 0 ≤ u) (r : ℕ)
    (hur : u ≤ (r : ℝ)) (hne : u ≠ (⌊u⌋₊ : ℝ)) :
    ⌊u⌋₊ + 1 ≤ r := by
  have hlt : (⌊u⌋₊ : ℝ) < (r : ℝ) :=
    (lt_of_le_of_ne (Nat.floor_le hu) (Ne.symm hne)).trans_le hur
  exact Nat.succ_le_of_lt (by exact_mod_cast hlt)

private theorem score_floor_envelope_precision
    (A : Set ℕ) (x : PlanePoint) (C : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ a b : ℕ, a ≤ b →
      pinnedDistancePrecisionProfile A x b - pinnedDistancePrecisionProfile A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) + C * Real.logb 2 ((b : ℝ) + 2) + C)
    (r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hur : u ≤ (r : ℝ)) :
    let F := (stullPrecisionIntegerProfile A x).value
    let d := (interpolate F u - u) - ((F ⌊u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ))
    (-1 : ℝ) ≤ d ∧ d ≤ 2 + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let I := stullPrecisionIntegerProfile A x
  let F := I.value
  let n := ⌊u⌋₊
  change -1 ≤ (interpolate F u - u) - ((F n : ℝ) - (n : ℝ)) ∧
    (interpolate F u - u) - ((F n : ℝ) - (n : ℝ)) ≤
      2 + C * Real.logb 2 ((r : ℝ) + 2) + C
  have he := score_floor_envelope F I.mono u hu
  refine ⟨he.1, ?_⟩
  by_cases heq : u = (n : ℝ)
  · have hc := interpolate_cell F (n : ℤ) (x := u)
      ⟨by simp [heq], by simp [heq]⟩
    rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast] at hc
    have hn : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    rw [hc, heq, sub_self, zero_mul, add_zero, sub_self]
    positivity
  · have hnr : n + 1 ≤ r := floor_step_upper_le u hu r hur heq
    have hnrR : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnr
    have hlog : Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hg : (F (n + 1) : ℝ) - (F n : ℝ) ≤
        2 * (((n + 1 : ℕ) : ℝ) - n) + C * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 2) + C :=
      hgrowth n (n + 1) (Nat.le_succ n)
    refine he.2.trans ?_
    change (F (n + 1) : ℝ) - (F n : ℝ) ≤ _
    simp only [Nat.cast_add, Nat.cast_one] at hg hlog
    linarith only [hg, mul_le_mul_of_nonneg_left hlog hC]

/-- Every real green edge contributes an integer excess bounded by a
single logarithmic budget depending only on the profile, not the edge. -/
theorem stullPrecisionFloorGreenCost
    (A : Set ℕ) (x : PlanePoint) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (r : ℕ) (t a b : ℝ), 0 ≤ a → a ≤ b → b ≤ (r : ℝ) →
        let F := (stullPrecisionIntegerProfile A x).value
        Green (interpolate F) t a b →
        |((F ⌊b⌋₊ : ℝ) - (⌊b⌋₊ : ℝ)) - ((F ⌊a⌋₊ : ℝ) - (⌊a⌋₊ : ℝ))| ≤
          K * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨C, hC, hgrowth⟩ := stullPrecisionGrowth_le A x
  refine ⟨C + 3, by positivity, ?_⟩
  intro r t a b ha hab hbr
  let F := (stullPrecisionIntegerProfile A x).value
  change Green (interpolate F) t a b → _
  intro hgreen
  have hEq := hgreen.2.2
  have hA := score_floor_envelope_precision A x C hC hgrowth r a ha (hab.trans hbr)
  have hB := score_floor_envelope_precision A x C hC hgrowth r b (ha.trans hab) hbr
  dsimp only [F] at hEq
  dsimp only at hA hB
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hBudget : 3 + C * Real.logb 2 ((r : ℝ) + 2) + C ≤
      (C + 3) * (Real.logb 2 ((r : ℝ) + 2) + 1) := by linarith
  rw [abs_le]
  exact ⟨by linarith only [hA.1, hB.2, hEq, hBudget],
    by linarith only [hA.2, hB.1, hEq, hBudget]⟩

end Kolmogorov.PointToSet
