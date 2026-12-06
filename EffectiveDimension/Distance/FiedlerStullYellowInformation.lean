/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullDistanceLemmas
import EffectiveDimension.Distance.FiedlerStull2408YellowGrowth

/-!
# Fiedler–Stull (arXiv:2309.11701), Lemma 27

The information of a pinned distance grows at least one bit per unit of
precision over a block composed of short yellow intervals, up to sublinear loss.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- The yellow reconstruction cost in terms of the affine profile at both
real endpoints. -/
private theorem fiedlerStull_yellow_reconstruction_real (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hdir : PinnedDistanceD3 A x y) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * a → R ≤ ⌈b⌉₊ →
      Yellow f a b → ∃ M : ℕ,
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧
        (M : ℝ) ≤ f b - f a - (b - a) + δ * b := by
  intro _ δ hδ
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  obtain ⟨R₀, h₀⟩ := fiedlerStull2309_lemma20 A x y hxy hdir ε hε
  obtain ⟨G, hG, hGrowth⟩ := stullPrecisionGrowth_le A y
  obtain ⟨U, hU, hChain⟩ := precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨R₁, h₁⟩ := eventually_logarithmic_precision_bound (G + 2 + U) (δ / 4) (by positivity)
  refine ⟨max R₀ R₁, ?_⟩
  intro a b ha hab hba hR hY
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let t := ⌈a⌉₊
  let r := ⌈b⌉₊
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := ha₀.trans hab
  have hF : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  obtain ⟨M, hM, hcost⟩ := (h₀ a b (by linarith) hab hba (le_of_max_le_left hR)).1 hY
  refine ⟨M, hM, ?_⟩
  have hSelf := hChain r t (Nat.ceil_mono hab)
  change F t + (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
    A y y r t : ℝ) ≤ F r + U * Real.logb 2 ((r : ℝ) + 2) + U at hSelf
  have hA : f a ≤ F t := rinterpolate_le_ceil hF ha₀
  have hB := fiedlerStull_ceil_profile_error F hF G hG hGrowth hb₀ (show ⌈b⌉₊ ≤ r from le_rfl)
  have hrb : (r : ℝ) ≤ 2 * b := by linarith only [Nat.ceil_lt_add_one hb₀, hab, ha]
  have hBudget := h₁ r (le_of_max_le_right hR)
  change F r - f b ≤ (G + 2) * (Real.logb 2 ((r : ℝ) + 2) + 1) at hB
  change (M : ℝ) ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
    A y y r t : ℝ) - (b - a) + (ε : ℝ) * b at hcost
  change (M : ℝ) ≤ f b - f a - (b - a) + δ * b
  linarith only [hcost, hSelf, hA, hB, hBudget,
    mul_le_mul_of_nonneg_right hε₁.le hb₀,
    mul_le_mul_of_nonneg_left hrb (show 0 ≤ δ / 4 by positivity)]

/-- Lemma 27. Over the union of adjacent yellow intervals of ratio at most
two, the conditional distance information grows by at least one bit per unit
of precision, up to an eventual sublinear error. -/
theorem fiedlerStull2309_lemma27 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hD3 : PinnedDistanceD3 A x y) (hretain : PinnedConditionC4 A x y) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, 1 ≤ a → a ≤ b → (R : ℝ) ≤ b →
      (∃ m : ℕ, ∃ p : ℕ → ℝ, p 0 = a ∧ p m = b ∧ ∀ i < m,
        a ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ b ∧ p (i + 1) ≤ 2 * p i ∧
          Yellow f (p i) (p (i + 1))) →
      (b - a) - ε * b ≤ pinned28DistanceSelf A x y ⌈b⌉₊ ⌈a⌉₊ := by
  have hLocal : YellowDistanceReconstruction A x y 1 := by
    dsimp only [YellowDistanceReconstruction]
    intro δ hδ
    obtain ⟨R, hR⟩ := fiedlerStull_yellow_reconstruction_real A x y hxy hD3 δ hδ
    refine ⟨R, fun a b ha hab hba hRb hY => ?_⟩
    have hy : Yellow (rinterpolate (pinnedDistancePrecisionProfile A y)) a b := by
      simpa only [div_one] using hY
    obtain ⟨M, hM, hCost⟩ := hR a b ha hab hba hRb hy
    refine ⟨M, hM, ?_⟩
    have hscale := mul_le_mul_of_nonneg_left (Nat.le_ceil b) hδ.le
    rw [one_mul]
    linarith only [hCost, hscale]
  simpa only [div_one, one_mul] using
    fiedlerStull_yellow_distance_growth A x y (σ := 1) one_pos hretain hLocal

end

end Kolmogorov.PointToSet
