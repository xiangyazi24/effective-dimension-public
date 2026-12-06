/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29
import EffectiveDimension.Euclidean.ConditionalInputMap
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Line.AdvisedPrecisionSymmetry

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem remark_radius_two (t : ℕ) (ht : 0 < t) :
    dyadicRadius (t - 1) = 2 * dyadicRadius t := by
  have ht' : (t - 1) + 1 = t := by omega
  conv_rhs => rw [← ht']
  simp only [dyadicRadius, pow_succ]
  ring

private theorem remark_log_nonnegative (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  exact Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

private theorem remark_log_mono {s r : ℕ} (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast Nat.add_le_add_right hsr 2

private theorem remark_nearby_coarse_cost (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : BitString) (y z : PlanePoint) (t r : ℕ),
      0 < t → t ≤ r → dist y z ≤ dyadicRadius t →
      (advisedPrecisionComplexityNat 2 A y t σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z (t - 1) σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cₙ, hN⟩ := advisedPrecisionComplexityNat_le_nearby_rationalCode
    2 (by decide) A 5
  obtain ⟨C𝓰, hG⟩ := advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  refine ⟨|Cₙ| + |C𝓰|, by positivity, ?_⟩
  intro σ y z t r ht htr hdist
  let q := realDyadicGrid z (t - 1)
  have hδ : 0 ≤ dyadicRadius t := (dyadicRadius_pos t).le
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hgrid := realDyadicGrid_dist_le z (t - 1)
  rw [remark_radius_two t ht] at hgrid
  have hmul := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2 * dyadicRadius t by positivity)
  have htri := dist_triangle (rationalEuclideanPoint q) z y
  have hzy : dist z y ≤ dyadicRadius t := by rwa [dist_comm]
  have hnear : dist (rationalEuclideanPoint q) y ≤ 5 * dyadicRadius t := by
    dsimp only [q] at htri ⊢
    norm_num at hgrid
    linarith only [htri, hgrid, hzy, hmul]
  have hY := hN σ y q t hnear
  have hZ := (hG σ z (t - 1)).2
  have hlogT := remark_log_mono htr
  have hlogS := remark_log_mono (show t - 1 ≤ r by omega)
  have hT0 := remark_log_nonnegative t
  have hS0 := remark_log_nonnegative (t - 1)
  have hnlog : Cₙ * Real.logb 2 ((t : ℝ) + 2) ≤
      |Cₙ| * Real.logb 2 ((r : ℝ) + 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hT0).trans
      (mul_le_mul_of_nonneg_left hlogT (abs_nonneg _))
  have hglog : C𝓰 * Real.logb 2 (((t - 1 : ℕ) : ℝ) + 2) ≤
      |C𝓰| * Real.logb 2 ((r : ℝ) + 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hS0).trans
      (mul_le_mul_of_nonneg_left hlogS (abs_nonneg _))
  dsimp only [q] at hY
  rw [add_mul]
  linarith only [hY, hZ, hnlog, hglog, le_abs_self Cₙ, le_abs_self C𝓰]

private theorem remark_ignore_condition (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : BitString) (z y : PlanePoint) (r : ℕ),
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A z y r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C₁, h₁⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv
    2 2 (by decide) (by decide) A
  obtain ⟨C₂, h₂⟩ := advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨C₃, h₃⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨|C₁| + |C₂| + (C₃ : ℝ), by positivity, ?_⟩
  intro σ z y r
  let u := rationalEuclideanVectorCode 2 (realDyadicGrid z r)
  let v := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  have hL := remark_log_nonnegative r
  have hCond := (h₁ σ z y r r).1
  simp only [max_self] at hCond
  have hAdv := (h₂ σ z r).2
  have hDrop := h₃ u (pairCode v σ)
  rw [decodeSecond_pairCode] at hDrop
  have hDrop' : (oraclePrefixComplexityNat A u (pairCode v σ) : ℝ) ≤
      (oraclePrefixComplexityNat A u σ : ℝ) + (C₃ : ℝ) := by exact_mod_cast hDrop
  have hm₁ := mul_le_mul_of_nonneg_right (le_abs_self C₁) hL
  have hm₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hL
  have hm₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) C₃) hL
  dsimp only [u, v] at hDrop'
  repeat rw [add_mul]
  linarith only [hCond, hAdv, hDrop', hm₁, hm₂, hm₃, le_abs_self C₁, le_abs_self C₂]

private theorem remark_zero_cost (A : Set ℕ) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : BitString) (y : PlanePoint),
      ‖y‖ ≤ (R : ℝ) → (advisedPrecisionComplexityNat 2 A y 0 σ : ℝ) ≤ C := by
  obtain ⟨C₁, h₁⟩ := advisedPrecisionComplexityNat_le_nearby_rationalCode
    2 (by decide) A (R : ℝ)
  obtain ⟨C₂, h₂⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  let q : Fin 2 → ℚ := fun _ => 0
  let w := rationalEuclideanVectorCode 2 q
  refine ⟨(oraclePrefixComplexityNat A w [] : ℝ) + (C₂ : ℝ) + 2 * |C₁|,
    by positivity, ?_⟩
  intro σ y hy
  have hq : rationalEuclideanPoint q = (0 : PlanePoint) := by
    ext j
    simp [q, rationalEuclideanPoint_apply]
  have hnear : dist (rationalEuclideanPoint q) y ≤ (R : ℝ) * dyadicRadius 0 := by
    rw [hq, dist_zero_left]
    simpa [dyadicRadius] using hy
  have hNear := h₁ σ y q 0 hnear
  have hDrop' : (oraclePrefixComplexityNat A w σ : ℝ) ≤
      (oraclePrefixComplexityNat A w [] : ℝ) + (C₂ : ℝ) := by
    exact_mod_cast h₂ w σ
  have hLog : Real.logb 2 ((0 : ℝ) + 2) = 1 := by norm_num [Real.logb_self_eq_one]
  push_cast at hNear
  rw [hLog] at hNear
  dsimp only [w] at hDrop' ⊢
  linarith only [hNear, hDrop', le_abs_self C₁]

/-- Convert the chord estimate to the circle information bound without
allowing the constant to depend on the competitor. -/
theorem pinnedLemma29_boundedCircle_of_bounded
    (A : Set ℕ) (H : PinnedLemma29BoundedEstimate A) :
    PinnedLemma29BoundedCircleEstimate A := by
  intro R
  obtain ⟨C, hC, hChord⟩ := H R
  obtain ⟨N, hN, hNear⟩ := remark_nearby_coarse_cost A
  obtain ⟨I, hI, hIgnore⟩ := remark_ignore_condition A
  obtain ⟨Z, hZ, hZero⟩ := remark_zero_cost A R
  obtain ⟨S, hSym⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity_bounded 2 (by decide) A R
  refine ⟨C + N + I + Z + |S|, by positivity, ?_⟩
  intro x y z σ r hyz heq hsmall hr hx hy hz
  dsimp only
  let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
  have hspec := pinnedChordDyadicPrecision_spec y z hyz r hsmall hr
  have hBound := hChord x y z σ r hyz heq hsmall hr hx hy hz
  have hL := remark_log_nonnegative r
  have hNL := mul_nonneg hN hL
  have hIL := mul_nonneg hI hL
  have hZL := mul_nonneg hZ hL
  have hSL := mul_nonneg (abs_nonneg S) hL
  repeat rw [add_mul]
  by_cases ht : t = 0
  · have hAtZero := hZero σ y hy
    have hIgn := hIgnore σ z y r
    have ht' : pinnedChordDyadicPrecision y z hyz r hsmall hr = 0 := ht
    simp only [ht', Nat.sub_zero] at hBound ⊢
    linarith only [hAtZero, hIgn, hBound, hN, hSL, hNL, hZL, abs_nonneg S]
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    have htr : t ≤ r := hspec.1
    have hdy : dist y z ≤ dyadicRadius t := hspec.2.2
    have hN' := hNear σ y z t r htpos htr hdy
    have hCoords (j : Fin 2) : |z j| ≤ (R : ℝ) := by
      have hcoord : ‖z j‖ ≤ ‖z‖ := PiLp.norm_apply_le z j
      rw [Real.norm_eq_abs] at hcoord
      exact hcoord.trans hz
    have hS' := hSym z hCoords σ r (t - 1) (by omega)
    have hIncl : dyadicRadius r + dist y z ≤ dyadicRadius (t - 1) := by
      rw [remark_radius_two t htpos]
      linarith only [hdy, dyadicRadius_antitone htr]
    have hM := advisedConditionalPrecisionComplexityNat_le_of_condition_ball
      2 2 (by decide) (by decide) A z y z r r (t - 1) σ hIncl
    have hM' : (advisedConditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) A z y r r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A z z r (t - 1) σ : ℝ) := by exact_mod_cast hM
    have hSLog := mul_le_mul_of_nonneg_right (le_abs_self S) hL
    linarith only [hN', hS', hM', hBound, hSLog, hIL, hZL, hI, hZ, le_abs_self S]

/-- One fixed x,y coefficient works for all equal-radius competitors. -/
theorem pinnedLemma29_circle_of_bounded
    (A : Set ℕ) (H : PinnedLemma29BoundedEstimate A) (x y : PlanePoint) :
    PinnedLemma29CircleEstimateAtPoints A x y :=
  pinnedLemma29_circle_at_points_of_bounded A
    (pinnedLemma29_boundedCircle_of_bounded A H) x y


end Kolmogorov.PointToSet
