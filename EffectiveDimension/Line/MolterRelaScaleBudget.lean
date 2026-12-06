/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.MolterRelaBallContent
import EffectiveDimension.Line.MolterRelaHausdorffContent

/-!
# Direction content from one scale of a generalized Furstenberg cover

Molter and Rela, *Furstenberg sets for a fractal set of directions*,
arXiv:1009.0481, Theorem 4.3. The number of separated ball pairs gives a
quadratic bound for a direction content at the scale of the ball pair's
angular uncertainty.
This estimate supports Lutz–Stull, arXiv:1612.00143v3, Theorem 11.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped BigOperators ENNReal

private theorem molterRela_count_power_bound
    (a b q δ s : ℝ) (hδ : 0 < δ) (hs : 0 < s)
    (D C L : ℕ)
    (hL : (s / δ) ^ a / 2 ≤ (L : ℝ))
    (hCount : D * L ^ 2 ≤ C ^ 2 * 2)
    (hPower : (δ / s) ^ (2 * a + b) ≤ δ ^ (2 * q)) :
    (D : ℝ) * (16 * δ / s) ^ b ≤ 8 * (16 : ℝ) ^ b * ((C : ℝ) * δ ^ q) ^ 2 := by
  let p : ℝ := δ / s
  have hp : 0 < p := div_pos hδ hs
  have hrecip : (s / δ) ^ a * p ^ a = 1 := by
    rw [← Real.mul_rpow (div_pos hs hδ).le hp.le]
    have hone : s / δ * p = 1 := by
      dsimp only [p]
      rw [div_mul_div_comm, mul_comm δ s, div_self (mul_ne_zero hs.ne' hδ.ne')]
    rw [hone, Real.one_rpow]
  have hfactor : 1 ≤ 2 * (L : ℝ) * p ^ a := by
    have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hp.le a)
    linarith only [hmul, hrecip]
  have hSquare : 1 ≤ (2 * (L : ℝ) * p ^ a) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hfactor 2
  have hCount' : (D : ℝ) * (L : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 * 2 := by exact_mod_cast hCount
  have hShape : (16 * δ / s) ^ b = (16 : ℝ) ^ b * p ^ b := by
    rw [show 16 * δ / s = 16 * p by dsimp only [p]; ring,
      Real.mul_rpow (by norm_num) hp.le]
  have hExp : (p ^ a) ^ 2 * p ^ b = p ^ (2 * a + b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    congr 1
    norm_num [mul_comm]
  have hPow : (δ ^ q) ^ 2 = δ ^ (2 * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    norm_num [mul_comm]
  calc
    (D : ℝ) * (16 * δ / s) ^ b = (D : ℝ) * ((16 : ℝ) ^ b * p ^ b) := by rw [hShape]
    _ ≤ (D : ℝ) * ((16 : ℝ) ^ b * p ^ b) * (2 * (L : ℝ) * p ^ a) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hSquare
    _ = 4 * (16 : ℝ) ^ b * ((D : ℝ) * (L : ℝ) ^ 2) * p ^ (2 * a + b) := by
      rw [← hExp]
      ring
    _ ≤ 4 * (16 : ℝ) ^ b * ((C : ℝ) ^ 2 * 2) * p ^ (2 * a + b) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCount' (by positivity)) (by positivity)
    _ ≤ 4 * (16 : ℝ) ^ b * ((C : ℝ) ^ 2 * 2) * δ ^ (2 * q) := by
      exact mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = _ := by rw [← hPow]; ring

/-- At one scale, the direction content is bounded by a constant times
the square of the cost of the balls. The power inequality is obtained
by choosing the separation as a fixed small power of the ball radius.
Molter–Rela, arXiv:1009.0481, Theorem 4.3, single-scale bound. -/
theorem molterRela_singleScale_directionContent {B : Type*}
    (J : Set PlanePoint) (hJ : TotallyBounded J) (C : Finset B)
    (base : PlanePoint → PlanePoint) (X : PlanePoint → Set PlanePoint)
    (center : B → PlanePoint) (a b q δ s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hδ : 0 < δ) (hs : 2 * δ ≤ s)
    (hUnit : ∀ e ∈ J, ‖e‖ = 1)
    (hLine : ∀ e ∈ J, X e ⊆ lineCarrier (base e) e)
    (hCover : ∀ e ∈ J, X e ⊆ ⋃ i ∈ C, Metric.ball (center i) δ)
    (hLarge : ∀ e ∈ J, 2 * (ENNReal.ofReal (2 * s)) ^ a <
      molterRelaHausdorffContent PlanePoint a (X e))
    (hRatio : 2 ≤ (s / δ) ^ a)
    (hPower : (δ / s) ^ (2 * a + b) ≤ δ ^ (2 * q)) :
    molterRelaHausdorffContent PlanePoint b J ≤
      ENNReal.ofReal (8 * (16 : ℝ) ^ b) *
        ((C.card : ℝ≥0∞) * (ENNReal.ofReal δ) ^ q) ^ 2 := by
  let μ := molterRelaHausdorffContent PlanePoint a
  let ν := molterRelaHausdorffContent PlanePoint b
  let T : ℝ := (s / δ) ^ a
  let L : ℕ := ⌊T⌋₊
  let weight : ℝ≥0∞ := (ENNReal.ofReal (2 * δ)) ^ a
  let near : ℝ≥0∞ := (ENNReal.ofReal (2 * s)) ^ a
  have hspos : 0 < s := (show 0 < 2 * δ by positivity).trans_le hs
  have hT : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 2).trans hRatio
  have hflo := Nat.floor_le hT
  have hhi := Nat.lt_floor_add_one T
  have hLlo : T / 2 ≤ (L : ℝ) := by linarith only [hRatio, hhi]
  have hBound (x : PlanePoint) (r : ℝ) : μ (Metric.ball x r) ≤ (ENNReal.ofReal (2 * r)) ^ a :=
    (measure_mono Metric.ball_subset_closedBall).trans
      (molterRelaHausdorffContent_closedBall_le a ha x r)
  have hMultiplication : (L : ℝ≥0∞) * weight ≤ near := by
    have hMul := mul_le_mul_of_nonneg_right hflo (Real.rpow_nonneg (by positivity : 0 ≤ 2 * δ) a)
    have hEq : T * (2 * δ) ^ a = (2 * s) ^ a := by
      rw [← Real.mul_rpow (div_pos hspos hδ).le (by positivity)]
      have heq : s / δ * (2 * δ) = 2 * s := by
        calc
          _ = 2 * (s / δ * δ) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hδ.ne']
      rw [heq]
    have hReal := ENNReal.ofReal_le_ofReal (hMul.trans_eq hEq)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * δ) ha,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * s) ha] at hReal
    exact hReal
  obtain ⟨D, hDcover, hDcount⟩ := molterRela_direction_cover_of_fiber_content
    J hJ base X μ C center δ s weight near L hδ hs hUnit hLine hCover
    (fun i _ => hBound (center i) δ) (fun _ _ x _ => hBound x s) (by
      intro e he
      exact (add_le_add (le_rfl : near ≤ near) hMultiplication).trans_lt (by
        rw [← two_mul]
        exact hLarge e he))
  have hCost : ν J ≤ (D.card : ℝ≥0∞) * (ENNReal.ofReal (16 * δ / s)) ^ b := by
    have hEq : 2 * (8 * δ / s) = 16 * δ / s := by ring
    calc
      ν J ≤ ν (⋃ e ∈ D, Metric.closedBall e (8 * δ / s)) := measure_mono hDcover
      _ ≤ ∑ e ∈ D, ν (Metric.closedBall e (8 * δ / s)) := measure_biUnion_finset_le D _
      _ ≤ ∑ _e ∈ D, (ENNReal.ofReal (16 * δ / s)) ^ b := by
        apply Finset.sum_le_sum
        intro e _
        rw [← hEq]
        exact molterRelaHausdorffContent_closedBall_le b hb e (8 * δ / s)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hCost.trans ?_
  have hh := ENNReal.ofReal_le_ofReal
    (molterRela_count_power_bound a b q δ s hδ hspos D.card C.card L hLlo hDcount hPower)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg D.card), ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 16 * δ / s) hb,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (16 : ℝ) ^ b),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (C.card : ℝ) * δ ^ q),
    ENNReal.ofReal_mul (Nat.cast_nonneg C.card), ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_rpow_of_nonneg hδ.le hq] at hh
  exact hh

end Kolmogorov.PointToSet
