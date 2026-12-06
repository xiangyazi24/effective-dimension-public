/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Distance.PinnedTheorem28Limit

/-! Lutz–Stull §4.1: lower information after conditioning on a finite name
of the retained coordinates. Two omitted coordinates are placed first. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

private theorem deletion_log_over_precision_zero :
    Tendsto (fun r : ℕ => Real.logb 2 ((r : ℝ) + 2) / (r : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have H := (Real.tendsto_pow_logb_div_mul_add_atTop
    (b := 2) 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, pow_one, one_mul,
    add_neg_cancel_right] using H

private theorem deletion_log_absorbed (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      C * Real.logb 2 ((r : ℝ) + 2) + C ≤ ε * (r : ℝ) := by
  have hnat : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hnat
  have ht : Tendsto
      (fun r : ℕ => C * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) +
        C * (r : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using (deletion_log_over_precision_zero.const_mul C).add (hinv.const_mul C)
  filter_upwards [ht.eventually_lt_const hε, eventually_ge_atTop (1 : ℕ)] with r hr h1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast h1
  apply le_of_lt
  apply (div_lt_iff₀ hr0).mp
  convert hr using 1
  ring

/-- Same-scale finite conditional information in the two omitted coordinates.
Here `n` is the positive number of retained coordinates. The required
joint lower dimension is `n+1`, i.e. one less than the ambient dimension.
This does not use an oracle for the exact retained coordinates. -/
theorem directionDeletion_eventually_ge {n : ℕ} (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin n))
    (hy : ∀ j : Fin n, y j ∈ Set.Icc (-1 : ℝ) 1)
    (hd : ((n + 1 : ℕ) : ℝ≥0∞) ≤
      (staticPointDimensions (euclideanPresentation (2+n)) A (euclideanAppend x y)).1)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ r : ℕ in atTop, (1-γ) * (r : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 n (by decide) hn A x y r r : ℝ) := by
  obtain ⟨C, hC, hbox⟩ := euclidean_box_precision_upper n A
  obtain ⟨c, hc⟩ := euclideanPointChain_bounded_condition 2 n (by decide) hn A
  have hs : ENNReal.ofReal ((n : ℝ) + 1 - γ / 2) < ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation (2+n)) A (euclideanAppend x y) (hs.trans_le hd)
  let D := max (C + 18) (C + c)
  filter_upwards [eventually_ge_atTop N, deletion_log_absorbed D (show 0 < γ / 2 by positivity)]
    with r hr herror
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith [show 0 ≤ (r : ℝ) by positivity])
  have herror' : (C + 18) * Real.logb 2 ((r : ℝ) + 2) + (C + c) ≤
      (γ / 2) * (r : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
      (le_max_right _ _)).trans herror
  linarith only [hN r hr, hbox y hy r, (hc x y hy r).1, herror']

/-- Same slope for the canonical finite dyadic grid condition. The target
is also a canonical dyadic code; this is not conditioning on a real oracle. -/
theorem directionDeletion_coarseGrid_eventually_ge {n : ℕ} (hn : 0 < n)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin n))
    (hy : ∀ j : Fin n, y j ∈ Set.Icc (-1 : ℝ) 1)
    (hd : ((n + 1 : ℕ) : ℝ≥0∞) ≤
      (staticPointDimensions (euclideanPresentation (2+n)) A (euclideanAppend x y)).1)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ r : ℕ in atTop, (1-γ) * (r : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 (realDyadicGrid x r))
        (rationalEuclideanVectorCode n (realDyadicGrid y r)) : ℝ) := by
  obtain ⟨c, hc⟩ :=
    conditionalPrecisionComplexityNat_le_coarseGridConditional 2 n (by decide) hn A
  let D := max 8 c
  filter_upwards [directionDeletion_eventually_ge hn A x y hy hd
      (show 0 < γ / 2 by positivity) (show γ / 2 < 1 by linarith),
    deletion_log_absorbed D (show 0 < γ / 2 by positivity)] with r hcond herror
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [show 0 ≤ (r : ℝ) by positivity])
  have herror' : 8 * Real.logb 2 ((r : ℝ) + 2) + c ≤ (γ / 2) * (r : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
      (le_max_right _ _)).trans herror
  linarith only [hcond, hc x y r, herror']

/-- In ambient dimension two there are no retained coordinates.
The finite information bound is then the plain grid-complexity bound.
Lutz–Stull, Section 4.1, empty retained block. -/
theorem directionDeletion_planar_coarseGrid_eventually_ge (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hd : (1 : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ r : ℕ in atTop, (1-γ) * (r : ℝ) ≤
      (oracleComplexity A (rationalEuclideanVectorCode 2 (realDyadicGrid x r)) : ℝ) := by
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  have hs : ENNReal.ofReal (1 - γ / 2) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A x (hs.trans_le hd)
  let D := max 4 c
  filter_upwards [eventually_ge_atTop N,
    deletion_log_absorbed D (show 0 < γ / 2 by positivity)] with r hr he
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [show 0 ≤ (r : ℝ) by positivity])
  have he' : 4 * Real.logb 2 ((r : ℝ) + 2) + c ≤ (γ / 2) * (r : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
      (le_max_right _ _)).trans he
  linarith only [hN r hr, (hc x r).1, he']

end Kolmogorov.PointToSet
