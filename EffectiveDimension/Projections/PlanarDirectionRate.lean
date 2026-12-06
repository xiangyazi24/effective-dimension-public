/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.PlanarOptimalSlope

/-! # Directional information at every scale in the plane -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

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

private theorem planar_coarseGrid_eventually_ge (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin 2))
    {b cRate : ℝ} (hbc : b < cRate)
    (hd : ENNReal.ofReal cRate < (staticPointDimensions (euclideanPresentation 2) A x).1) :
    ∀ᶠ r : ℕ in atTop, b * (r : ℝ) ≤
      (oracleComplexity A (rationalEuclideanVectorCode 2 (realDyadicGrid x r)) : ℝ) := by
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A x hd
  let D := max 4 c
  filter_upwards [eventually_ge_atTop N,
    deletion_log_absorbed D (show 0 < cRate - b by linarith)] with r hr he
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [show 0 ≤ (r : ℝ) by positivity])
  have he' : 4 * Real.logb 2 ((r : ℝ) + 2) + c ≤ (cRate - b) * (r : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
      (le_max_right _ _)).trans he
  linarith only [hN r hr, (hc x r).1, he']

private theorem sphereOmittedPair_plane_eq_self (v : EuclideanSpace ℝ (Fin (2+0))) :
    sphereOmittedPair (n := 0) v = v := by
  ext i
  rfl

/-- Lower effective dimension in each permuted direction gives a common
finite coded slope at all scales in the plane. -/
theorem planar_directionSlope_of_permutedDimension
    (B : Set ℕ) (e : EuclideanSpace ℝ (Fin 2)) {b cRate : ℝ}
    (hb1 : b ≤ 1) (hbc : b < cRate)
    (hdim : ∀ π : Equiv.Perm (Fin 2),
      ENNReal.ofReal cRate < (staticPointDimensions (euclideanPresentation 2) B
        (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e)).1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (π : Equiv.Perm (Fin 2)) (u : ℕ),
      let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
      b * (u : ℝ) - D ≤
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair (n := 0) v) u))
          (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) v) u)) : ℝ) := by
  let v (π : Equiv.Perm (Fin 2)) :=
    LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
  let G := rationalEuclideanVectorCode 0 (fun j : Fin 0 => Fin.elim0 j)
  obtain ⟨c,hc⟩ := oracle_condition_map_le B (fun _ : BitString => G) (Computable.const G)
  have hEvent (π : Equiv.Perm (Fin 2)) :
      ∀ᶠ u : ℕ in atTop, b * (u : ℝ) ≤
        (oracleComplexity B (rationalEuclideanVectorCode 2 (realDyadicGrid (v π) u)) : ℝ) :=
    planar_coarseGrid_eventually_ge B (v π) hbc (hdim π)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hEvent)
  refine ⟨(N : ℝ) + (c : ℝ), by positivity, ?_⟩
  intro π u
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid (v π) u)
  have hG : rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) (v π)) u) = G := by
    congr 1
    funext j
    exact Fin.elim0 j
  change _ ≤ (oraclePrefixComplexityNat B
    (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair (n := 0) (v π)) u))
    (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock (n := 0) (v π)) u)) : ℝ)
  rw [sphereOmittedPair_plane_eq_self, hG]
  change _ ≤ (oraclePrefixComplexityNat B X G : ℝ)
  have hc' : (oracleComplexity B X : ℝ) ≤ (oraclePrefixComplexityNat B X G : ℝ) + (c : ℝ) := by
    exact_mod_cast hc X []
  by_cases hu : N ≤ u
  · linarith only [hN u hu π, hc', Nat.cast_nonneg (α := ℝ) N]
  · have hlt : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hu)
    have h0 : (0 : ℝ) ≤ oraclePrefixComplexityNat B X G := Nat.cast_nonneg _
    nlinarith only [hlt, h0, mul_nonneg (sub_nonneg.mpr hb1) (Nat.cast_nonneg (α := ℝ) u),
      Nat.cast_nonneg (α := ℝ) c]

end Kolmogorov.PointToSet
