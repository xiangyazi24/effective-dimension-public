/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanTubeStrip

/-! # A uniform all-radius Frostman strip seed -/

namespace Kolmogorov.PointToSet

open Metric MeasureTheory Set
open scoped ENNReal NNReal

/-- A boundedly supported planar Frostman measure of exponent `p > 1`
has a strip estimate at exponent `p - 1`, uniform in both the pin and the
unit direction and valid at every positive half-width. No global finiteness
assumption is needed: the Frostman bound on the ball of radius `R+1`
controls the total mass. -/
theorem FrostmanBallBound.pinLineTube_le_all_radii
    {μ : Measure PlanePoint} {p : ℝ≥0} {C R : ℝ}
    (hμ : FrostmanBallBound μ p C) (hp : 1 < p)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      μ (pinLineTube x e r) ≤ ENNReal.ofReal (K * r ^ ((p : ℝ) - 1)) := by
  let L : ℝ := (2 * R + 7) * (C * 2 ^ (p : ℝ))
  let M : ℝ := C * (R + 1) ^ (p : ℝ)
  have hC := hμ.constant_pos
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨max L M, hM.trans_le (le_max_right _ _), ?_⟩
  intro x e he r hr
  by_cases hsmall : r ≤ 1
  · refine (hμ.pinLineTube_le hR hsupp x e he hr hsmall).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left L M) (Real.rpow_nonneg hr.le _))
  · have hall : μ univ ≤ μ (ball (0 : PlanePoint) (R + 1)) := by
      apply measure_mono_ae
      filter_upwards [hsupp] with y hy _
      exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hrpow : 1 ≤ r ^ ((p : ℝ) - 1) :=
      Real.one_le_rpow (le_of_not_ge hsmall) (sub_nonneg.mpr hp'.le)
    calc
      μ (pinLineTube x e r) ≤ μ univ := measure_mono (subset_univ _)
      _ ≤ μ (ball (0 : PlanePoint) (R + 1)) := hall
      _ ≤ ENNReal.ofReal M := hμ.bound 0 _ (by positivity)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * r ^ ((p : ℝ) - 1) := mul_le_mul_of_nonneg_left hrpow hM.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right L M) (Real.rpow_nonneg hr.le _))

/-- The same constant also controls every dominated measure. In particular,
one can restrict the target measure without enlarging the strip constant,
and restrict the set of pins and directions arbitrarily. -/
theorem FrostmanBallBound.pinLineTube_le_all_radii_of_le
    {μ : Measure PlanePoint} {p : ℝ≥0} {C R : ℝ}
    (hμ : FrostmanBallBound μ p C) (hp : 1 < p)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ ν : Measure PlanePoint, ν ≤ μ →
      ∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (pinLineTube x e r) ≤ ENNReal.ofReal (K * r ^ ((p : ℝ) - 1)) := by
  obtain ⟨K, hK, h⟩ := hμ.pinLineTube_le_all_radii hp hR hsupp
  exact ⟨K, hK, fun _ hν x e he r hr =>
    (Measure.le_iff'.mp hν _).trans (h x e he r hr)⟩

end Kolmogorov.PointToSet
