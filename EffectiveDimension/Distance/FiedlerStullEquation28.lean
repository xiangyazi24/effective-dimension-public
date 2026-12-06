/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem32
import EffectiveDimension.Projections.ProjectionPrecisionLimits

/-!
# Fiedler--Stull (2309.11701), display (28)

In the proof of Theorem 32 the partition of `[1, r]` has total yellow length `L`, and (28)
asserts

  `K^{A,x}_r(|x - y|) ≥ max{L + ρ (r - L), d r - L} - ε r`,

with `ρ = d(2D - d - 1)/(D² + D - Dd - 1)`. The partition is the one built in Section 4.3, so
`L` is its yellow length; the library's partition invariant provides `L` as an existential
witness (`fiedlerStull_tealPartition_sum`).

* `fiedlerStull2309_equation28_capped`: (28) with the exact rate `min 1 ρ`, no slack
  parameter `κ`, and the printed `max`.
* `fiedlerStull2309_equation28`: (28) as printed, with the uncapped `ρ`, for the yellow length
  `L` produced by the partition (an existential witness). It holds in every regime of `(d, D)`.
* `fiedlerStull2309_equation28_uncapped_obstruction`: for `ρ > 1` the uncapped right side
  exceeds `r` once `L ≤ (1 - δ) r`, and `K^B_r ≤ (1 + γ) r` eventually; so (28) cannot hold
  with the uncapped rate for a prescribed yellow length below `(1 - δ) r`.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open Filter

noncomputable section

/-- Fiedler--Stull (2309.11701), display (28), with the exact rate `min {1, ρ}`: the same
yellow length `L` bounds the distance complexity from below by both `L + min{1,ρ}(r - L)` and
`d r - L`, up to `ε r`. -/
theorem fiedlerStull2309_equation28_capped (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ L : ℝ, 0 ≤ L ∧ L ≤ r ∧
      max (L + min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) * ((r : ℝ) - L))
          (d * r - L) - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  have hD : 0 < D := by linarith
  have hc1 := fiedlerStullC_lt_one hd hdD
  have hden : D * (1 - (fiedlerStullC d D - 0)) ≠ 0 :=
    mul_ne_zero hD.ne' (by linarith)
  have hG : ContinuousAt (fun κ : ℝ => fiedlerStullGrowth d D (fiedlerStullC d D - κ)) 0 := by
    unfold fiedlerStullGrowth
    exact ContinuousAt.div (f := fun κ : ℝ => d - (d + 1 - D) * (fiedlerStullC d D - κ))
      (g := fun κ : ℝ => D * (1 - (fiedlerStullC d D - κ))) (by fun_prop) (by fun_prop) hden
  have hg : ContinuousAt
      (fun κ : ℝ => min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))) 0 :=
    continuousAt_const.min hG
  have hg0 : min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - 0)) =
      min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) := by
    simp only [sub_zero, fiedlerStullGrowth_C hd hdD]
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hg (ε / 4) (by positivity)
  have hgap : 0 < fiedlerStullC d D - fiedlerStullC2 d D := by
    have := fiedlerStullC2_lt_C hd hdD hD2
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2) :=
    ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min (by positivity) (by positivity)
  have hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D := by
    have := min_le_right (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2)
    rw [hκdef]
    linarith
  have hκη : dist κ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hκ, hκdef]
    have := min_le_left (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2)
    linarith
  have hq := hball hκη
  simp only [Real.dist_eq] at hq
  rw [hg0] at hq
  have hq' : min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) ≤
      min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) + ε / 4 := by
    have := (abs_lt.mp hq).1
    linarith
  obtain ⟨R₁, h₁⟩ := fiedlerStull_theorem32_pair A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx
    hdimy hDimy hκ hκgap (ε / 4) (by positivity)
  obtain ⟨R₂, h₂⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    (b := d - ε / 4)
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hdimy)
  refine ⟨max R₁ R₂, fun r hr => ?_⟩
  obtain ⟨L, hL0, hLr, hK1, hK2⟩ := h₁ r r (le_of_max_le_left hr) le_rfl .refl
  simp only [sub_self, zero_add] at hK1 hK2
  have hF := h₂ r (le_of_max_le_right hr)
  unfold pinnedDistancePrecisionProfile at hK1
  refine ⟨L, hL0, hLr, ?_⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrL : 0 ≤ (r : ℝ) - L := sub_nonneg.mpr hLr
  have hprod := mul_le_mul_of_nonneg_right hq' hrL
  have hLr' : ε / 4 * ((r : ℝ) - L) ≤ ε / 4 * r := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmax : max (L + min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) * ((r : ℝ) - L))
      (d * r - L) ≤ (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) +
        ε * r := by
    apply max_le
    · nlinarith [hprod, hLr', hK2, mul_nonneg hε.le hr0]
    · nlinarith [hF, hK1, mul_nonneg hε.le hr0]
  linarith

/-- Fiedler--Stull (2309.11701), display (28) **as printed**, with the uncapped
`ρ = d(2D - d - 1)/(D² + D - Dd - 1)`: for every large `r` there is a yellow length `L`
(the one the partition provides) with
`K^{A,x}_r(|x - y|) ≥ max{L + ρ (r - L), d r - L} - ε r`. -/
theorem fiedlerStull2309_equation28 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ L : ℝ, 0 ≤ L ∧ L ≤ r ∧
      max (L + (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) * ((r : ℝ) - L))
          (d * r - L) - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  obtain ⟨R, hR⟩ := fiedlerStull2309_equation28_capped A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx
    hDimx hdimy hDimy ε hε
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨L, hL0, hLr, hK⟩ := hR r hr
  by_cases hρ : d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) ≤ 1
  · rw [min_eq_right hρ] at hK
    exact ⟨L, hL0, hLr, hK⟩
  · push Not at hρ
    rw [min_eq_left hρ.le] at hK
    refine ⟨r, Nat.cast_nonneg r, le_rfl, ?_⟩
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hd2 : d ≤ 2 := hdD.trans hD2
    have h1 := le_max_left (L + 1 * ((r : ℝ) - L)) (d * r - L)
    have h2 : max (↑r + d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) * ((r : ℝ) - r))
        (d * r - r) ≤ r := by
      apply max_le
      · simp
      · nlinarith
    linarith

/-- For `ρ > 1` the uncapped right side of (28) cannot hold for a prescribed yellow length
`L ≤ (1 - δ) r`: it exceeds `r + (ρ - 1) δ r`, while `K^B_r(z) ≤ (1 + γ) r` eventually. -/
theorem fiedlerStull2309_equation28_uncapped_obstruction (B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin 1)) {ρ δ : ℝ} (hρ : 1 < ρ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ L : ℝ, 0 ≤ L → L ≤ (1 - δ) * r →
      (precisionComplexityNat (euclideanPresentation 1) B z (dyadicRadius r) : ℝ) <
        L + ρ * ((r : ℝ) - L) - ε * r := by
  refine ⟨(ρ - 1) * δ / 2, by nlinarith, ?_⟩
  have hγ : 0 < (ρ - 1) * δ / 4 := by nlinarith
  have hup : (staticPointDimensions (euclideanPresentation 1) B z).2 <
      ENNReal.ofReal (1 + (ρ - 1) * δ / 4) := by
    refine lt_of_le_of_lt (euclidean_upper_relative_dimension_le_ambient 1 B z) ?_
    rw [Nat.cast_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (precisionDyadic_eventually_le_of_upperDimension_lt
    (euclideanPresentation 1) B z hup)
  refine ⟨max N 1, fun r hr L hL0 hL => ?_⟩
  have hrN : N ≤ r := le_of_max_le_left hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_of_max_le_right hr
  have h1 := hN r hrN
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ.le) (sub_nonneg.mpr hL), mul_pos hγ (by linarith : (0 : ℝ) < r)]

end

end Kolmogorov.PointToSet
