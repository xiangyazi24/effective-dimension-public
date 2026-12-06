/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

private theorem planar_distance_squared (p q : PlanePoint) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private theorem nonnegative_square_injective {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 = b^2) : a = b :=
  le_antisymm ((sq_le_sq₀ ha hb).mp h.le) ((sq_le_sq₀ hb ha).mp h.ge)

private theorem horizontal_pin_distance (x y : PlanePoint)
    (hx₀ : x 0 = y 0 + 1) (hx₁ : x 1 = y 1) :
    dist x y = 1 := by
  apply nonnegative_square_injective dist_nonneg (by norm_num)
  rw [planar_distance_squared, hx₀, hx₁]
  ring

private theorem unit_circle_chord (x y : PlanePoint)
    (hx₀ : x 0 = y 0 + 1) (hx₁ : x 1 = y 1)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ z : PlanePoint, y ≠ z ∧ dist y z = d ∧ dist x y = dist x z := by
  have hd₂ : d^2 ≤ (1 : ℝ)^2 :=
    (sq_le_sq₀ hd.le (by norm_num)).mpr hd₁
  have hrad : 0 ≤ d^2 - d^4/4 := by
    have h := mul_nonneg (sq_nonneg d)
      (show 0 ≤ 1-d^2/4 by linarith only [hd₂])
    nlinarith only [h]
  let v : ℝ := Real.sqrt (d^2-d^4/4)
  have hv : v^2 = d^2-d^4/4 := Real.sq_sqrt hrad
  let z : PlanePoint := WithLp.toLp 2 ![y 0+d^2/2, y 1+v]
  have hz₀ : z 0 = y 0+d^2/2 := rfl
  have hz₁ : z 1 = y 1+v := rfl
  have hyz : dist y z = d := by
    apply nonnegative_square_injective dist_nonneg hd.le
    rw [planar_distance_squared, hz₀, hz₁]
    calc
      (y 0-(y 0+d^2/2))^2 + (y 1-(y 1+v))^2 =
          d^4/4 + v^2 := by ring
      _ = d^2 := by rw [hv]; ring
  have hxz : dist x z = 1 := by
    apply nonnegative_square_injective dist_nonneg (by norm_num)
    rw [planar_distance_squared, hx₀, hx₁, hz₀, hz₁]
    calc
      (y 0+1-(y 0+d^2/2))^2 + (y 1-(y 1+v))^2 =
          (1-d^2/2)^2 + v^2 := by ring
      _ = (1 : ℝ)^2 := by rw [hv]; ring
  have hne : y ≠ z := by
    intro he
    rw [he, dist_self] at hyz
    exact hd.ne' hyz.symm
  exact ⟨z, hne, hyz, (horizontal_pin_distance x y hx₀ hx₁).trans hxz.symm⟩

private theorem coarse_complexity_nearby (y : PlanePoint) :
    ∃ B : ℕ, ∀ z : PlanePoint, dist y z ≤ dyadicRadius 2 →
      precisionComplexityNat (euclideanPresentation 2) ∅ z
        (dyadicRadius 1) ≤ B := by
  let i := euclideanPointIndex y 2
  let B := oracleNatComplexity ∅ (euclideanCanonicalIndex 2 i)
  refine ⟨B, fun z hz => ?_⟩
  have hi : dist ((euclideanPresentation 2).ι i) y < dyadicRadius 2 :=
    euclideanPointIndex_spec y 2
  have hstep : dyadicRadius 2 + dyadicRadius 2 = dyadicRadius 1 := by
    norm_num [dyadicRadius]
  have hnear : dist ((euclideanPresentation 2).ι i) z < dyadicRadius 1 :=
    calc
      dist ((euclideanPresentation 2).ι i) z ≤
          dist ((euclideanPresentation 2).ι i) y + dist y z :=
        dist_triangle _ _ _
      _ < dyadicRadius 2 + dyadicRadius 2 := add_lt_add_of_lt_of_le hi hz
      _ = dyadicRadius 1 := hstep
  exact euclideanPrecisionComplexity_le_canonical ∅ 2 z 1 i hnear

private theorem coarse_projection_penalty (x : PlanePoint) :
    ∃ B : ℕ, ∀ u : EuclideanSpace ℝ (Fin 3),
      conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
        ∅ x u 0 0 ≤ B := by
  obtain ⟨c, hc⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat
    2 3 (by decide) (by decide) (∅ : Set ℕ)
  exact ⟨precisionComplexityNat (euclideanPresentation 2) ∅ x
    (dyadicRadius 0) + c, fun u => hc x u 0⟩

private theorem exists_unbounded_planar_precision :
    ∃ y : PlanePoint, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      (k : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2)
        ∅ y (dyadicRadius k) : ℝ) := by
  have hvol : (volume : Measure PlanePoint) ≠ 0 := by
    intro hzero
    have hmass : (volume : Measure PlanePoint) (Metric.ball 0 1) = 0 := by
      rw [hzero]
      simp
    rw [EuclideanSpace.volume_ball_fin_two] at hmass
    exact (mul_ne_zero
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1)).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne') hmass
  let : NeBot (ae (volume : Measure PlanePoint)) := ae_neBot.mpr hvol
  obtain ⟨y, hy⟩ := (euclidean_ae_full_relative_dimension 2 (∅ : Set ℕ)).exists
  have hdim : ENNReal.ofReal (1 : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) ∅ y).1 := by
    rw [hy]
    norm_num
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) ∅ y hdim
  refine ⟨y, N, fun k hk => ?_⟩
  simpa only [one_mul] using hN k hk

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemma 30, p. 21:
retaining the exact chord separation precision while clamping the
negative precision difference to zero does not give a valid information
inequality. One pin and one target work against every proposed
logarithmic error constant, using arbitrarily close distinct competitors
on the same unit circle. This refutes that clamped extension, not the
annular-domain formulation of the chord lemma. -/
theorem fs2309_lemma30_clamped_counterexample :
    ∃ x y : PlanePoint, x ≠ y ∧
      ∀ C : ℝ, ∃ (k : ℕ) (z : PlanePoint), 1 < k ∧ y ≠ z ∧
        dist y z = dyadicRadius k ∧ dist x y = dist x z ∧
        let u := euclideanAppend
          (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
          (pinnedChordDirection y z)
        (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius 1) : ℝ) +
          (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
            ∅ x u 0 0 : ℝ) + C * Real.logb 2 3 + C <
        (precisionComplexityNat (euclideanPresentation 2) ∅ y (dyadicRadius k) : ℝ) := by
  obtain ⟨y, N, hN⟩ := exists_unbounded_planar_precision
  let x : PlanePoint := WithLp.toLp 2 ![y 0+1, y 1]
  have hx₀ : x 0 = y 0+1 := rfl
  have hx₁ : x 1 = y 1 := rfl
  have hxy : x ≠ y := by
    intro he
    have hd := horizontal_pin_distance x y hx₀ hx₁
    rw [he, dist_self] at hd
    norm_num at hd
  obtain ⟨B, hB⟩ := coarse_complexity_nearby y
  obtain ⟨D, hD⟩ := coarse_projection_penalty x
  refine ⟨x, y, hxy, fun C => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt
    ((B : ℝ) + (D : ℝ) + C * Real.logb 2 3 + C)
  let k := max 2 (max N j)
  have hk₂ : 2 ≤ k := le_max_left _ _
  have hkN : N ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkj : j ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hkj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkj
  have hrad : dyadicRadius k ≤ dyadicRadius 2 := dyadicRadius_antitone hk₂
  have hrad₁ : dyadicRadius k ≤ 1 := by
    exact hrad.trans (by norm_num [dyadicRadius])
  obtain ⟨z, hyz, hz, hcircle⟩ := unit_circle_chord x y hx₀ hx₁
    (dyadicRadius_pos k) hrad₁
  have hcoarse : (precisionComplexityNat (euclideanPresentation 2) ∅ z
      (dyadicRadius 1) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hB z (hz.le.trans hrad)
  let u := euclideanAppend
    (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
    (pinnedChordDirection y z)
  have hpenalty : (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
      ∅ x u 0 0 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hD u
  refine ⟨k, z, by omega, hyz, hz, hcircle, ?_⟩
  change (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius 1) : ℝ) +
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
        ∅ x u 0 0 : ℝ) + C * Real.logb 2 3 + C <
    (precisionComplexityNat (euclideanPresentation 2) ∅ y (dyadicRadius k) : ℝ)
  linarith only [hcoarse, hpenalty, hj, hkj', hN k hkN]

end

end Kolmogorov.PointToSet
