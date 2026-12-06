/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapParameter
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Line.CoarseRefinement

namespace Kolmogorov.PointToSet

open EffectiveDimension.StullLemma12 (rationalPoint)

open scoped ENNReal

noncomputable section

/-- At the same fine precision, nearby points transfer advised
complexity by a planar dyadic menu, with the same advice string. -/
theorem pinned28AdvisedComplexity_le_nearby
    (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (y z : PlanePoint) (s r : ℕ),
        s ≤ r → dist z y ≤ dyadicRadius s →
        (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
          2 * ((r : ℝ) - s) + pinned28Log C r := by
  obtain ⟨c, hc⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode
    2 (by decide) A 2
  refine ⟨|c|, abs_nonneg _, ?_⟩
  intro σ y z s r hsr hz
  obtain ⟨q, hq, hqk⟩ := stull_initialCenter_attained A z r σ
  have hqr : dist (rationalPoint q) z < dyadicRadius r := by
    simpa only [stullRadius, dyadicRadius] using hq
  have hqrs : dist (rationalEuclideanPoint q) y ≤ 2 * dyadicRadius s := by
    change dist (rationalPoint q) y ≤ _
    have htri := dist_triangle (rationalPoint q) z y
    linarith only [htri, hqr, hz, dyadicRadius_antitone hsr]
  have hcode : (oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 q) σ : ℝ) =
      advisedPrecisionComplexityNat 2 A z r σ := by
    change (oraclePrefixComplexityNat A (stullVectorCode 2 q) σ : ℝ) = _
    rw [hqk]
  have h := hc σ y q r s hsr hqrs
  rw [hcode] at h
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hmul := mul_le_mul_of_nonneg_right (le_abs_self c) hlog
  norm_num at h
  unfold pinned28Log
  linarith only [h, hmul, le_abs_self c]

/-- Very near competitors already satisfy the decoder's lower
inequality. The circularity and coarse-ball conditions are not needed
on this branch. The dyadic precision s may differ from r by at most
εr/4; in particular this covers the logarithmic-width endpoint zone. -/
theorem pinned28CapSeparation_of_nearby
    (d : ℝ) (A : Set ℕ) (y : PlanePoint) (hd : 1 < d) (h3 : PinnedConditionC3 d A y)
    (ε : ℚ) (hε : 0 < ε) (hεsmall : ε < 1 / 40) :
    ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → s ≤ r → (r : ℝ) - s ≤ (ε : ℝ) * (r : ℝ) / 4 →
      ∀ z : PlanePoint, z ≠ y → dist z y ≤ dyadicRadius s →
      let η := pinned28CapParameter d ε r
      let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
      (η : ℝ) * (r : ℝ) + min ((ε : ℝ) * (r : ℝ))
        ((r : ℝ) + Real.logb 2 (dist z y) - (ε : ℝ) * (r : ℝ)) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) := by
  have hε' : (ε : ℝ) > 0 := by exact_mod_cast hε
  have hεs : (ε : ℝ) < 1 / 40 := by
    have h : (ε : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr hεsmall
    norm_num at h ⊢
    exact h
  let a := ((d + 1) / 2) - 4 * (ε : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have had : a < d := by dsimp [a]; linarith
  have hdim : ENNReal.ofReal a < (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha |>.mpr had).trans_le h3
  obtain ⟨NS,hNS⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A y hdim
  obtain ⟨cP,hcP,hP⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨cG,hcG,hG⟩ := pinned28AdvisedComplexity_le_nearby A
  obtain ⟨NL,hNL⟩ := pinnedLemma31LogAbsorption_proved
    (cP + cG) (cP + cG) ((ε : ℝ)/4)
    (add_nonneg hcP hcG) (add_nonneg hcP hcG) (by positivity)
  refine ⟨max 1 (max NS NL), ?_⟩
  intro r s hr hsr hs z hzy hz η σ
  have hrpos : 0 < r := by omega
  obtain ⟨hη, _, hηtop⟩ := pinned28CapParameter_bounds d ε r hd hεsmall hrpos
  change 0 ≤ η at hη
  change (η : ℝ) * (r : ℝ) ≤ a * (r : ℝ) at hηtop
  have hsat : (η : ℝ) * (r : ℝ) ≤ pinned28PointK A y r :=
    hηtop.trans (hNS r (by omega))
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hpr := (hP (η : ℝ) hη' r).2 r le_rfl
  change |(advisedPrecisionComplexityNat 2 A y r σ : ℝ) -
    min ((η : ℝ) * (r : ℝ)) (pinned28PointK A y r)| ≤ pinned28Log cP r at hpr
  rw [min_eq_left hsat] at hpr
  have hpl := (abs_le.mp hpr).1
  have hg := hG σ y z s r hsr hz
  have hlogdist : Real.logb 2 (dist z y) ≤ -(s : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (dist_pos.mpr hzy) hz
    unfold dyadicRadius at h
    rw [Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    simpa only [mul_neg, mul_one] using h
  have hL := hNL r (by omega)
  have hmin := min_le_right ((ε : ℝ) * (r : ℝ))
    ((r : ℝ) + Real.logb 2 (dist z y) - (ε : ℝ) * (r : ℝ))
  simp only [pinned28Log, add_mul] at hpl hg hL
  linarith only [hs, hpl, hg, hlogdist, hL, hmin]

end

end Kolmogorov.PointToSet
