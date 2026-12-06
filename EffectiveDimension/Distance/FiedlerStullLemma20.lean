/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakLemmaNine
import EffectiveDimension.Line.CoarseRefinement
import EffectiveDimension.Line.LocalizedEnumerationInformation

namespace Kolmogorov.PointToSet

open scoped Computability
open EffectiveDimension.StullLemma12 (rationalPoint)

/-- Fiedler–Stull (2408.00889), Lemma 20: the mixed self-conditional
complexity is bounded by the two-coordinate refinement cost, uniformly
over the plane. -/
private theorem lemma20_self_bound (O : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : PlanePoint) (r t : ℕ), t ≤ r →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        2 * ((r : ℝ) - t) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode
    2 (by decide) O 1
  obtain ⟨d, hd, hself⟩ := oraclePrefixComplexityNat_self_bound O
  let C := |c| + d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y r t ht
  let L := Real.logb 2 ((r : ℝ) + 2)
  let G := 2 * ((r : ℝ) - t) + C * L + C
  have hL : 0 ≤ L := capLogScale_nonneg r
  have htr : (t : ℝ) ≤ r := by exact_mod_cast ht
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr htr))
      (mul_nonneg hC hL)) hC
  have hUpper : conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      O y y r t ≤ ⌊G⌋₊ := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
    intro j hj
    let q := stullRationalCenter 2 j
    let w := stullVectorCode 2 q
    have hq : dist (rationalEuclideanPoint q) y ≤ 1 * dyadicRadius t := by
      rw [one_mul]
      exact le_of_lt (by simpa only [q, stullRationalCenter_ι, rationalEuclideanPoint] using hj)
    have hcost := hc w y q r t ht hq
    change (advisedPrecisionComplexityNat 2 O y r w : ℝ) ≤
      (oraclePrefixComplexityNat O w w : ℝ) +
        (2 : ℝ) * ((r : ℝ) - t) + c * L + c at hcost
    obtain ⟨p, hp, hmin⟩ := stull_initialCenter_attained O y r w
    refine ⟨decodeBits (stullVectorCode 2 p), ?_, ?_⟩
    · rw [stullRationalCenter_explicit_ι]
      exact hp
    · change oraclePrefixComplexityNat O
        (natBits (euclideanCanonicalIndex 2 (decodeBits (stullVectorCode 2 p))))
        (natBits (euclideanCanonicalIndex 2 j)) ≤ ⌊G⌋₊
      rw [stullRationalCenter_explicit_code, stullRationalCenter_code]
      change oraclePrefixComplexityNat O (stullVectorCode 2 p) w ≤ ⌊G⌋₊
      rw [← hmin]
      apply Nat.le_floor
      have hcl := mul_le_mul_of_nonneg_right (le_abs_self c) hL
      dsimp only [G, C]
      linarith only [hcost, hself w, hcl, le_abs_self c, mul_nonneg hd hL]
  have hcast : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      O y y r t : ℝ) ≤ (⌊G⌋₊ : ℝ) := by exact_mod_cast hUpper
  exact hcast.trans (Nat.floor_le hG)

/-- Fiedler–Stull (2408.00889), Lemma 20, and Cholak et al. (2509.05211),
Lemma 9, with fixed positive error. The logarithmic constant is chosen
before the slope, target, cap level and both precisions; there is no
lower scale threshold or slope denominator on the logarithmic term. -/
theorem fiedlerStull_lemma20 (B : Set ℕ) (x : PlanePoint)
    (ε : ℚ) (hε : 0 < ε) :
    let O := oracleJoin B (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (y : PlanePoint) (η : ℚ) (r t : ℕ),
      0 < σ → σ ≤ 1 → 0 ≤ η → t < r →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
        ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) →
      Cholak.LemmaNineSeparation B x y r t σ ε η →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
          (euclideanOne (dist x y)) y r t : ℝ) +
        3 * (ε : ℝ) * (r : ℝ) / σ +
        (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let O := oracleJoin B (pointOracle x)
  obtain ⟨c, hc, h⟩ := Cholak.cholak_lemma9 B x
  obtain ⟨N, hN⟩ := h ε hε
  obtain ⟨d, hd, hself⟩ := lemma20_self_bound O
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  let C := c / (ε : ℝ) + d + 2 * (N : ℝ)
  refine ⟨C, by positivity, ?_⟩
  intro σ y η r t hσ hσ₁ hη ht hy hs
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hdC : d ≤ C := by
    dsimp [C]
    linarith only [div_nonneg hc hε'.le, Nat.cast_nonneg (α := ℝ) N]
  have hcC : c / (ε : ℝ) ≤ C := by
    dsimp [C]
    linarith only [hd, Nat.cast_nonneg (α := ℝ) N]
  have hN' : d + 2 * (N : ℝ) ≤ C := by
    dsimp [C]
    linarith only [div_nonneg hc hε'.le]
  have hself' : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      O y y r t : ℝ) ≤ 2 * (r : ℝ) + d * L + d := by
    have hh := hself y r t ht.le
    linarith only [hh, Nat.cast_nonneg (α := ℝ) t]
  have hdist : 0 ≤ (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
      O (euclideanOne (dist x y)) y r t : ℝ) := Nat.cast_nonneg _
  have hparam : 0 ≤ (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) := Nat.cast_nonneg _
  have hlinear : 0 ≤ 3 * (ε : ℝ) * (r : ℝ) / σ := by positivity
  have hlog := mul_le_mul_of_nonneg_right hdC hL
  by_cases hr : N ≤ r
  · by_cases hslope : σ ≤ (ε : ℝ)
    · have hcharge : 2 * (r : ℝ) ≤ 3 * (ε : ℝ) * (r : ℝ) / σ := by
        apply (le_div_iff₀ hσ).2
        have h := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg (α := ℝ) r)
        have hn := mul_nonneg hε'.le (Nat.cast_nonneg (α := ℝ) r)
        nlinarith only [h, hn]
      linarith only [hself', hcharge, hlog, hdC, hdist, hparam]
    · have hlarge := hN σ y η r t hσ hσ₁ hη hr ht hy hs
      have hnonneg : 0 ≤ c * L + c := by positivity
      have hdiv := div_le_div_of_nonneg_left hnonneg hε' (le_of_not_ge hslope)
      have heq : (c * L + c) / (ε : ℝ) =
          (c / (ε : ℝ)) * L + c / (ε : ℝ) := by ring
      rw [heq] at hdiv
      have hCL := mul_le_mul_of_nonneg_right hcC hL
      linarith only [hlarge, hdiv, hCL, hcC]
  · have hr' : (r : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hr)
    linarith only [hself', hr', hN', hlog, hdist, hparam, hlinear]

end Kolmogorov.PointToSet
