/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullPinnedLemma4

/-!
# Lutz–Stull, projection theorems, Lemma A.2 (expanded Lemma 2.2), with the sign repaired

N. Lutz and D. M. Stull, *Projection theorems using effective dimension*, arXiv:1711.02124v2,
Lemma A.2:

> Let m, n ∈ ℕ, x ∈ ℝ^m, z ∈ ℝ^n, ε > 0 and r ∈ ℕ. If K^x_r(z) ≥ K_r(z) − εr, then the following
> hold for all s ≤ r.
> (i) |K^x_s(z) − K_s(z)| ≤ εr − O(log r).
> (ii) |K_{s,r}(x | z) − K_s(x)| ≤ εr − O(log r).

The error term must be `+ O(log r)`. With that
repair, `lutzStull_lemmaA2` proves both two-sided estimates, with a constant `b` that depends on
`m, n, x, z` but not on `ε` or `r`. Positive dimensions are assumed because the conditional
precision complexity is defined for them.

The lower bounds come from the general-dimension chain and symmetry estimates of
`StullPinnedLemma4`; the upper bounds are oracle monotonicity and the fact that a condition can be
ignored.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem lsA2_empty_reducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
    funext k
    simp [charOracle]
  rw [h]
  exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn

private theorem lsA2_log_one_le (r : ℕ) : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  norm_num

private theorem lsA2_precision_mono_turing
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (A B : Set ℕ)
    (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ (x : X) (r : ℕ),
      precisionComplexityNat P B x (dyadicRadius r) ≤
        precisionComplexityNat P A x (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  refine ⟨c, ?_⟩
  intro x r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained P A x (dyadicRadius r) (dyadicRadius_pos r)
  have hcenter :
      precisionComplexity P B x (dyadicRadius r) ≤ (oracleNatComplexity B i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hcenterNat :
      precisionComplexityNat P B x (dyadicRadius r) ≤ oracleNatComplexity B i := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat hcenter (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  have horacle : oracleNatComplexity B i ≤ oracleNatComplexity A i + c := by
    simpa only [oracleNatComplexity] using hc (natBits i)
  have hprecision : precisionComplexityNat P A x (dyadicRadius r) = oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  omega

/-- Ignoring the condition: `K^A_{s,r}(x | y) ≤ K^A_s(x) + c` for all precisions. -/
theorem conditionalPrecisionComplexityNat_le_precisionComplexityNat_twoScale
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (s r : ℕ),
      conditionalPrecisionComplexityNat m n hm hn A x y s r ≤
        precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius s) + c := by
  obtain ⟨c₀, hc₀⟩ := euclideanPrecisionComplexity_canonical_attained A m
  obtain ⟨c₁, hc₁⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨c₀ + c₁, ?_⟩
  intro x y s r
  obtain ⟨i, hi, hcost⟩ := hc₀ x s
  apply conditionalPrecisionComplexityNat_le_of_approximants m n hm hn A x y s r
    (precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius s) + (c₀ + c₁))
  intro j _
  refine ⟨i, hi, ?_⟩
  have hignore :
      oracleConditionalIndexComplexity A (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
        oracleNatComplexity A (euclideanCanonicalIndex m i) + c₁ := by
    simpa only [oracleConditionalIndexComplexity, oracleNatComplexity, oracleComplexity] using
      hc₁ (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j))
  omega

/-- **Lutz–Stull, Lemma A.2 (expanded Lemma 2.2), with the sign of the error term repaired.** For `x ∈ ℝ^m` and `z ∈ ℝ^n` (positive dimensions) there is a constant `b` such that for
every `ε > 0` and `r`, if `K^x_r(z) ≥ K_r(z) − εr`, then for all `s ≤ r`:
(i) `|K^x_s(z) − K_s(z)| ≤ εr + b log(r+2)`;
(ii) `|K_{s,r}(x | z) − K_s(x)| ≤ εr + b log(r+2)`. -/
theorem lutzStull_lemmaA2
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ b : ℝ, ∀ (ε : ℝ), 0 < ε → ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
          (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
          (dyadicRadius r) : ℝ) - ε * r →
      ∀ s ≤ r,
        |(precisionComplexityNat (euclideanPresentation n) (pointOracle x) z
              (dyadicRadius s) : ℝ) -
            (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z
              (dyadicRadius s) : ℝ)| ≤ ε * r + b * Real.logb 2 ((r : ℝ) + 2) ∧
        |(conditionalPrecisionComplexityNat m n hm hn (∅ : Set ℕ) x z s r : ℝ) -
            (precisionComplexityNat (euclideanPresentation m) (∅ : Set ℕ) x
              (dyadicRadius s) : ℝ)| ≤ ε * r + b * Real.logb 2 ((r : ℝ) + 2) := by
  set X : Set ℕ := pointOracle x with hX
  obtain ⟨c₁, hc₁⟩ := precisionComplexity_le_coarse_add_conditional n hn X
  obtain ⟨c₃, hc₃⟩ := conditionalPrecisionComplexityNat_mono_oracle
    (∅ : Set ℕ) X (lsA2_empty_reducible X)
  obtain ⟨c₂, hc₂0, hc₂⟩ := precisionComplexity_coarse_add_selfConditional_le n hn (∅ : Set ℕ) z
  obtain ⟨D, hD, hSym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry_general
    m n hm hn (∅ : Set ℕ) X (lsA2_empty_reducible X) x z (TuringReducible.refl _)
  obtain ⟨cM, hcM⟩ := lsA2_precision_mono_turing (euclideanPresentation n) (∅ : Set ℕ) X
    (lsA2_empty_reducible X)
  obtain ⟨cI, hcI⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat_twoScale m n hm hn (∅ : Set ℕ)
  refine ⟨|c₁| + 2 * c₂ + c₃ + 2 * D + cM + cI, ?_⟩
  intro ε _ r hHyp s hsr
  set L : ℝ := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 1 ≤ L := lsA2_log_one_le r
  have hc₃0 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have hcM0 : (0 : ℝ) ≤ cM := Nat.cast_nonneg _
  have hcI0 : (0 : ℝ) ≤ cI := Nat.cast_nonneg _
  have hC₁ : c₁ ≤ |c₁| * L := by
    have h := mul_le_mul_of_nonneg_left hL (abs_nonneg c₁)
    rw [mul_one] at h
    linarith [le_abs_self c₁]
  have hC₂ : c₂ ≤ c₂ * L := by simpa using mul_le_mul_of_nonneg_left hL hc₂0
  have hC₃ : (c₃ : ℝ) ≤ c₃ * L := by simpa using mul_le_mul_of_nonneg_left hL hc₃0
  have hDL : D ≤ D * L := by simpa using mul_le_mul_of_nonneg_left hL hD
  have hCM : (cM : ℝ) ≤ cM * L := by simpa using mul_le_mul_of_nonneg_left hL hcM0
  have hCI : (cI : ℝ) ≤ cI * L := by simpa using mul_le_mul_of_nonneg_left hL hcI0
  have hUpper := hc₁ z r s
  have hMono : (conditionalPrecisionComplexityNat n n hn hn X z z r s : ℝ) ≤
      (conditionalPrecisionComplexityNat n n hn hn (∅ : Set ℕ) z z r s : ℝ) + c₃ := by
    exact_mod_cast hc₃ n n hn hn r s z z
  have hLower := hc₂ r s hsr
  have hS := hSym s r hsr
  have hM : (precisionComplexityNat (euclideanPresentation n) X z (dyadicRadius s) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) z (dyadicRadius s) : ℝ) +
        cM := by exact_mod_cast hcM z s
  have hI : (conditionalPrecisionComplexityNat m n hm hn (∅ : Set ℕ) x z s r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation m) (∅ : Set ℕ) x (dyadicRadius s) : ℝ) +
        cI := by exact_mod_cast hcI x z s r
  have hεr : 0 ≤ ε * r := by positivity
  have hb : 0 ≤ |c₁| + 2 * c₂ + c₃ + 2 * D + cM + cI := by
    have := abs_nonneg c₁
    linarith
  constructor
  · rw [abs_le]
    constructor
    · nlinarith only [hHyp, hUpper, hMono, hLower, hC₁, hC₂, hC₃, hDL, hCM, hCI, hL, hD,
        hcM0, hcI0, hc₂0, abs_nonneg c₁]
    · nlinarith only [hM, hCM, hεr, hC₁, hC₂, hC₃, hDL, hCI, hL, hD, hcI0, hc₂0, hc₃0,
        abs_nonneg c₁]
  · rw [abs_le]
    constructor
    · nlinarith only [hHyp, hS, hDL, hC₁, hC₂, hC₃, hCM, hCI, hL, hD, hcM0, hcI0, hc₂0, hc₃0,
        abs_nonneg c₁]
    · nlinarith only [hI, hCI, hεr, hC₁, hC₂, hC₃, hDL, hCM, hL, hD, hcM0, hc₂0, hc₃0,
        abs_nonneg c₁]

end Kolmogorov.PointToSet
