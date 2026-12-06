/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.MutualDataProcessing

/-! # Padded grid comparison with precision complexities -/
namespace Kolmogorov.PointToSet

/-- The precision complexity of `x` at dyadic radius `r` is at most the complexity of the
padded dyadic grid code, which in turn exceeds it by at most `8 log₂ (r + 2)` plus a
constant. -/
theorem euclideanPrecisionComplexity_padded_compare (A : Set ℕ) (d : ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      let P := rationalEuclideanVectorCode d (realDyadicGrid x (r + dyadicGridShift d))
      let a := (precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius r) : ℝ)
      a ≤ (oracleComplexity A P : ℝ) ∧
      (oracleComplexity A P : ℝ) ≤ a + 8 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨b, hb⟩ := euclideanPrecisionComplexity_canonical_attained A d
  obtain ⟨c, hc⟩ := oracle_condition_compose_le A
  obtain ⟨e, he⟩ := oracle_recover_paddedGrid_le A d
  refine ⟨e + b + c, ?_⟩
  intro x r
  dsimp only
  let P := rationalEuclideanVectorCode d (realDyadicGrid x (r + dyadicGridShift d))
  constructor
  · exact Nat.cast_le.mpr (euclideanPrecisionComplexity_le_rationalVectorCode A d x r _
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball x r)))
  · obtain ⟨i, hi, hmin⟩ := hb x r
    let p := natBits (euclideanCanonicalIndex d i)
    have h₁ : (oracleComplexity A p : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius r) : ℝ) + b := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hmin
    have h₂ := he x r i hi
    have h₃ : (oracleComplexity A P : ℝ) ≤
        (oracleComplexity A p : ℝ) + (oraclePrefixComplexityNat A P p : ℝ) + c := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      exact Nat.cast_le.mpr (hc [] p P)
    change (oraclePrefixComplexityNat A P p : ℝ) ≤ _ at h₂
    change (oracleComplexity A P : ℝ) ≤ _
    linarith only [h₁, h₂, h₃]

/-- The conditional precision complexity of `x` given `y` at equal precision `r` and the
conditional complexity of the padded grid code of `x` given that of `y` differ by at most
`8 log₂ (r + 2)` plus a constant, in each direction. -/
theorem conditionalPrecisionComplexity_padded_compare
    (A : Set ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      let P := rationalEuclideanVectorCode m (realDyadicGrid x (r + dyadicGridShift m))
      let Q := rationalEuclideanVectorCode n (realDyadicGrid y (r + dyadicGridShift n))
      let b := (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ)
      b ≤ (oraclePrefixComplexityNat A P Q : ℝ) + 8 * Real.logb 2 ((r : ℝ) + 2) + C ∧
      (oraclePrefixComplexityNat A P Q : ℝ) ≤ b + 8 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c₁, h₁⟩ := oracle_recover_paddedGrid_le A m
  obtain ⟨c₂, h₂⟩ := oracle_recover_paddedGrid_le A n
  obtain ⟨a, ha⟩ := oracle_condition_compose_le A
  refine ⟨max |c₁| |c₂| + a + 1, ?_⟩
  intro x y r
  dsimp only
  let P := rationalEuclideanVectorCode m (realDyadicGrid x (r + dyadicGridShift m))
  let Q := rationalEuclideanVectorCode n (realDyadicGrid y (r + dyadicGridShift n))
  let B := oraclePrefixComplexityNat A P Q
  let M := conditionalPrecisionComplexityNat m n hm hn A x y r r
  let E := 8 * Real.logb 2 ((r : ℝ) + 2) + max |c₁| |c₂| + a
  have hc₁ : c₁ ≤ max |c₁| |c₂| := (le_abs_self c₁).trans (le_max_left _ _)
  have hc₂ : c₂ ≤ max |c₁| |c₂| := (le_abs_self c₂).trans (le_max_right _ _)
  have hE : 0 ≤ E := by
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
    dsimp only [E]
    positivity
  have upperCost (j : ℕ) (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius r) :
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m (mutualPaddedIndex x r)) (euclideanCanonicalIndex n j) : ℝ)
         ≤ B + E := by
    let q := natBits (euclideanCanonicalIndex n j)
    have hrec := h₂ y r j hj
    change (oraclePrefixComplexityNat A Q q : ℝ) ≤ _ at hrec
    have hcomp : (oraclePrefixComplexityNat A P q : ℝ) ≤
        (oraclePrefixComplexityNat A Q q : ℝ) + B + a := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      exact Nat.cast_le.mpr (ha q Q P)
    unfold oracleConditionalIndexComplexity
    rw [mutualPaddedIndex_code]
    change (oraclePrefixComplexityNat A P q : ℝ) ≤ (B : ℝ) + E
    dsimp only [E]
    linarith only [hrec, hcomp, hc₂]
  constructor
  · have hM : M ≤ B + ⌈E⌉₊ :=
      conditionalPrecisionComplexityNat_le_of_approximants m n hm hn A x y r r _
        (fun j hj => ⟨mutualPaddedIndex x r, mutualPaddedIndex_legal x r,
          by
            have h := (upperCost j hj).trans
              (add_le_add_right (Nat.le_ceil E) (B : ℝ))
            rw [← Nat.cast_add] at h
            exact Nat.cast_le.mp h⟩)
    have hcast : (M : ℝ) ≤ B + (⌈E⌉₊ : ℝ) := by exact_mod_cast hM
    have hceil := Nat.ceil_lt_add_one hE
    change (M : ℝ) ≤ (B : ℝ) + 8 * Real.logb 2 ((r : ℝ) + 2) + _
    dsimp only [E] at hceil
    linarith only [hcast, hceil]
  · change (B : ℝ) ≤ (M : ℝ) + 8 * Real.logb 2 ((r : ℝ) + 2) + _
    by_contra! hbad
    have hM : M + 1 ≤ M :=
      conditionalPrecisionComplexityNat_ge_of_condition m n hm hn A x y r r
        (M + 1) (mutualPaddedIndex y r) (mutualPaddedIndex_legal y r)
        (fun i hi => by
          let p := natBits (euclideanCanonicalIndex m i)
          let L := oraclePrefixComplexityNat A p Q
          have hrec := h₁ x r i hi
          change (oraclePrefixComplexityNat A P p : ℝ) ≤ _ at hrec
          have hcomp : (B : ℝ) ≤ (L : ℝ) + (oraclePrefixComplexityNat A P p : ℝ) + a := by
            rw [← Nat.cast_add, ← Nat.cast_add]
            exact Nat.cast_le.mpr (ha Q p P)
          have hL : (M : ℝ) + 1 ≤ (L : ℝ) := by
            linarith only [hrec, hcomp, hc₁, hbad]
          unfold oracleConditionalIndexComplexity
          rw [mutualPaddedIndex_code]
          exact_mod_cast hL)
    omega

/-- Finite Lemma 8, with explicit logarithmic error; only a linear
complexity bound for the fixed padded representatives remains as an input. -/
theorem euclideanMutualInformation_precision_compare_of_linear
    (A : Set ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (Mx My : ℝ) (hMx : 0 < Mx) (hMy : 0 < My)
    (hx : ∀ r : ℕ, (oracleComplexity A
      (rationalEuclideanVectorCode m (realDyadicGrid x (r + dyadicGridShift m))) : ℝ) + 1 ≤
        Mx * ((r : ℝ) + 2))
    (hy : ∀ r : ℕ, (oracleComplexity A
      (rationalEuclideanVectorCode n (realDyadicGrid y (r + dyadicGridShift n))) : ℝ) + 1 ≤
        My * ((r : ℝ) + 2)) :
    ∃ C : ℝ, ∀ r : ℕ,
      |(euclideanMutualInformation m n A x y r : ℝ) -
        ((precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℝ) -
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ))| ≤
        28 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨i, hi⟩ := euclideanMutualInformation_padded_compare A m n
  obtain ⟨j, hj⟩ := oracle_mutual_swap_quantitative A
  obtain ⟨a, ha⟩ := euclideanPrecisionComplexity_padded_compare A m
  obtain ⟨b, hb⟩ := conditionalPrecisionComplexity_padded_compare A m n hm hn
  refine ⟨|i| + |j| + |a| + |b| + |2 * Real.logb 2 Mx| + 2 * |2 * Real.logb 2 My|, ?_⟩
  intro r
  let P := rationalEuclideanVectorCode m (realDyadicGrid x (r + dyadicGridShift m))
  let Q := rationalEuclideanVectorCode n (realDyadicGrid y (r + dyadicGridShift n))
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    apply Real.logb_nonneg (by norm_num)
    have := Nat.cast_nonneg (α := ℝ) r
    linarith
  have logBound (U : BitString) (T : ℝ) (hT : 0 < T)
      (h : (oracleComplexity A U : ℝ) + 1 ≤ T * ((r : ℝ) + 2)) :
      2 * Real.logb 2 ((oracleComplexity A U : ℝ) + 1) ≤ 2 * L + 2 * Real.logb 2 T := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (oracleComplexity A U : ℝ) + 1 by positivity) h
    rw [Real.logb_mul hT.ne' (by positivity)] at hh
    dsimp only [L]
    linarith only [hh]
  have hlogX := logBound P Mx hMx (hx r)
  have hlogY := logBound Q My hMy (hy r)
  have hi' := hi x y r
  have hj' := hj P Q
  have ha' := ha x r
  have hb' := hb x y r
  dsimp only at hi' hj' ha' hb'
  change _ ≤ 28 * L + _
  apply abs_le.mpr
  constructor
  · linarith only [hi'.2, hj'.2, ha'.1, hb'.2, hlogX, hlogY, le_abs_self i,
      le_abs_self j, abs_nonneg a, le_abs_self b, le_abs_self (2 * Real.logb 2 Mx),
      le_abs_self (2 * Real.logb 2 My), abs_nonneg (2 * Real.logb 2 My)]
  · linarith only [hi'.1, hj'.1, ha'.2, hb'.1, hlogY, hL, abs_nonneg i,
      le_abs_self j, le_abs_self a, le_abs_self b, abs_nonneg (2 * Real.logb 2 Mx),
      le_abs_self (2 * Real.logb 2 My), abs_nonneg (2 * Real.logb 2 My)]

end Kolmogorov.PointToSet
