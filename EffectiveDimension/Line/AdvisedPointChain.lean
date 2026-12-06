/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.AdvisedChain
import EffectiveDimension.Euclidean.OneDimensionalPresentation

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- Swapping the two components of a paired finite-string condition.
See Lutz–Stull (2020), Lemma 2.6, conditional string coding. -/
private def advisedPointChainSwap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

/-- Swapping the components of a paired finite-string condition is computable.
See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedPointChainSwap_computable :
    Computable advisedPointChainSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

/-- The swap reverses a pair code.
See Lutz–Stull (2020), Lemma 2.6. -/
private theorem advisedPointChainSwap_pair (u v : BitString) :
    advisedPointChainSwap (pairCode u v) = pairCode v u := by
  simp [advisedPointChainSwap, decodeFirst_pairCode, decodeSecond_pairCode]

/-- Every fixed finite-dimensional Euclidean point has a natural
coordinate bound. See Lutz–Stull (2020), Section 2, bounded conditions. -/
private theorem exists_nat_bound_for_euclidean_point
    (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℕ, ∀ j : Fin n, |p j| ≤ (R : ℝ) := by
  let S : ℝ := ∑ j : Fin n, |p j|
  obtain ⟨R, hR⟩ := exists_nat_gt S
  refine ⟨R, ?_⟩
  intro j
  have hsum : |p j| ≤ ∑ i : Fin n, |p i| := by
    exact Finset.single_le_sum
      (fun i hi => abs_nonneg (p i)) (Finset.mem_univ j)
  exact hsum.trans hR.le

/-- Every natural number is bounded by the corresponding power of two.
See Lutz–Lutz (2018), Appendix A, binary description lengths. -/
private theorem nat_le_two_pow_point_chain (s : ℕ) :
    s ≤ 2 ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
      have hp : 0 < 2 ^ s := by positivity
      calc
        s + 1 ≤ 2 ^ s + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (s + 1) := by
          rw [pow_succ]
          omega

/-- The binary logarithm of the precision scale is at most the scale.
See Lutz–Lutz (2018), Appendix A, logarithmic coding estimates. -/
private theorem logb_two_le_precision (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hpow : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast (nat_le_two_pow_point_chain (r + 2))
  calc
    Real.logb 2 ((r : ℝ) + 2) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    _ = (r : ℝ) + 2 := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

/-- A single linear precision bound serves all points in a bounded
coordinate shell and all finite conditional advice strings. -/
theorem advisedGridCode_complexity_linear_bounded
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (R : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (p : EuclideanSpace ℝ (Fin n)),
        (∀ j : Fin n, |p j| ≤ (R : ℝ)) →
        ∀ (σ : BitString) (r : ℕ),
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ : ℝ) + 1 ≤
            M * ((r : ℝ) + 2) := by
  obtain ⟨M₀, hM₀, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell A n R
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat n A
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  let M : ℝ := M₀ + (cIgnore : ℝ) + 2 * |cGrid| + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro p hR σ r
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let X : ℝ := (r : ℝ) + 2
  let L : ℝ := Real.logb 2 X
  have hX : 1 ≤ X := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    dsimp [X]
    linarith
  have hLnonneg : 0 ≤ L := by
    dsimp [L, X]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hLle : L ≤ X := by
    dsimp [L, X]
    exact logb_two_le_precision r
  have hShell' := hShell p hR r
  have hPrecision :
      (precisionComplexityNat (euclideanPresentation n) A p
        (dyadicRadius r) : ℝ) ≤ M₀ * X := by
    dsimp [X]
    linarith [hShell']
  have hIgnore' := hIgnore σ p r
  have hIgnoreReal :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A p
          (dyadicRadius r) : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnore'
  have hGrid' := hGrid σ p r
  have hGridReal :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          cGrid * L + cGrid := by
    simpa [V, L] using hGrid'.2
  have hGridSlack :
      cGrid * L + cGrid ≤ 2 * |cGrid| * X := by
    calc
      cGrid * L + cGrid ≤ |cGrid| * L + |cGrid| :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_abs_self cGrid) hLnonneg)
          (le_abs_self cGrid)
      _ ≤ |cGrid| * X + |cGrid| * X := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hLle (abs_nonneg cGrid)
        · simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hX (abs_nonneg cGrid))
      _ = 2 * |cGrid| * X := by ring
  have hIgnoreNonneg : 0 ≤ (cIgnore : ℝ) := Nat.cast_nonneg _
  have hConstantScale :
      (cIgnore : ℝ) + 1 ≤ (cIgnore : ℝ) * X + X := by
    have hmul := mul_nonneg hIgnoreNonneg (sub_nonneg.mpr hX)
    nlinarith
  have hAdvised :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        M₀ * X + (cIgnore : ℝ) :=
    hIgnoreReal.trans (add_le_add hPrecision le_rfl)
  have hCode :
      (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤
        M₀ * X + (cIgnore : ℝ) + 2 * |cGrid| * X + 1 := by
    linarith [hGridReal, hAdvised, hGridSlack]
  have hCodeBound :
      (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤ M * X := by
    dsimp [M]
    nlinarith [hCode, hConstantScale]
  simpa [X] using hCodeBound

/-- For a fixed Euclidean point, the conditional complexity of its
coarse dyadic-grid code, even with an arbitrary finite advice condition,
is bounded linearly in the precision. The bound is uniform in the advice.
See Lutz–Stull (2020), Lemma 2.6, and Lutz–Lutz (2018), Theorem 3. -/
theorem advisedGridCode_complexity_linear_at_point
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (σ : BitString) (r : ℕ),
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ : ℝ) + 1 ≤
            M * ((r : ℝ) + 2) := by
  obtain ⟨R, hR⟩ := exists_nat_bound_for_euclidean_point n p
  obtain ⟨M₀, hM₀, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell A n R
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat n A
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  let M : ℝ := M₀ + (cIgnore : ℝ) + 2 * |cGrid| + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro σ r
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let X : ℝ := (r : ℝ) + 2
  let L : ℝ := Real.logb 2 X
  have hX : 1 ≤ X := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    dsimp [X]
    linarith
  have hLnonneg : 0 ≤ L := by
    dsimp [L, X]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hLle : L ≤ X := by
    dsimp [L, X]
    exact logb_two_le_precision r
  have hShell' := hShell p hR r
  have hPrecision :
      (precisionComplexityNat (euclideanPresentation n) A p
        (dyadicRadius r) : ℝ) ≤ M₀ * X := by
    dsimp [X]
    linarith [hShell']
  have hIgnore' := hIgnore σ p r
  have hIgnoreReal :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A p
          (dyadicRadius r) : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnore'
  have hGrid' := hGrid σ p r
  have hGridReal :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          cGrid * L + cGrid := by
    simpa [V, L] using hGrid'.2
  have hGridSlack :
      cGrid * L + cGrid ≤ 2 * |cGrid| * X := by
    calc
      cGrid * L + cGrid ≤ |cGrid| * L + |cGrid| :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_abs_self cGrid) hLnonneg)
          (le_abs_self cGrid)
      _ ≤ |cGrid| * X + |cGrid| * X := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hLle (abs_nonneg cGrid)
        · simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hX (abs_nonneg cGrid))
      _ = 2 * |cGrid| * X := by ring
  have hIgnoreNonneg : 0 ≤ (cIgnore : ℝ) := Nat.cast_nonneg _
  have hConstantScale :
      (cIgnore : ℝ) + 1 ≤ (cIgnore : ℝ) * X + X := by
    have hmul := mul_nonneg hIgnoreNonneg (sub_nonneg.mpr hX)
    nlinarith
  have hAdvised :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        M₀ * X + (cIgnore : ℝ) :=
    hIgnoreReal.trans (add_le_add hPrecision le_rfl)
  have hCode :
      (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤
        M₀ * X + (cIgnore : ℝ) + 2 * |cGrid| * X + 1 := by
    linarith [hGridReal, hAdvised, hGridSlack]
  have hCodeBound :
      (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤ M * X := by
    dsimp [M]
    nlinarith [hCode, hConstantScale]
  simpa [X] using hCodeBound

/-- Lutz–Lutz (2018), Theorem 3, in the finite-advice setting:
the joint advised precision complexity is the sum, up to logarithmic
precision error, of the advised condition complexity and the advised
conditional output complexity. The same constant works for every
finite advice string and every precision. -/
theorem euclideanPointChain_with_advice
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ (σ : BitString) (r : ℕ),
      ((advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨cJoint, hJoint⟩ :=
    advisedEuclideanAppend_gridCode_equiv m n hm hn A
  obtain ⟨cPoint, hPoint⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cConditional, hConditional⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      m n hm hn A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A advisedPointChainSwap
      advisedPointChainSwap_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨M, hM, hKLinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A p
  let c : ℝ :=
    |cJoint| + |cPoint| + |cConditional| + (cSwap : ℝ) +
      |cChain| + 2 * |Real.logb 2 M| + 2
  refine ⟨c, ?_⟩
  intro σ r
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let U := rationalEuclideanVectorCode m (realDyadicGrid y r)
  let X : ℝ := (r : ℝ) + 2
  let L : ℝ := Real.logb 2 X
  have hLnonneg : 0 ≤ L := by
    dsimp [L, X]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hJointUpper :
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) +
          cJoint * L + cJoint := by
    simpa [U, V, L] using (hJoint σ y p r).1
  have hJointLower :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          cJoint * L + cJoint := by
    simpa [U, V, L] using (hJoint σ y p r).2
  have hPointUpper :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          cPoint * L + cPoint := by
    simpa [U, V, L] using (hPoint σ p r).2
  have hPointLower :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) +
          cPoint * L + cPoint := by
    simpa [U, V, L] using (hPoint σ p r).1
  have hConditionalUpper :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p r r σ : ℝ) +
          cConditional * L + cConditional := by
    simpa [U, V, L, max_self] using
      (hConditional σ y p r r).2
  have hConditionalLower :
      (advisedConditionalPrecisionComplexityNat
        m n hm hn A y p r r σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          cConditional * L + cConditional := by
    simpa [U, V, L, max_self] using
      (hConditional σ y p r r).1
  have hSwapUpperNat :
      oraclePrefixComplexityNat A U (pairCode σ V) ≤
        oraclePrefixComplexityNat A U (pairCode V σ) + cSwap := by
    simpa only [advisedPointChainSwap_pair] using
      hSwap U (pairCode σ V)
  have hSwapLowerNat :
      oraclePrefixComplexityNat A U (pairCode V σ) ≤
        oraclePrefixComplexityNat A U (pairCode σ V) + cSwap := by
    simpa only [advisedPointChainSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapUpper :
      (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapUpperNat
  have hSwapLower :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapLowerNat
  have hString := hChain σ V U
  have hKlin := hKLinear σ r
  have hKlog :
      2 * Real.logb 2
          ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * L + 2 * Real.logb 2 M := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hKlin
    calc
      2 * Real.logb 2
          ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * Real.logb 2 (M * X) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 2 * Real.logb 2 X + 2 * Real.logb 2 M := by
        rw [Real.logb_mul (ne_of_gt hM)
          (show X ≠ 0 by dsimp [X]; positivity)]
        ring
      _ = 2 * L + 2 * Real.logb 2 M := by
        dsimp [L]
  have hCoeffUpper :
      cJoint + cPoint + cConditional ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ)),
      abs_nonneg cChain, abs_nonneg (Real.logb 2 M)]
  have hConstUpper :
      cJoint + cPoint + cConditional + cChain + (cSwap : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, le_abs_self cChain,
      abs_nonneg (Real.logb 2 M)]
  have hCoeffLower :
      cPoint + cConditional + cJoint + 2 ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ)),
      abs_nonneg cChain, abs_nonneg (Real.logb 2 M)]
  have hConstLower :
      cPoint + cConditional + cJoint + (cSwap : ℝ) +
          cChain + 2 * Real.logb 2 M ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, le_abs_self cChain,
      le_abs_self (Real.logb 2 M), (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ))]
  have hUpperRaw :
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          (cJoint + cPoint + cConditional) * L +
          (cJoint + cPoint + cConditional + cChain + (cSwap : ℝ)) := by
    linarith [hJointUpper, hString.1, hSwapUpper,
      hPointUpper, hConditionalUpper]
  have hLowerRaw :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          (cPoint + cConditional + cJoint + 2) * L +
          (cPoint + cConditional + cJoint + (cSwap : ℝ) +
            cChain + 2 * Real.logb 2 M) := by
    linarith [hPointLower, hConditionalLower, hSwapLower,
      hString.2, hKlog, hJointLower]
  have hUpperCoefficient :=
    mul_le_mul_of_nonneg_right hCoeffUpper hLnonneg
  have hLowerCoefficient :=
    mul_le_mul_of_nonneg_right hCoeffLower hLnonneg
  constructor
  · calc
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          (cJoint + cPoint + cConditional) * L +
          (cJoint + cPoint + cConditional + cChain + (cSwap : ℝ)) :=
        hUpperRaw
      _ ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) + c * L + c := by
        linarith [hUpperCoefficient, hConstUpper]
  · calc
      (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          (cPoint + cConditional + cJoint + 2) * L +
          (cPoint + cConditional + cJoint + (cSwap : ℝ) +
            cChain + 2 * Real.logb 2 M) :=
        hLowerRaw
      _ ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) + c * L + c := by
        linarith [hLowerCoefficient, hConstLower]

end Kolmogorov.PointToSet
