/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.IntersectionInformation
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import EffectiveDimension.Line.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct line parameters and finite advice

A change of rational-coordinate order and a comparison of condition balls
are used to quantify the information carried by distinct lines through a
point. Reference: Lutz–Stull (2020), Lemma 3.2 and Lemma 2.6.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def linePairCodeSwap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem linePairCodeSwap_computable :
    Computable linePairCodeSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

private theorem linePairCodeSwap_pair (u v : BitString) :
    linePairCodeSwap (pairCode u v) = pairCode v u := by
  simp [linePairCodeSwap, decodeFirst_pairCode, decodeSecond_pairCode]

private theorem linePrecision_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by have h : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)

private theorem linePrecision_log_mono (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hc : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

private theorem linePrecision_log_succ (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hc : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

/-- Uniform upper chain rule for Euclidean points with a finite string
condition. Lutz–Stull (2020), Lemma 2.6; Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanPointChain_with_advice_upper
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cJoint, hJoint⟩ :=
    advisedEuclideanAppend_gridCode_equiv m n hm hn A
  obtain ⟨cPoint, hPoint⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cConditional, hConditional⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv m n hm hn A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A linePairCodeSwap linePairCodeSwap_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  let c : ℝ :=
    |cJoint| + |cPoint| + |cConditional| + |cChain| +
      (cSwap : ℝ) + 1
  refine ⟨c, ?_⟩
  intro σ y p r
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let U := rationalEuclideanVectorCode m (realDyadicGrid y r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := linePrecision_log_nonneg r
  have hJ :
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) +
          cJoint * L + cJoint := by
    simpa only [V, U, L] using (hJoint σ y p r).1
  have hP :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          cPoint * L + cPoint := by
    simpa only [V, L] using (hPoint σ p r).2
  have hD :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p r r σ : ℝ) +
          cConditional * L + cConditional := by
    simpa only [V, U, L, max_self] using (hConditional σ y p r r).2
  have hSwapNat :
      oraclePrefixComplexityNat A U (pairCode σ V) ≤
        oraclePrefixComplexityNat A U (pairCode V σ) + cSwap := by
    simpa only [linePairCodeSwap_pair] using
      hSwap U (pairCode σ V)
  have hSwapReal :
      (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapNat
  have hChainUpper := (hChain σ V U).1
  have hCoeff :
      cJoint + cPoint + cConditional ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, abs_nonneg cChain,
      (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ))]
  have hConst :
      cJoint + cPoint + cConditional + cChain + (cSwap : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, le_abs_self cChain]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat (m + n) A
      (euclideanAppend y p) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat n A p r σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p r r σ : ℝ) + c * L + c
  linarith only [hJ, hP, hD, hSwapReal, hChainUpper,
    hCoeffScaled, hConst]

/-- Lower chain rule with a fixed conditioning Euclidean point,
uniformly in the output point, advice, and precision.
Lutz–Stull (2020), Lemma 2.6; Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanPointChain_with_advice_lower
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m)) (r : ℕ),
      (advisedPrecisionComplexityNat n A p r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            m n hm hn A y p r r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cJoint, hJoint⟩ :=
    advisedEuclideanAppend_gridCode_equiv m n hm hn A
  obtain ⟨cPoint, hPoint⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cConditional, hConditional⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv m n hm hn A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le A linePairCodeSwap linePairCodeSwap_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨M, hM, hLinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A p
  let c : ℝ :=
    |cJoint| + |cPoint| + |cConditional| + |cChain| +
      (cSwap : ℝ) + 2 * |Real.logb 2 M| + 3
  refine ⟨c, ?_⟩
  intro σ y r
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let U := rationalEuclideanVectorCode m (realDyadicGrid y r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := linePrecision_log_nonneg r
  have hJ :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          cJoint * L + cJoint := by
    simpa only [V, U, L] using (hJoint σ y p r).2
  have hP :
      (advisedPrecisionComplexityNat n A p r σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) +
          cPoint * L + cPoint := by
    simpa only [V, L] using (hPoint σ p r).1
  have hD :
      (advisedConditionalPrecisionComplexityNat
        m n hm hn A y p r r σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          cConditional * L + cConditional := by
    simpa only [V, U, L, max_self] using (hConditional σ y p r r).1
  have hSwapNat :
      oraclePrefixComplexityNat A U (pairCode V σ) ≤
        oraclePrefixComplexityNat A U (pairCode σ V) + cSwap := by
    simpa only [linePairCodeSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapReal :
      (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapNat
  have hChainLower := (hChain σ V U).2
  have hLinear' :
      (oraclePrefixComplexityNat A V σ : ℝ) + 1 ≤
        M * ((r : ℝ) + 2) := by
    simpa only [V] using hLinear σ r
  have hLog :
      2 * Real.logb 2
          ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
        2 * L + 2 * Real.logb 2 M := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hLinear'
    calc
      2 * Real.logb 2
          ((oraclePrefixComplexityNat A V σ : ℝ) + 1) ≤
          2 * Real.logb 2 (M * ((r : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 2 * L + 2 * Real.logb 2 M := by
        rw [Real.logb_mul (ne_of_gt hM)
          (show (r : ℝ) + 2 ≠ 0 by positivity)]
        ring
  have hCoeff :
      cPoint + cConditional + cJoint + 2 ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, abs_nonneg cChain,
      abs_nonneg (Real.logb 2 M),
      (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ))]
  have hConst :
      cPoint + cConditional + cJoint + (cSwap : ℝ) +
        cChain + 2 * Real.logb 2 M ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoint, le_abs_self cPoint,
      le_abs_self cConditional, le_abs_self cChain,
      le_abs_self (Real.logb 2 M)]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat n A p r σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p r r σ : ℝ) ≤
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) + c * L + c
  linarith only [hJ, hP, hD, hSwapReal, hChainLower,
    hLog, hCoeffScaled, hConst]


/-- Exchanging Euclidean coordinate blocks changes advised precision
complexity by at most logarithmic coding overhead, uniformly in the
points and advice. Lutz–Stull (2020), Lemma 2.6. -/
theorem euclideanAppend_with_advice_swap
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (n + m) A
          (euclideanAppend p y) r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((advisedPrecisionComplexityNat (n + m) A
          (euclideanAppend p y) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨cLeft, hLeft⟩ :=
    advisedEuclideanAppend_gridCode_equiv m n hm hn A
  obtain ⟨cRight, hRight⟩ :=
    advisedEuclideanAppend_gridCode_equiv n m hn hm A
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_output_map_le A linePairCodeSwap linePairCodeSwap_computable
  let c : ℝ := |cLeft| + |cRight| + (cSwap : ℝ) + 1
  refine ⟨c, ?_⟩
  intro σ y p r
  let U := rationalEuclideanVectorCode m (realDyadicGrid y r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := linePrecision_log_nonneg r
  have hLU :
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) +
          cLeft * L + cLeft := by
    simpa only [V, U, L] using (hLeft σ y p r).1
  have hLL :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          cLeft * L + cLeft := by
    simpa only [V, U, L] using (hLeft σ y p r).2
  have hRU :
      (advisedPrecisionComplexityNat (n + m) A
        (euclideanAppend p y) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode U V) σ : ℝ) +
          cRight * L + cRight := by
    simpa only [V, U, L] using (hRight σ p y r).1
  have hRL :
      (oraclePrefixComplexityNat A (pairCode U V) σ : ℝ) ≤
        (advisedPrecisionComplexityNat (n + m) A
          (euclideanAppend p y) r σ : ℝ) +
          cRight * L + cRight := by
    simpa only [V, U, L] using (hRight σ p y r).2
  have hSwap₁ :
      (oraclePrefixComplexityNat A (pairCode U V) σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) +
          (cSwap : ℝ) := by
    have h := hSwap (pairCode V U) σ
    rw [linePairCodeSwap_pair] at h
    exact_mod_cast h
  have hSwap₂ :
      (oraclePrefixComplexityNat A (pairCode V U) σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode U V) σ : ℝ) +
          (cSwap : ℝ) := by
    have h := hSwap (pairCode U V) σ
    rw [linePairCodeSwap_pair] at h
    exact_mod_cast h
  have hCoeff : cLeft + cRight ≤ c := by
    dsimp [c]
    linarith [le_abs_self cLeft, le_abs_self cRight,
      (Nat.cast_nonneg cSwap : (0 : ℝ) ≤ (cSwap : ℝ))]
  have hConst : cLeft + cRight + (cSwap : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cLeft, le_abs_self cRight]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  constructor
  · change
      (advisedPrecisionComplexityNat (m + n) A
        (euclideanAppend y p) r σ : ℝ) ≤
          (advisedPrecisionComplexityNat (n + m) A
            (euclideanAppend p y) r σ : ℝ) + c * L + c
    linarith only [hLU, hSwap₂, hRL, hScaled, hConst]
  · change
      (advisedPrecisionComplexityNat (n + m) A
        (euclideanAppend p y) r σ : ℝ) ≤
          (advisedPrecisionComplexityNat (m + n) A
            (euclideanAppend y p) r σ : ℝ) + c * L + c
    linarith only [hRU, hSwap₁, hLL, hScaled, hConst]

/-- Inclusion of the rational condition balls at nearby points,
with no complexity overhead and with unchanged output precision.
Lutz–Stull (2020), Lemma 3.2, geometric step. -/
theorem lineConditionBallInclusion_with_advice
    (A : Set ℕ) (p q : PlanePoint) (σ : BitString)
    (r k : ℕ)
    (hpq : dist q p ≤ dyadicRadius k)
    (hk : 1 ≤ k) (hkr : k ≤ r) :
    advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A p q r r σ ≤
      advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A p p r (k - 1) σ := by
  have hpred : k - 1 + 1 = k := by omega
  have hhalf : dyadicRadius k = dyadicRadius (k - 1) / 2 := by
    calc
      dyadicRadius k = dyadicRadius (k - 1 + 1) := by rw [hpred]
      _ = dyadicRadius (k - 1) / 2 := by
        simp only [dyadicRadius, pow_succ]
        ring
  have htwice :
      dyadicRadius k + dyadicRadius k = dyadicRadius (k - 1) := by
    linarith only [hhalf]
  have hball (j : ℕ)
      (hj : dist ((euclideanPresentation 2).ι j) q < dyadicRadius r) :
      dist ((euclideanPresentation 2).ι j) p <
        dyadicRadius (k - 1) := by
    have htriangle :=
      dist_triangle ((euclideanPresentation 2).ι j) q p
    have hmono : dyadicRadius r ≤ dyadicRadius k :=
      dyadicRadius_antitone hkr
    have hqp : dist q p ≤ dyadicRadius k := hpq
    linarith only [htriangle, hj, hmono, hqp, htwice]
  have hle :
      advisedConditionalPrecisionComplexity
          2 2 (by decide) (by decide) A p q r r σ ≤
        advisedConditionalPrecisionComplexity
          2 2 (by decide) (by decide) A p p r (k - 1) σ := by
    unfold advisedConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_iSup_of_le j (le_iSup_of_le (hball j hj) le_rfl)
  change
    (advisedConditionalPrecisionComplexity
      2 2 (by decide) (by decide) A p q r r σ).toNat ≤
    (advisedConditionalPrecisionComplexity
      2 2 (by decide) (by decide) A p p r (k - 1) σ).toNat
  exact ENat.toNat_le_toNat hle
    (advisedConditionalPrecisionComplexity_finite
      2 2 (by decide) (by decide) A p p r (k - 1) σ)

private theorem linePrecisionCenter_attained
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        advisedPrecisionComplexityNat d A z r σ =
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex d i)) σ := by
  classical
  let S : Set ℕ :=
    {k | ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ = k}
  let i₀ : ℕ := euclideanPointIndex z r
  have hi₀ :
      dist ((euclideanPresentation d).ι i₀) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  have hS : S.Nonempty := by
    refine ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have hleast (j : ℕ)
      (hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius r) :
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d j)) σ := by
    rw [hmin]
    exact Nat.sInf_le ⟨j, hj, rfl⟩
  have hvalue :
      advisedPrecisionComplexity d A z r σ =
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    apply le_antisymm
    · unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · unfold advisedPrecisionComplexity
      refine le_iInf fun j => le_iInf fun hj => ?_
      exact_mod_cast hleast j hj
  refine ⟨i, hi, ?_⟩
  change (advisedPrecisionComplexity d A z r σ).toNat =
    oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex d i)) σ
  rw [hvalue]
  rfl

/-- A condition center can be ignored without increasing the
advised conditional output complexity beyond the advised output
complexity by more than a uniform constant.
Lutz–Stull (2020), Lemma 2.6, conditional-information bound. -/
theorem advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ ≤
        advisedPrecisionComplexityNat m A y t σ + c := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨c, ?_⟩
  intro σ y p t r
  obtain ⟨i, hi, hmin⟩ :=
    linePrecisionCenter_attained m A y t σ
  have hbound :
      advisedConditionalPrecisionComplexity
          m n hm hn A y p t r σ ≤
        (advisedPrecisionComplexityNat m A y t σ + c : ENat) := by
    unfold advisedConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    have hnat :
        oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i)) σ + c := by
      simpa only [decodeSecond_pairCode] using
        hc (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ)
    have hcost :
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) ≤
        (advisedPrecisionComplexityNat m A y t σ + c : ENat) := by
      rw [hmin]
      exact_mod_cast hnat
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans hcost
  change
    (advisedConditionalPrecisionComplexity
      m n hm hn A y p t r σ).toNat ≤
      advisedPrecisionComplexityNat m A y t σ + c
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn A y p t r σ)]
  exact hbound


private noncomputable def lineAdjacentGridCode
    (a : Fin (refinementAdviceBound 2 + 1))
    (z : BitString × ℕ) : BitString :=
  rationalCoarseGridCode 2
    (rationalConditionalRefinementCode 2 z.1 z.2 a.val) (z.2 + 1)

private theorem lineAdjacentGridCode_computable
    (a : Fin (refinementAdviceBound 2 + 1)) :
    Computable (lineAdjacentGridCode a) := by
  have hargs :
      Computable (fun z : BitString × ℕ => ((z.1, z.2), a.val)) :=
    (Computable.fst.pair Computable.snd).pair (Computable.const a.val)
  have hrefinement :
      Computable (fun z : BitString × ℕ =>
        rationalConditionalRefinementCode 2 z.1 z.2 a.val) := by
    have h := (rationalConditionalRefinementCode_computable 2).comp hargs
    exact h
  have hsuccessor : Computable (fun z : BitString × ℕ => z.2 + 1) := by
    have hsnd : Computable (fun z : BitString × ℕ => z.2) := Computable.snd
    have h := Primrec.succ.to_comp.comp hsnd
    exact h
  have hcode := (rationalCoarseGridCode_computable 2).comp
    (hrefinement.pair hsuccessor)
  exact hcode

/-- A fixed plane point has logarithmically stable advised complexity
between successive dyadic precisions, uniformly in finite advice.
Lutz–Stull (2020), Lemma 2.6, one-step scale bound. -/
theorem linePrecision_step_with_advice
    (A : Set ℕ) (p : PlanePoint) :
    ∃ c : ℝ, ∀ (σ : BitString) (k : ℕ),
      (advisedPrecisionComplexityNat 2 A p (k + 1) σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A p k σ : ℝ) +
          c * Real.logb 2 ((k : ℝ) + 2) + c := by
  classical
  let T := Fin (refinementAdviceBound 2 + 1)
  have hfamily (a : T) :
      ∃ c : ℝ, ∀ (v σ : BitString) (t : ℕ),
        (oraclePrefixComplexityNat A
          (lineAdjacentGridCode a (v, t)) σ : ℝ) ≤
        (oraclePrefixComplexityNat A v σ : ℝ) +
          2 * Real.logb 2 ((t : ℝ) + 1) + c :=
    oracle_precision_parameter_conditional_cost A
      (lineAdjacentGridCode a) (lineAdjacentGridCode_computable a)
  let f : T → ℝ := fun a => Classical.choose (hfamily a)
  have hfamily' (a : T) :
      ∀ (v σ : BitString) (t : ℕ),
        (oraclePrefixComplexityNat A
          (lineAdjacentGridCode a (v, t)) σ : ℝ) ≤
        (oraclePrefixComplexityNat A v σ : ℝ) +
          2 * Real.logb 2 ((t : ℝ) + 1) + f a :=
    Classical.choose_spec (hfamily a)
  let B : ℝ := ∑ a : T, |f a|
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun a ha => abs_nonneg (f a))
  have hBound (a : T) : f a ≤ B := by
    have hsum : |f a| ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum
        (fun b hb => abs_nonneg (f b)) (Finset.mem_univ a)
    exact (le_abs_self (f a)).trans hsum
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  let c : ℝ := 10 + 6 * |cGrid| + B
  refine ⟨c, ?_⟩
  intro σ k
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid p k)
  let U := rationalEuclideanVectorCode 2 (realDyadicGrid p (k + 1))
  let L := Real.logb 2 ((k : ℝ) + 2)
  let Lnext := Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2)
  have hL : 0 ≤ L := linePrecision_log_nonneg k
  have hLnext : 0 ≤ Lnext := linePrecision_log_nonneg (k + 1)
  have hLogNext : Lnext ≤ L + 1 := by
    have hle :
        (((k + 1 : ℕ) : ℝ) + 2) ≤ 2 * ((k : ℝ) + 2) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hle
    rw [Real.logb_mul
      (by norm_num : (2 : ℝ) ≠ 0)
      (show (k : ℝ) + 2 ≠ 0 by positivity)] at hmono
    rw [Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)] at hmono
    dsimp only [Lnext, L]
    linarith only [hmono]
  have hLogPrev :
      Real.logb 2 ((k : ℝ) + 1) ≤ L :=
    linePrecision_log_succ k k le_rfl
  obtain ⟨a, ha, hrefinement⟩ :=
    rationalConditionalRefinementCode_exists p k
  let j : T := ⟨a, Nat.lt_succ_of_lt ha⟩
  have hshift : k + 1 ≤ k + dyadicGridShift 2 := by
    unfold dyadicGridShift
    omega
  have hnext : lineAdjacentGridCode j (V, k) = U := by
    dsimp only [lineAdjacentGridCode, j]
    change
      rationalCoarseGridCode 2
        (rationalConditionalRefinementCode 2
          (rationalEuclideanVectorCode 2 (realDyadicGrid p k)) k a)
          (k + 1) =
        rationalEuclideanVectorCode 2 (realDyadicGrid p (k + 1))
    rw [hrefinement]
    rw [rationalCoarseGridCode_vector,
      rationalDyadicGrid_realDyadicGrid p hshift]
  have hStep :
      (oraclePrefixComplexityNat A U σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) + 2 * L + B := by
    have hh := hfamily' j V σ k
    rw [hnext] at hh
    linarith only [hh, hLogPrev, hBound j]
  have hFine :
      (advisedPrecisionComplexityNat 2 A p (k + 1) σ : ℝ) ≤
        (oraclePrefixComplexityNat A U σ : ℝ) +
          cGrid * Lnext + cGrid := by
    simpa only [U, Lnext] using (hGrid σ p (k + 1)).1
  have hCoarse :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A p k σ : ℝ) +
          cGrid * L + cGrid := by
    simpa only [V, L] using (hGrid σ p k).2
  have hFineError :
      cGrid * Lnext + cGrid ≤ |cGrid| * L + 2 * |cGrid| := by
    have hfirst := mul_le_mul_of_nonneg_right
      (le_abs_self cGrid) hLnext
    have hsecond := mul_le_mul_of_nonneg_left hLogNext (abs_nonneg cGrid)
    linarith only [hfirst, hsecond, le_abs_self cGrid]
  have hCoarseError :
      cGrid * L + cGrid ≤ |cGrid| * L + |cGrid| := by
    have hfirst := mul_le_mul_of_nonneg_right
      (le_abs_self cGrid) hL
    linarith only [hfirst, le_abs_self cGrid]
  have hCoeff : 2 * |cGrid| + 2 ≤ c := by
    dsimp [c]
    linarith [abs_nonneg cGrid, hB]
  have hConst : 3 * |cGrid| + B ≤ c := by
    dsimp [c]
    linarith [abs_nonneg cGrid]
  have hCoeffScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 A p (k + 1) σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A p k σ : ℝ) + c * L + c
  linarith only [hStep, hFine, hCoarse, hFineError, hCoarseError,
    hCoeffScaled, hConst]


/-- Finite-advice separation of distinct line parameters through a
common point. If the two parameter points are within dyadic radius
2⁻ᵏ but separated by at least 2⁻⁽ᵏ⁺¹⁾, then the alternative line
carries the coarse parameters and the conditional abscissa information,
up to logarithmic precision overhead.
Lutz–Stull (2020), Lemma 3.2 and Lemma 2.6. -/
theorem lineAlternative_complexity_with_advice
    (A : Set ℕ) (a b x : ℝ) :
    ∃ C : ℝ, ∀ (σ : BitString) (u v : ℝ) (r k : ℕ),
      u * x + v = a * x + b →
      (u, v) ≠ (a, b) →
      dyadicRadius (k + 1) ≤ dist (lineParameters a b) (lineParameters u v) →
      dist (lineParameters a b) (lineParameters u v) ≤ dyadicRadius k →
      k ≤ r →
      (advisedPrecisionComplexityNat 2 A (lineParameters a b) k σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) A
            (euclideanOne x) (lineParameters a b) (r - k) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A (lineParameters u v) r σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨cUpper, hUpper⟩ :=
    euclideanPointChain_with_advice_upper
      2 2 (by decide) (by decide) A
  obtain ⟨cLower, hLower⟩ :=
    euclideanPointChain_with_advice_lower
      2 2 (by decide) (by decide) A p
  obtain ⟨cSwap, hSwap⟩ :=
    euclideanAppend_with_advice_swap
      2 2 (by decide) (by decide) A
  obtain ⟨cSelf, hSelf⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity
      2 (by decide) A p
  obtain ⟨cStep, hStep⟩ :=
    linePrecision_step_with_advice A p
  obtain ⟨cIntersection, hIntersection⟩ :=
    lineIntersection_information_with_advice A a b x
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  obtain ⟨cZero, hZero⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  let dZero : ℝ :=
    (precisionComplexityNat (euclideanPresentation 2) A p
      (dyadicRadius 0) : ℝ) + (cZero : ℝ)
  have hdZero : 0 ≤ dZero := by
    dsimp [dZero]
    positivity
  let C : ℝ := 30 + |cUpper| + |cLower| + |cSwap| +
    |cSelf| + |cStep| + |cIntersection| + (cIgnore : ℝ) + dZero
  refine ⟨C, ?_⟩
  intro σ u v r k heq hne hsep hclose hkr
  let q : PlanePoint := lineParameters u v
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let pR : ℝ := (advisedPrecisionComplexityNat 2 A p r σ : ℝ)
  let qR : ℝ := (advisedPrecisionComplexityNat 2 A q r σ : ℝ)
  let pK : ℝ := (advisedPrecisionComplexityNat 2 A p k σ : ℝ)
  let pGivenQ : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A p q r r σ : ℝ)
  let qGivenP : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A q p r r σ : ℝ)
  let xGivenP : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      1 2 (by decide) (by decide) A
      (euclideanOne x) p (r - k) r σ : ℝ)
  have hL : 0 ≤ L := linePrecision_log_nonneg r
  have hUpper' :
      (advisedPrecisionComplexityNat (2 + 2) A
        (euclideanAppend p q) r σ : ℝ) ≤
        qR + pGivenQ + cUpper * L + cUpper := by
    simpa only [qR, pGivenQ, L] using hUpper σ p q r
  have hLower' :
      pR + qGivenP ≤
        (advisedPrecisionComplexityNat (2 + 2) A
          (euclideanAppend q p) r σ : ℝ) +
          cLower * L + cLower := by
    simpa only [pR, qGivenP, L] using hLower σ q r
  have hSwap' :
      (advisedPrecisionComplexityNat (2 + 2) A
        (euclideanAppend q p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (2 + 2) A
          (euclideanAppend p q) r σ : ℝ) +
          cSwap * L + cSwap := by
    simpa only [L] using (hSwap σ p q r).2
  have hIntersection' :
      xGivenP ≤ qGivenP + cIntersection * L + cIntersection := by
    simpa only [xGivenP, qGivenP, p, q, L] using
      hIntersection σ u v r k heq hne hsep hkr
  change pK + xGivenP ≤ qR + C * L + C
  by_cases hk0 : k = 0
  · subst k
    have hIgnoreNat :
        advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A p q r r σ ≤
        advisedPrecisionComplexityNat 2 A p r σ + cIgnore :=
      hIgnore σ p q r r
    have hIgnoreReal : pGivenQ ≤ pR + (cIgnore : ℝ) := by
      dsimp only [pGivenQ, pR]
      exact_mod_cast hIgnoreNat
    have hZeroReal : pK ≤ dZero := by
      have hz := hZero σ p 0
      have hz' :
          (advisedPrecisionComplexityNat 2 A p 0 σ : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) A p
              (dyadicRadius 0) : ℝ) + (cZero : ℝ) := by
        exact_mod_cast hz
      simpa only [pK, dZero] using hz'
    have hCoeff :
        cUpper + cLower + cSwap + cIntersection ≤ C := by
      dsimp [C]
      linarith [le_abs_self cUpper, le_abs_self cLower,
        le_abs_self cSwap, abs_nonneg cSelf, abs_nonneg cStep,
        le_abs_self cIntersection, hdZero,
        (Nat.cast_nonneg cIgnore : (0 : ℝ) ≤ (cIgnore : ℝ))]
    have hConst :
        cUpper + cLower + cSwap + cIntersection +
          (cIgnore : ℝ) + dZero ≤ C := by
      dsimp [C]
      linarith [le_abs_self cUpper, le_abs_self cLower,
        le_abs_self cSwap, abs_nonneg cSelf, abs_nonneg cStep,
        le_abs_self cIntersection]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hUpper', hLower', hSwap', hIntersection',
      hIgnoreReal, hZeroReal, hScaled, hConst]
  · have hk : 1 ≤ k := by omega
    have hpred : k - 1 + 1 = k := by omega
    have hprevr : k - 1 ≤ r := by omega
    let pPrev : ℝ :=
      (advisedPrecisionComplexityNat 2 A p (k - 1) σ : ℝ)
    let self : ℝ :=
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A p p r (k - 1) σ : ℝ)
    have hBallNat :=
      lineConditionBallInclusion_with_advice
        A p q σ r k
          (by simpa only [p, q, dist_comm] using hclose)
          hk hkr
    have hBall : pGivenQ ≤ self := by
      dsimp only [pGivenQ, self]
      exact_mod_cast hBallNat
    have hSelf' :
        pPrev + self ≤ pR + cSelf * L + cSelf := by
      simpa only [pPrev, self, pR, L] using hSelf σ r (k - 1) hprevr
    have hStep0 :
        pK ≤ pPrev +
          cStep * Real.logb 2 (((k - 1 : ℕ) : ℝ) + 2) + cStep := by
      have h := hStep σ (k - 1)
      rw [hpred] at h
      simpa only [pK, pPrev] using h
    have hLogStep :
        Real.logb 2 (((k - 1 : ℕ) : ℝ) + 2) ≤ L := by
      simpa only [L] using linePrecision_log_mono (k - 1) r hprevr
    have hStepNonneg :
        0 ≤ Real.logb 2 (((k - 1 : ℕ) : ℝ) + 2) :=
      linePrecision_log_nonneg (k - 1)
    have hStepMul₁ := mul_le_mul_of_nonneg_right
      (le_abs_self cStep) hStepNonneg
    have hStepMul₂ := mul_le_mul_of_nonneg_left
      hLogStep (abs_nonneg cStep)
    have hStep' :
        pK ≤ pPrev + |cStep| * L + |cStep| := by
      linarith only [hStep0, hStepMul₁, hStepMul₂, le_abs_self cStep]
    have hCoeff :
        cUpper + cLower + cSwap + cSelf +
          |cStep| + cIntersection ≤ C := by
      dsimp [C]
      linarith [le_abs_self cUpper, le_abs_self cLower,
        le_abs_self cSwap, le_abs_self cSelf,
        le_abs_self cIntersection, hdZero,
        (Nat.cast_nonneg cIgnore : (0 : ℝ) ≤ (cIgnore : ℝ))]
    have hConst :
        cUpper + cLower + cSwap + cSelf +
          |cStep| + cIntersection ≤ C := hCoeff
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hUpper', hLower', hSwap', hIntersection',
      hBall, hSelf', hStep', hScaled, hConst]

end Kolmogorov.PointToSet
