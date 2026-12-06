/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainUniform
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Lutz–Stull Lemma A.1(ii) for plain precision complexity, uniform form

`K_{r,s}(z | z) + K_s(z) = K_r(z) + O(log r) + O(log log ‖z‖)` for `s ≤ r`,
with one constant for all points and precisions.  This is the empty-advice case
of `advisedSelfChain_uniform`, moved to plain complexity through the four
uniform advice bridges.
-/

namespace Kolmogorov.PointToSet

private theorem scu_conditional_le_advised_nil (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      conditionalPrecisionComplexityNat m n hm hn A y p t r ≤
        advisedConditionalPrecisionComplexityNat m n hm hn A y p t r [] + c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A (fun w : BitString => pairCode w [])
    (pairCode_computable.comp (Computable.id.pair (Computable.const [])))
  refine ⟨c, fun y p t r => ?_⟩
  have h : conditionalPrecisionComplexity m n hm hn A y p t r ≤
      advisedConditionalPrecisionComplexity m n hm hn A y p t r [] + (c : ENat) := by
    unfold conditionalPrecisionComplexity advisedConditionalPrecisionComplexity
    refine iSup₂_le fun j hj => ?_
    refine le_trans ?_ (add_le_add (le_iSup₂_of_le j hj le_rfl) le_rfl)
    rw [ENat.iInf_add]
    refine le_iInf fun i => ?_
    rw [ENat.iInf_add]
    refine le_iInf fun hi => ?_
    refine iInf₂_le_of_le i hi ?_
    have := hc (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j))
    simp only [oracleConditionalIndexComplexity]
    exact_mod_cast this
  unfold conditionalPrecisionComplexityNat advisedConditionalPrecisionComplexityNat
  have hfin := advisedConditionalPrecisionComplexity_finite m n hm hn A y p t r []
  have := ENat.toNat_le_toNat h (by simpa using hfin)
  rwa [ENat.toNat_add hfin (ENat.natCast_ne_top c), ENat.toNat_natCast] at this

/-- **Lutz–Stull Lemma A.1(ii), uniform form, plain complexity.** -/
theorem euclideanSelfChain_uniform (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ), s ≤ r →
      ((precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius s) : ℝ) +
          (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖z‖ + 2) + 1) + c) ∧
      ((precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius s) : ℝ) +
          (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius r) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) +
          2 * Real.logb 2 (Real.logb 2 (‖z‖ + 2) + 1) + c) := by
  obtain ⟨c₀, h₀⟩ := advisedSelfChain_uniform n hn A
  obtain ⟨cP, hP⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n A
  obtain ⟨cC, hC⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    n n hn hn A
  obtain ⟨cC', hC'⟩ := scu_conditional_le_advised_nil n n hn hn A
  refine ⟨|c₀| + cP + cC + cC', fun z r s hsr => ?_⟩
  obtain ⟨hF, hR⟩ := h₀ z [] r s hsr
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hPr : (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius r) : ℝ) ≤
      advisedPrecisionComplexityNat n A z r [] := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n A z r
  have hPs : (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius s) : ℝ) ≤
      advisedPrecisionComplexityNat n A z s [] := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n A z s
  have hAr : (advisedPrecisionComplexityNat n A z r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius r) : ℝ) + cP := by
    exact_mod_cast hP [] z r
  have hAs : (advisedPrecisionComplexityNat n A z s [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius s) : ℝ) + cP := by
    exact_mod_cast hP [] z s
  have hAC : (advisedConditionalPrecisionComplexityNat n n hn hn A z z r s [] : ℝ) ≤
      (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) + cC := by
    exact_mod_cast hC [] z z r s
  have hCA : (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat n n hn hn A z z r s [] : ℝ) + cC' := by
    exact_mod_cast hC' z z r s
  have hcL : c₀ * Real.logb 2 ((r : ℝ) + 2) ≤
      (|c₀| + cP + cC + cC') * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by
      have := le_abs_self c₀
      have : (0 : ℝ) ≤ cP := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ cC := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ cC' := Nat.cast_nonneg _
      linarith) hL
  have ha := le_abs_self c₀
  have h1 : (0 : ℝ) ≤ cP := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ cC := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ cC' := Nat.cast_nonneg _
  constructor
  · linarith only [hF, hPr, hAs, hAC, hcL, ha, h1, h2, h3]
  · linarith only [hR, hPs, hCA, hAr, hcL, ha, h1, h2, h3]

end Kolmogorov.PointToSet
