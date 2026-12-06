/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicCellSemidecision

namespace Kolmogorov.PointToSet

open scoped Computability

private def swapDyadicCellCondition (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem swapDyadicCellCondition_computable :
    Computable swapDyadicCellCondition := by
  unfold swapDyadicCellCondition
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

/-- The advice-only dyadic-cell cardinality estimate, with the cost of
self-delimiting the threshold. Csörnyei–Stull (2025), p. 6, equation (10). -/
theorem dyadicCellComplexityFiber_cardinality_advice_only (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (bound n : ℕ) (w : BitString) (Q : DyadicCellCode),
        Q ∈ dyadicCellComplexityFiber A bound n w →
        (oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) ≤
          Real.logb 2
              ((dyadicCellComplexityFiber A bound n w).card : ℝ) +
            4 * Real.logb 2 ((n : ℝ) + 2) +
            2 * Real.logb 2 ((bound : ℝ) + 2) + c := by
  obtain ⟨cFiber, hcFiber0, hcFiber⟩ :=
    dyadicCellComplexityRelation_cardinality A
  obtain ⟨cRemove, hcRemove⟩ :=
    oracle_conditional_remove_short_info A
  obtain ⟨cNat, hcNat⟩ := oracleNatComplexity_log_bound A
  obtain ⟨cSwap, hcSwap⟩ :=
    oracle_condition_map_le A swapDyadicCellCondition
      swapDyadicCellCondition_computable
  refine ⟨cFiber + (cRemove : ℝ) + max cNat 0 + (cSwap : ℝ), ?_, ?_⟩
  · have hRemove0 : (0 : ℝ) ≤ (cRemove : ℝ) := by
      exact_mod_cast (Nat.zero_le cRemove)
    have hSwap0 : (0 : ℝ) ≤ (cSwap : ℝ) := by
      exact_mod_cast (Nat.zero_le cSwap)
    have hNat0 : (0 : ℝ) ≤ max cNat 0 := le_max_right _ _
    linarith only [hcFiber0, hRemove0, hNat0, hSwap0]
  · intro bound n w Q hQ
    have hFiber := hcFiber bound n w Q hQ
    have hRemove :=
      hcRemove (dyadicCellWord n Q) w (natBits bound)
    have hSwap := hcSwap (dyadicCellWord n Q)
      (pairCode w (natBits bound))
    have hSwap' :
        oraclePrefixComplexityNat A (dyadicCellWord n Q)
            (pairCode w (natBits bound)) ≤
          oraclePrefixComplexityNat A (dyadicCellWord n Q)
              (pairCode (natBits bound) w) + cSwap := by
      simpa only [swapDyadicCellCondition, decodeSecond_pairCode,
        decodeFirst_pairCode] using hSwap
    have hRemoveReal :
        (oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) ≤
          (oraclePrefixComplexityNat A (dyadicCellWord n Q)
            (pairCode w (natBits bound)) : ℝ) +
          (oracleComplexity A (natBits bound) : ℝ) +
          (cRemove : ℝ) := by
      exact_mod_cast hRemove
    have hSwapReal :
        (oraclePrefixComplexityNat A (dyadicCellWord n Q)
            (pairCode w (natBits bound)) : ℝ) ≤
          (oraclePrefixComplexityNat A (dyadicCellWord n Q)
            (pairCode (natBits bound) w) : ℝ) +
          (cSwap : ℝ) := by
      exact_mod_cast hSwap'
    have hNatBound := hcNat bound
    change (oracleComplexity A (natBits bound) : ℝ) ≤
      2 * Real.logb 2 ((bound : ℝ) + 1) + cNat at hNatBound
    have hlog :
        Real.logb 2 ((bound : ℝ) + 1) ≤
          Real.logb 2 ((bound : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have hbound0 : (0 : ℝ) ≤ (bound : ℝ) :=
        Nat.cast_nonneg bound
      linarith
    have hlogDouble := mul_le_mul_of_nonneg_left hlog
      (by norm_num : (0 : ℝ) ≤ 2)
    have hNatMax : cNat ≤ max cNat 0 := le_max_left _ _
    linarith only [hRemoveReal, hSwapReal, hFiber, hNatBound,
      hlogDouble, hNatMax]

end Kolmogorov.PointToSet
