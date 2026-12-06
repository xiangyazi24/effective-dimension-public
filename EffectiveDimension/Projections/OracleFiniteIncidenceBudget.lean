/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OracleBudgetCount
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The counting implication of a finite incidence certificate -/

namespace Kolmogorov.PointToSet

/-- A finite incidence lower count for distinct line words and their actual
oracle budget imply the complexity gain. The hypotheses are an incidence
certificate, not a complexity conclusion or a thin-tube assumption. -/
theorem oracleComplexity_add_gain_lt_of_finite_incidence
    (A : Set ℕ) (line condition : BitString) (U : Finset BitString)
    (a M n : ℕ) (gain loss F B₁ B₂ : ℝ) (hF : 0 < F) (hM : 0 < M)
    (hU : ∀ u ∈ U, oraclePrefixComplexity A u [] ≤ (a:ENat))
    (ha : (a:ℝ) ≤ (oracleComplexity A line:ℝ) + B₁*Real.logb 2 ((n:ℝ)+2))
    (hrow : (oraclePrefixComplexityNat A line condition:ℝ) -
      B₂*Real.logb 2 ((n:ℝ)+2) ≤ Real.logb 2 (M:ℝ))
    (hinc : F*(M:ℝ)*(2:ℝ)^((gain-loss)*(n:ℝ)) ≤ (U.card:ℝ)) :
    (oraclePrefixComplexityNat A line condition:ℝ) + (gain-loss)*(n:ℝ)
      - (B₁+B₂)*Real.logb 2 ((n:ℝ)+2) - 1 + Real.logb 2 F <
      (oracleComplexity A line:ℝ) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hpower : (0:ℝ) < (2:ℝ)^((gain-loss)*(n:ℝ)) := by positivity
  have hcnt : (U.card:ℝ) < (2:ℝ)^((a:ℝ)+1) := by
    have h := oracleBudget_card_lt A [] a U hU
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
    exact_mod_cast h
  have hlt := hinc.trans_lt hcnt
  have hLog := Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
    (mul_pos (mul_pos hF hM') hpower) hlt
  rw [Real.logb_mul (mul_pos hF hM').ne' hpower.ne',
    Real.logb_mul hF.ne' hM'.ne',
    Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1),
    Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at hLog
  linarith only [hLog,ha,hrow]

end Kolmogorov.PointToSet
