/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicCountingLemmas
import EffectiveDimension.Projections.DyadicScaleConditioned

/-!
# Conditional complexity across dyadic scales

The finite shortest-program count applies to the concrete integer
ancestor relation. The two-precision comparison is an application of
the oracle-relative prefix string chain upper bound.

Reference: Csörnyei–Stull, Proposition 3.4, equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

/-- In a fixed coarse geometric dyadic cell, fewer than (2^{L+1})
fine cells have conditional complexity at most (L). This is the
shortest-program counting half of Csörnyei–Stull, Proposition 3.4,
equation (10). -/
theorem dyadic_geometric_low_complexity_card_lt
    (A : Set ℕ) (n : ℕ) (P : Finset DyadicCellCode)
    (hP : IsNormalizedDyadicFamily n P)
    (m L : ℕ) (Q : DyadicCellCode) :
    (P.filter (fun T =>
      dyadicAncestorAddress m n T = Q ∧
      oraclePrefixComplexity A (dyadicCellWord n T)
        (dyadicCellWord m Q) ≤ (L : ENat))).card < 2 ^ (L + 1) := by
  have hfilter :
      P.filter (fun T =>
        dyadicAncestorAddress m n T = Q ∧
        oraclePrefixComplexity A (dyadicCellWord n T)
          (dyadicCellWord m Q) ≤ (L : ENat)) =
      (dyadicAddressFamily n P).cells.filter (fun T =>
        dyadicCellInside (dyadicAddressFamily n P) m n T Q ∧
        oraclePrefixComplexity A (dyadicCellWord n T)
          (dyadicCellWord m Q) ≤ (L : ENat)) := by
    classical
    ext T
    simp only [Finset.mem_filter]
    simp [dyadicAddressFamily, dyadicCellInside]
  rw [hfilter]
  exact dyadic_low_complexity_card_lt A
    (dyadicAddressFamily n P) hP m L Q

/-- Fine-cell complexity is bounded by the complexity of its coarse
ancestor plus the fine-cell complexity conditional on that ancestor,
with one logarithmic overhead coefficient independent of both scales,
the address, and the oracle. This is the upper chain-rule direction
in Csörnyei–Stull, Proposition 3.4, equation (10). -/
theorem oracle_dyadic_two_precision_symmetry (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ m n : ℕ, ∀ Q : DyadicCellCode,
        m ≤ n →
        (oracleComplexity A (dyadicCellWord n Q) : ℝ) ≤
          (oraclePrefixComplexityNat A (dyadicCellWord n Q)
            (dyadicCellWord m (dyadicAncestorAddress m n Q)) : ℝ) +
          (oracleComplexity A
            (dyadicCellWord m (dyadicAncestorAddress m n Q)) : ℝ) +
          c * Real.logb 2 ((n : ℝ) + 2) +
          c * Real.logb 2 ((m : ℝ) + 2) + c := by
  obtain ⟨c₁, hc₁⟩ := oracle_string_chain_quantitative A
  obtain ⟨c₂, hc₂⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  let c := max (c₁ + (c₂ : ℝ)) 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcc : c₁ + (c₂ : ℝ) ≤ c := le_max_left _ _
  refine ⟨c, hc0, ?_⟩
  intro m n Q hmn
  let v := dyadicCellWord m (dyadicAncestorAddress m n Q)
  let u := dyadicCellWord n Q
  have hchain :
      (oracleComplexity A (pairCode v u) : ℝ) ≤
        (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) + c₁ :=
    (hc₁ v u).1
  have hprojectNat :
      oracleComplexity A u ≤ oracleComplexity A (pairCode v u) + c₂ := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hc₂ (pairCode v u) []
  have hproject :
      (oracleComplexity A u : ℝ) ≤
        (oracleComplexity A (pairCode v u) : ℝ) + (c₂ : ℝ) := by
    exact_mod_cast hprojectNat
  have hmLog : 0 ≤ Real.logb 2 ((m : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))])
  have hnLog : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
  have hmCost := mul_nonneg hc0 hmLog
  have hnCost := mul_nonneg hc0 hnLog
  calc
    (oracleComplexity A u : ℝ) ≤
        (oracleComplexity A (pairCode v u) : ℝ) + (c₂ : ℝ) :=
      hproject
    _ ≤ (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) +
          c₁ + (c₂ : ℝ) := by
      linarith only [hchain]
    _ ≤ (oraclePrefixComplexityNat A u v : ℝ) +
          (oracleComplexity A v : ℝ) +
          c * Real.logb 2 ((n : ℝ) + 2) +
          c * Real.logb 2 ((m : ℝ) + 2) + c := by
      linarith only [hcc, hmCost, hnCost]

end Kolmogorov.PointToSet
