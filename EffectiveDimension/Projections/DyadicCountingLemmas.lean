/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentrationDecision
import EffectiveDimension.Projections.DyadicCardinalityCoding
import EffectiveDimension.Oracle.ShortestProgram
import KolmogorovMathlib.Complexity.Incompressibility
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conditional counting for planar dyadic cells

For a normalized scale-n family P = F.cells, a scale-m cell Q, and m ≤ n,
the number of T ∈ P with dyadicCellInside F m n T Q and conditional
complexity at most L, given dyadicCellWord m Q, is at most
2 ^ (L + c + 2 * log₂ (n + 2)). One constant c works for all oracles,
scales, thresholds, cells, and normalized finite families.

Here oraclePrefixComplexity A x w means the complexity of output x
given condition w. Shortest programs give the stronger strict bound
2 ^ (L + 1), so the real-exponent estimate uses c = 1.
The count holds for arbitrary scales; no ordering premise is required.
Equation (10) bounds complexity from family cardinality and does not give
this upper cardinality bound by reversing its inequality.

Supplying a coarse cell as advice costs at most one constant for each
fixed oracle. This follows by computing the empty condition from the
supplied condition. No geometric descendant interpolation is used.

Reference: Csörnyei–Stull, Proposition 3.4 and equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

open Classical in
/-- For a normalized family, the number of cells inside a specified coarse
cell with conditional complexity at most L is less than 2 ^ (L + 1).
The estimate is uniform in the oracle, both scales, and both cell addresses.
Csörnyei–Stull, Proposition 3.4, conditional-complexity counting step. -/
theorem dyadic_low_complexity_card_lt (A : Set ℕ) {n : ℕ}
    (F : DyadicFamilyIndex DyadicCellCode n)
    (hF : IsNormalizedDyadicFamily n F.cells)
    (m L : ℕ) (Q : DyadicCellCode) :
    (F.cells.filter (fun T => dyadicCellInside F m n T Q ∧
      oraclePrefixComplexity A (dyadicCellWord n T)
        (dyadicCellWord m Q) ≤ (L : ENat))).card < 2 ^ (L + 1) := by
  classical
  let S := F.cells.filter (fun T => dyadicCellInside F m n T Q ∧
    oraclePrefixComplexity A (dyadicCellWord n T)
      (dyadicCellWord m Q) ≤ (L : ENat))
  let f : DyadicCellCode → BitString := fun T =>
    shortestConditionalProgram A (dyadicCellWord m Q) (dyadicCellWord n T)
  have hcard : S.card ≤ (programsLe L).toFinset.card := by
    apply Finset.card_le_card_of_injOn f
    · intro T hT
      apply List.mem_toFinset.mpr
      apply mem_programsLe
      change (shortestConditionalProgram A (dyadicCellWord m Q)
        (dyadicCellWord n T)).length ≤ L
      rw [shortestConditionalProgram_length]
      apply ENat.natCast_le_natCast.mp
      rw [oraclePrefixComplexity_coe]
      exact (Finset.mem_filter.mp hT).2.2
    · intro T hT U hU hTU
      have hpT := shortestConditionalProgram_produces A
        (dyadicCellWord m Q) (dyadicCellWord n T)
      have hpU := shortestConditionalProgram_produces A
        (dyadicCellWord m Q) (dyadicCellWord n U)
      change f T = f U at hTU
      change produces (optimalOraclePrefix A) (f T)
        (dyadicCellWord m Q) (dyadicCellWord n T) at hpT
      change produces (optimalOraclePrefix A) (f U)
        (dyadicCellWord m Q) (dyadicCellWord n U) at hpU
      rw [← hTU] at hpU
      exact ((dyadicCellWord_eq_iff n n T U
        (fun i => (hF T (Finset.mem_filter.mp hT).1 i).1)
        (fun i => (hF U (Finset.mem_filter.mp hU).1 i).1)).mp
          (Part.mem_unique hpT hpU)).2
  calc
    S.card ≤ (programsLe L).toFinset.card := hcard
    _ ≤ (programsLe L).length := List.toFinset_card_le _
    _ < (programsLe L).length + 1 := Nat.lt_succ_self _
    _ = 2 ^ (L + 1) := length_programsLe_add_one L

open Classical in
/-- One nonnegative constant, chosen before all oracles and finite data,
bounds the count by two to L + c + 2 * log₂ (n + 2).
Csörnyei–Stull, Proposition 3.4, coarse-scale counting estimate. -/
theorem dyadic_low_complexity_card_le :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (A : Set ℕ) (n : ℕ) (F : DyadicFamilyIndex DyadicCellCode n),
        IsNormalizedDyadicFamily n F.cells →
        ∀ (m L : ℕ) (Q : DyadicCellCode),
          ((F.cells.filter (fun T => dyadicCellInside F m n T Q ∧
            oraclePrefixComplexity A (dyadicCellWord n T)
              (dyadicCellWord m Q) ≤ (L : ENat))).card : ℝ) ≤
            (2 : ℝ) ^
              ((L : ℝ) + c + 2 * Real.logb 2 ((n : ℝ) + 2)) := by
  classical
  refine ⟨1, by norm_num, ?_⟩
  intro A n F hF m L Q
  have hcount := dyadic_low_complexity_card_lt A F hF m L Q
  have hbound :
      ((F.cells.filter (fun T => dyadicCellInside F m n T Q ∧
        oraclePrefixComplexity A (dyadicCellWord n T)
          (dyadicCellWord m Q) ≤ (L : ENat))).card : ℝ) ≤
        (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast hcount.le
  have hlog : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
  calc
    ((F.cells.filter (fun T => dyadicCellInside F m n T Q ∧
      oraclePrefixComplexity A (dyadicCellWord n T)
        (dyadicCellWord m Q) ≤ (L : ENat))).card : ℝ) ≤
        (2 : ℝ) ^ (L + 1) := hbound
    _ = (2 : ℝ) ^ ((L : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Real.rpow_natCast (2 : ℝ) (L + 1)).symm
    _ ≤ (2 : ℝ) ^
        ((L : ℝ) + 1 + 2 * Real.logb 2 ((n : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hlog])

/-- Supplying finite advice increases prefix complexity by at most one
oracle-dependent constant, uniformly in both words.
Csörnyei–Stull, Proposition 3.4 and equations (10)–(11). -/
theorem oraclePrefixComplexity_le_empty_advice (A : Set ℕ) :
    ∃ c : ℕ, ∀ z v : BitString,
      oraclePrefixComplexity A z v ≤
        oraclePrefixComplexity A z [] + (c : ENat) := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨c, ?_⟩
  intro z v
  have hcast : (oraclePrefixComplexityNat A z v : ENat) ≤
      ((oraclePrefixComplexityNat A z [] + c : ℕ) : ENat) :=
    ENat.natCast_le_natCast.mpr (hc z v)
  simpa only [Nat.cast_add, oraclePrefixComplexity_coe] using hcast

/-- Conditioning on a dyadic cell costs at most one constant, independent
of its scale, address, and the output word.
Csörnyei–Stull, Proposition 3.4 and equations (10)–(11). -/
theorem dyadicCell_condition_le_empty (A : Set ℕ) :
    ∃ c : ℕ, ∀ m (Q : DyadicCellCode) (z : BitString),
      oraclePrefixComplexity A z (dyadicCellWord m Q) ≤
        oraclePrefixComplexity A z [] + (c : ENat) := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexity_le_empty_advice A
  exact ⟨c, fun m Q z => hc z (dyadicCellWord m Q)⟩

/-- The same advice bound holds simultaneously for every pair of dyadic
precisions and addresses, with the output word in the first argument.
Csörnyei–Stull, Proposition 3.4, two-precision conditional comparison. -/
theorem dyadicCell_two_precision_condition_le_empty (A : Set ℕ) :
    ∃ c : ℕ, ∀ n m (T Q : DyadicCellCode),
      oraclePrefixComplexity A (dyadicCellWord n T) (dyadicCellWord m Q) ≤
        oraclePrefixComplexity A (dyadicCellWord n T) [] + (c : ENat) := by
  obtain ⟨c, hc⟩ := dyadicCell_condition_le_empty A
  exact ⟨c, fun n m T Q => hc m Q (dyadicCellWord n T)⟩

end Kolmogorov.PointToSet
