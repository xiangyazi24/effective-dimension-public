/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionPrecision
import EffectiveDimension.Projections.OracleBudgetCount

/-!
# Lutz–Stull, Bounding the Dimension of Points on a Line, Lemma 3(ii)

For arXiv:1612.00143v3, we refute the printed plus signs and give the
correct conditioning-precision estimate with both costs subtracted.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The complexity of `(t, 1)` exceeds any prescribed bound for some `t`. -/
private theorem exists_large_pair_complexity (A : Set ℕ) (M : ℕ) :
    ∃ t : ℕ, M < oracleNatComplexity A (Nat.pair t 1) := by
  by_contra! h
  have hfin := oracleBudget_set_finite A [] M
  have hinj : Function.Injective (fun t : ℕ => natBits (Nat.pair t 1)) := by
    intro t u htu
    have hp := congrArg (fun k : ℕ => k.unpair.1) (natBits_injective htu)
    simpa only [Nat.unpair_pair] using hp
  have hmap : Set.MapsTo (fun t : ℕ => natBits (Nat.pair t 1)) Set.univ
      {z : BitString | oraclePrefixComplexity A z [] ≤ (M : ENat)} := by
    intro t _
    change oraclePrefixComplexity A (natBits (Nat.pair t 1)) [] ≤ (M : ENat)
    rw [← oraclePrefixComplexity_coe]
    exact ENat.natCast_le_natCast.mpr (h t)
  exact Set.infinite_univ (hfin.of_injOn hmap hinj.injOn)

/-- For any proposed constant in the printed Lemma 3(ii), an increment
of one already violates the printed lower inequality. -/
theorem lutzStull1612_lemma3ii_counterexample
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) (c : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    ∃ t : ℕ,
      (conditionalPrecisionComplexityNat m n hm hn A x y r (t + 1) : ℝ) <
        (conditionalPrecisionComplexityNat m n hm hn A x y r t : ℝ) -
          (n : ℝ) - 2 * Real.logb 2 (1 + 1) +
          (oracleNatComplexity A (Nat.pair t 1) : ℝ) + c := by
  obtain ⟨t, ht⟩ := exists_large_pair_complexity A (n + 2)
  refine ⟨t, ?_⟩
  have hmono : (conditionalPrecisionComplexityNat m n hm hn A x y r (t + 1) : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y r t : ℝ) := by
    exact_mod_cast (conditionalPrecisionNat_condition_antitone m n hm hn A x y r
      (Nat.le_succ t))
  have ht' : (n : ℝ) + 2 < (oracleNatComplexity A (Nat.pair t 1) : ℝ) := by
    exact_mod_cast ht
  rw [one_add_one_eq_two, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  linarith only [hmono, ht', Nat.cast_nonneg (α := ℝ) c]

/-- Lemma 3(ii) with the precision-code cost and the constant subtracted
in the lower bound. The estimate also holds relative to any fixed oracle. -/
theorem lutzStull1612_lemma3ii
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
        (r t s : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn A x y r (t + s) : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r t : ℝ) ∧
      (conditionalPrecisionComplexityNat m n hm hn A x y r t : ℝ) -
          (n : ℝ) * s - 2 * Real.logb 2 (1 + (s : ℝ)) -
          (oracleNatComplexity A (Nat.pair t s) : ℝ) - c ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r (t + s) : ℝ) := by
  obtain ⟨C, hC⟩ := conditionalPrecisionNat_condition_increment m n hm hn A
  refine ⟨⌈C⌉₊, fun x y r t s => ⟨(hC x y r t s).1, ?_⟩⟩
  linarith only [(hC x y r t s).2, Nat.le_ceil C]

end Kolmogorov.PointToSet
