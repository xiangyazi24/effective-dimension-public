/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicCellSemidecision
import Mathlib.Tactic.NormNum

/-!
# Nonempty complexity-bounded dyadic cell fibers

Normalized addresses provide explicit witnesses once the complexity
threshold reaches the cost of their cell words. For an optimal conditional
prefix machine, a zero-length description is impossible because every
conditional output is producible and the halting domain is prefix-free.

Reference: Csörnyei–Stull (2025), p. 6, equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

/-- A normalized cell whose conditional prefix complexity meets the
threshold belongs to the finite complexity-bounded fiber.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityFiber_nonempty_of_threshold
    {A : Set ℕ} {n : ℕ} {w : BitString} {bound : ℕ}
    (h : ∃ Q : DyadicCellCode,
      (∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n) ∧
      oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ bound) :
    (dyadicCellComplexityFiber A bound n w).Nonempty := by
  obtain ⟨Q, hQ, hK⟩ := h
  exact ⟨Q,
    (mem_dyadicCellComplexityFiber A bound n w Q).mpr ⟨hQ, hK⟩⟩

private theorem zeroDyadicCell_normalized (n : ℕ) :
    ∀ i, 0 ≤ (0 : DyadicCellCode) i ∧
      (0 : DyadicCellCode) i < (2 : ℤ) ^ n := by
  intro i
  constructor
  · simp
  · change (0 : ℤ) < (2 : ℤ) ^ n
    exact pow_pos (by norm_num : (0 : ℤ) < 2) n

/-- At every scale and advice string, the all-zero cell witnesses
nonemptiness as soon as the threshold is at least its conditional
complexity. Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityFiber_nonempty_of_zeroCell_bound
    (A : Set ℕ) (n : ℕ) (w : BitString) (bound : ℕ)
    (hbound :
      oraclePrefixComplexityNat A (dyadicCellWord n (0 : DyadicCellCode)) w ≤
        bound) :
    (dyadicCellComplexityFiber A bound n w).Nonempty := by
  apply dyadicCellComplexityFiber_nonempty_of_threshold
  exact ⟨0, zeroDyadicCell_normalized n, hbound⟩

/-- The cost of the normalized all-zero cell is a finite, explicit
sufficient threshold for every oracle, scale, and advice.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityFiber_nonempty_at_zeroCell_cost
    (A : Set ℕ) (n : ℕ) (w : BitString) :
    (dyadicCellComplexityFiber A
      (oraclePrefixComplexityNat A
        (dyadicCellWord n (0 : DyadicCellCode)) w) n w).Nonempty := by
  exact dyadicCellComplexityFiber_nonempty_of_zeroCell_bound
    A n w _ le_rfl

/-- The scale-zero cell with empty advice has a nonempty fiber at
the explicitly specified natural complexity threshold.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityFiber_scale_zero_nonempty (A : Set ℕ) :
    (dyadicCellComplexityFiber A
      (oraclePrefixComplexityNat A
        (dyadicCellWord 0 (0 : DyadicCellCode)) [])
      0 []).Nonempty :=
  dyadicCellComplexityFiber_nonempty_at_zeroCell_cost A 0 []

private theorem oraclePrefixComplexityNat_positive
    (A : Set ℕ) (z w : BitString) :
    0 < oraclePrefixComplexityNat A z w := by
  by_contra h
  have hzero : oraclePrefixComplexityNat A z w = 0 :=
    Nat.eq_zero_of_not_pos h
  have hshort : shortestConditionalProgram A w z = [] := by
    cases hp : shortestConditionalProgram A w z with
    | nil => rfl
    | cons b bs =>
        have hlen := shortestConditionalProgram_length A w z
        rw [hp, hzero] at hlen
        simp at hlen
  have hp : produces (optimalOraclePrefix A) ([] : BitString) w z := by
    simpa only [hshort] using shortestConditionalProgram_produces A w z
  let z' : BitString := z ++ [true]
  have hneq : z' ≠ z := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [z', List.length_append, List.length_singleton] at hlen
    omega
  have hq : produces (optimalOraclePrefix A)
      (shortestConditionalProgram A w z') w z' :=
    shortestConditionalProgram_produces A w z'
  have hprefix : ([] : BitString) <+:
      shortestConditionalProgram A w z' := by simp
  have heqprog : ([] : BitString) =
      shortestConditionalProgram A w z' :=
    (exists_optimalOraclePrefix_spec A).2.1.eq_of_prefix hp hq hprefix
  rw [← heqprog] at hq
  exact hneq (Part.mem_unique hp hq).symm

/-- A zero complexity threshold cannot admit a normalized dyadic cell:
the optimal conditional prefix machine has no empty halting program
in any context. Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityFiber_not_nonempty_zero
    (A : Set ℕ) (n : ℕ) (w : BitString) :
    ¬ (dyadicCellComplexityFiber A 0 n w).Nonempty := by
  rintro ⟨Q, hQ⟩
  have hK :=
    ((mem_dyadicCellComplexityFiber A 0 n w Q).mp hQ).2
  have hpos :=
    oraclePrefixComplexityNat_positive A (dyadicCellWord n Q) w
  omega

end Kolmogorov.PointToSet
