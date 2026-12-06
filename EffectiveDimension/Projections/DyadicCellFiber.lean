/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicCellEnumerator
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

namespace Kolmogorov.PointToSet

private def dyadicCellCodeOfPair (p : ℕ × ℕ) : DyadicCellCode :=
  fun i => if i = 0 then (p.1 : ℤ) else (p.2 : ℤ)

private theorem dyadicCellCodeOfPair_zero (p : ℕ × ℕ) :
    dyadicCellCodeOfPair p 0 = (p.1 : ℤ) := by
  simp [dyadicCellCodeOfPair]

private theorem dyadicCellCodeOfPair_one (p : ℕ × ℕ) :
    dyadicCellCodeOfPair p 1 = (p.2 : ℤ) := by
  norm_num [dyadicCellCodeOfPair]

/-- The finite family of all integer address codes in the normalized
scale-n chart, obtained from the two bounded coordinate ranges.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
private def normalizedDyadicCellCodes (n : ℕ) : Finset DyadicCellCode :=
  ((Finset.range (2 ^ n)).product (Finset.range (2 ^ n))).image
    dyadicCellCodeOfPair

private theorem normalizedDyadicCellCodes_normalized (n : ℕ) :
    IsNormalizedDyadicFamily n (normalizedDyadicCellCodes n) := by
  intro Q hQ i
  rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp0, hp1⟩
  have h0 : p.1 < 2 ^ n := Finset.mem_range.mp hp0
  have h1 : p.2 < 2 ^ n := Finset.mem_range.mp hp1
  fin_cases i
  · simp only [dyadicCellCodeOfPair]
    exact ⟨by positivity, by exact_mod_cast h0⟩
  · simp only [dyadicCellCodeOfPair]
    exact ⟨by positivity, by exact_mod_cast h1⟩

private theorem normalizedDyadicCellCodes_contains {n : ℕ}
    {Q : DyadicCellCode}
    (hQ : ∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n) :
    Q ∈ normalizedDyadicCellCodes n := by
  apply Finset.mem_image.mpr
  refine ⟨((Q 0).toNat, (Q 1).toNat), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      have h := (hQ 0).2
      rw [← Int.toNat_of_nonneg (hQ 0).1] at h
      exact_mod_cast h
    · apply Finset.mem_range.mpr
      have h := (hQ 1).2
      rw [← Int.toNat_of_nonneg (hQ 1).1] at h
      exact_mod_cast h
  · funext i
    fin_cases i
    · simp only [dyadicCellCodeOfPair]
      exact Int.toNat_of_nonneg (hQ 0).1
    · simp only [dyadicCellCodeOfPair]
      exact Int.toNat_of_nonneg (hQ 1).1

private theorem normalizedDyadicCellCodes_card_le (n : ℕ) :
    (normalizedDyadicCellCodes n).card ≤ 2 ^ (2 * n) :=
  normalizedDyadicFamily_card_le n _ (normalizedDyadicCellCodes_normalized n)

/-- The word map is injective on any family of normalized dyadic addresses.
This follows from the decoding identity for `dyadicCellWord`.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellWord_injective_on_normalized {n : ℕ}
    {P : Finset DyadicCellCode}
    (hP : IsNormalizedDyadicFamily n P) :
    Set.InjOn (dyadicCellWord n) (P : Set DyadicCellCode) := by
  intro Q hQ T hT hword
  have hQ' : ∀ i, 0 ≤ Q i := fun i => (hP Q hQ i).1
  have hT' : ∀ i, 0 ≤ T i := fun i => (hP T hT i).1
  exact ((dyadicCellWord_eq_iff n n Q T hQ' hT').mp hword).2

/-- The finite family of normalized scale-n addresses whose cell words
have conditional oracle prefix complexity at most the given bound.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
noncomputable def dyadicCellComplexityCodeFiber
    (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    Finset DyadicCellCode := by
  classical
  exact (normalizedDyadicCellCodes n).filter
    (fun Q => oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ bound)

private theorem dyadicCellComplexityCodeFiber_normalized
    (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    IsNormalizedDyadicFamily n (dyadicCellComplexityCodeFiber A bound n w) := by
  intro Q hQ i
  exact normalizedDyadicCellCodes_normalized n Q
    (Finset.mem_filter.mp hQ).1 i

/-- The code-side fiber has at most 2^(2*n) members, by normalization.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityCodeFiber_card_le
    (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    (dyadicCellComplexityCodeFiber A bound n w).card ≤ 2 ^ (2 * n) := by
  calc
    (dyadicCellComplexityCodeFiber A bound n w).card ≤
        (normalizedDyadicCellCodes n).card :=
      Finset.card_le_card (by
        intro Q hQ
        exact (Finset.mem_filter.mp hQ).1)
    _ ≤ 2 ^ (2 * n) := normalizedDyadicCellCodes_card_le n

/-- Distinct normalized codes give distinct cell words, so the image of
the complexity-bounded code fiber has the same cardinality.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityCodeFiber_word_card_eq
    (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    ((dyadicCellComplexityCodeFiber A bound n w).image
      (dyadicCellWord n)).card =
        (dyadicCellComplexityCodeFiber A bound n w).card := by
  apply Finset.card_image_iff.mpr
  exact dyadicCellWord_injective_on_normalized
    (dyadicCellComplexityCodeFiber_normalized A bound n w)

/-- The output words in the complexity-bounded relation are exactly the
words of its finite normalized address-code fiber.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityRelation_fiber_eq_image
    (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    {z : BitString | dyadicCellComplexityRelation A bound n w z} =
      ((dyadicCellComplexityCodeFiber A bound n w).image
        (dyadicCellWord n) : Finset BitString) := by
  ext z
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    dyadicCellComplexityRelation]
  constructor
  · rintro ⟨Q, hword, hnorm, hcomplex⟩
    have hc : oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ bound := by
      rw [← hword]; exact hcomplex
    exact ⟨Q, Finset.mem_filter.mpr
      ⟨normalizedDyadicCellCodes_contains hnorm, hc⟩, hword.symm⟩
  · rintro ⟨Q, hQ, hword⟩
    rcases Finset.mem_filter.mp hQ with ⟨hQnorm, hcomplex⟩
    have hc : oraclePrefixComplexityNat A z w ≤ bound := by
      rw [← hword]; exact hcomplex
    exact ⟨Q, hword.symm,
      normalizedDyadicCellCodes_normalized n Q hQnorm, hc⟩

/-- The output fiber of the complexity-bounded relation is finite because
its normalized address codes lie in two finite coordinate ranges.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem fiber_finite (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    {z : BitString | dyadicCellComplexityRelation A bound n w z}.Finite := by
  rw [dyadicCellComplexityRelation_fiber_eq_image]
  exact ((dyadicCellComplexityCodeFiber A bound n w).image
    (dyadicCellWord n)).finite_toSet

/-- Decoding the packed threshold, advice, and scale recovers the
unpacked complexity-bounded relation.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem decode_packed_relation_iff (A : Set ℕ) (bound n : ℕ)
    (w z : BitString) :
    dyadicCellComplexityRelationPacked A
        (pairCode (pairCode (natBits bound) w) (natBits n)) z ↔
      dyadicCellComplexityRelation A bound n w z := by
  have hbound : decodeBits (natBits bound) = bound :=
    decodeBits_natBits bound
  have hn : decodeBits (natBits n) = n := decodeBits_natBits n
  unfold dyadicCellComplexityRelationPacked
  simp only [decodeFirst_pairCode, decodeSecond_pairCode, hbound, hn]

/-- The packed complexity relation enumerates its finite normalized
address-code fiber, without a separate fiber-equality premise.
Csörnyei–Stull (2025), p. 6, equations (10)–(11). -/
theorem enumeratesDyadicFamily_of_complexity_finite
    (A : Set ℕ) (bound n : ℕ) (w : BitString) :
    EnumeratesDyadicFamily (dyadicCellComplexityRelationPacked A)
      n (pairCode (natBits bound) w)
      (dyadicCellComplexityCodeFiber A bound n w) := by
  intro z
  rw [decode_packed_relation_iff A bound n w z]
  simpa using
    (Set.ext_iff.mp (dyadicCellComplexityRelation_fiber_eq_image
      A bound n w) z)

end Kolmogorov.PointToSet
