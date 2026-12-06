/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicScaleConditioned
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-!
# Cardinality of planar dyadic descendants

A fixed scale-m cell has at most 2^(2(n-m)) normalized scale-n
descendants. The proof encodes each descendant by its two coordinate
remainders modulo 2^(n-m).

Reference: Csörnyei–Stull, Proposition 3.4, interpolation between
selected dyadic scales.
-/

namespace Kolmogorov.PointToSet

private theorem int_dyadic_div_toNat (a : ℤ) (r : ℕ) :
    (a / (2 : ℤ) ^ r).toNat = a.toNat / 2 ^ r := by
  by_cases ha : 0 ≤ a
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    have hp : (2 : ℤ) ^ r = ((2 ^ r : ℕ) : ℤ) := by norm_cast
    have hdiv : (k : ℤ) / (2 : ℤ) ^ r =
        ((k / 2 ^ r : ℕ) : ℤ) := by
      rw [hp]
      exact (Int.natCast_div k (2 ^ r)).symm
    rw [hdiv]
    exact Int.toNat_natCast _
  · have hn : a < 0 := lt_of_not_ge ha
    have hq : a / (2 : ℤ) ^ r < 0 :=
      Int.ediv_neg_of_neg_of_pos hn
        (pow_pos (by norm_num : (0 : ℤ) < 2) r)
    simp only [Int.toNat_of_nonpos hn.le,
      Int.toNat_of_nonpos hq.le, Nat.zero_div]

open Classical in
/-- For a normalized finite family at scale n, at most
(2^{2(n-m)}) members have any one prescribed scale-m ancestor.
The bound is the exact planar descendant count used to interpolate
between selected scales in Csörnyei–Stull, Proposition 3.4. -/
theorem dyadic_descendant_cardinality_le
    (m n : ℕ)
    (P : Finset DyadicCellCode)
    (hP : IsNormalizedDyadicFamily n P)
    (Q : DyadicCellCode) :
    (P.filter (fun T =>
      dyadicAncestorAddress m n T = Q)).card ≤
        2 ^ (2 * (n - m)) := by
  let d : ℕ := 2 ^ (n - m)
  let S := P.filter (fun T =>
    dyadicAncestorAddress m n T = Q)
  let f : DyadicCellCode → ℕ × ℕ := fun T =>
    ((T 0).toNat % d, (T 1).toNat % d)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hquot : ∀ T, T ∈ S → ∀ i : Fin 2,
      (T i).toNat / d = (Q i).toNat := by
    intro T hT i
    have hmem := Finset.mem_filter.mp hT
    have hancestor := congrFun hmem.2 i
    have hancestor' :
        T i / (2 : ℤ) ^ (n - m) = Q i := by
      simpa only [dyadicAncestorAddress] using hancestor
    have hnat := congrArg Int.toNat hancestor'
    simpa only [d, int_dyadic_div_toNat] using hnat
  have hcard :
      S.card ≤
        ((Finset.range d).product (Finset.range d)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro T hT
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
    · intro T hT U hU hTU
      change ((T 0).toNat % d, (T 1).toNat % d) =
        ((U 0).toNat % d, (U 1).toNat % d) at hTU
      have hrem0 :
          (T 0).toNat % d = (U 0).toNat % d :=
        congrArg Prod.fst hTU
      have hrem1 :
          (T 1).toNat % d = (U 1).toNat % d :=
        congrArg Prod.snd hTU
      have hnat : ∀ i : Fin 2,
          (T i).toNat = (U i).toNat := by
        intro i
        have hdivT := hquot T hT i
        have hdivU := hquot U hU i
        have hrem : (T i).toNat % d = (U i).toNat % d := by
          fin_cases i
          · exact hrem0
          · exact hrem1
        have hdecompT := Nat.div_add_mod' (T i).toNat d
        have hdecompU := Nat.div_add_mod' (U i).toNat d
        rw [hdivT] at hdecompT
        rw [hdivU] at hdecompU
        omega
      funext i
      have hcast := congrArg (fun k : ℕ => (k : ℤ)) (hnat i)
      have hTnonneg :=
        (hP T (Finset.mem_filter.mp hT).1 i).1
      have hUnonneg :=
        (hP U (Finset.mem_filter.mp hU).1 i).1
      simpa only [Int.toNat_of_nonneg hTnonneg,
        Int.toNat_of_nonneg hUnonneg] using hcast
  calc
    S.card ≤ ((Finset.range d).product (Finset.range d)).card :=
      hcard
    _ = d * d := by simp
    _ = 2 ^ (2 * (n - m)) := by
      dsimp [d]
      rw [← pow_add, two_mul]

end Kolmogorov.PointToSet
