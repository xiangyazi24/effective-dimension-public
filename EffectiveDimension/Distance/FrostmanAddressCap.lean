/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanDyadic
import EffectiveDimension.Oracle.LSCCalculus
import KolmogorovMathlib.StoppingComplexity.RatComputableExtras

/-!
# Dyadic caps for a prescribed quadtree

Fiedler–Stull, arXiv:2309.11701, Lemma 39. Rounding a rational dimension
down in the exponent costs at most a factor of two. Through depth N, one
power of two clears the denominators of all the resulting cylinder bounds.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.ComputableReals Kolmogorov.LSCCalculus
open scoped Computability

/-- A rational upper bound on a cylinder of the indicated depth. -/
def frostmanAddressCap (M : ℕ) (u : ℚ) (n : ℕ) : ℚ :=
  M * ratOfDyadic 1 ⌊u * n⌋₊

/-- The cap vanishes as soon as the prescribed tree excludes a word. -/
def frostmanTreeCap (T : ℕ × ℕ → Bool) (M : ℕ) (u : ℚ) (w : ℕ × ℕ) : ℚ :=
  if T w then frostmanAddressCap M u w.1 else 0

/-- Testing a tree word and computing its rational cap use the given oracle. -/
theorem frostmanTreeCap_computableIn {A : Set ℕ} {T : ℕ × ℕ → Bool}
    (hT : ComputableIn {charOracle A} T) (M : ℕ) (u : ℚ) :
    ComputableIn {charOracle A} (frostmanTreeCap T M u) := by
  have hf := primrec_rat_natFloor.to_comp.comp
    (computable₂_ratMul.comp (Computable.const u) computable_nat_to_rat)
  have hc := computable₂_ratMul.comp (Computable.const (M : ℚ)) (computable_dyadic.comp hf)
  exact (computableIn_cond hT ((hc.comp Computable.fst).computableIn) (ComputableIn.const 0)).of_eq
    (fun w => by cases h : T w <;> simp [frostmanTreeCap, frostmanAddressCap, h])

/-- Flooring the exponent increases the cylinder bound by at most a factor of two. -/
theorem frostmanAddressCap_bounds (M : ℕ) {u : ℚ} (hu : 0 ≤ u) (n : ℕ) :
    (M : ℝ) * FrostmanDyadic.side n ^ (u : ℝ) ≤ (frostmanAddressCap M u n : ℝ) ∧
      (frostmanAddressCap M u n : ℝ) ≤ (2 * (M : ℝ)) * FrostmanDyadic.side n ^ (u : ℝ) := by
  let d := ⌊u * n⌋₊
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hone : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hq := Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg (α := ℚ) n))
  have hl : (d : ℝ) ≤ (u : ℝ) * n := by exact_mod_cast hq
  have hh : (u : ℝ) * n < (d : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one (u * n)
  have hs : FrostmanDyadic.side n ^ (u : ℝ) = (1 / 2 : ℝ) ^ ((u : ℝ) * n) := by
    rw [FrostmanDyadic.side, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, mul_comm (n : ℝ)]
  have hc : (frostmanAddressCap M u n : ℝ) = M * (1 / 2 : ℝ) ^ (d : ℝ) := by
    simp only [frostmanAddressCap, Rat.cast_mul, Rat.cast_natCast, ratOfDyadic_one_cast,
      Real.rpow_natCast, d]
  rw [hs, hc]
  refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hone hl)
    (Nat.cast_nonneg _), ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_ge hp hone hh.le
  rw [Real.rpow_add hp, Real.rpow_one] at h
  calc
    _ ≤ (M : ℝ) * (2 * (1 / 2 : ℝ) ^ ((u : ℝ) * n)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h]) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- One dyadic denominator clears all caps through depth N in the plane. -/
theorem frostmanTreeCap_integral (T : ℕ × ℕ → Bool) (M : ℕ) {u : ℚ} (hu : u ≤ 2)
    (N k : ℕ) (hk : k ≤ N) (i : ℕ) :
    ∃ z : ℤ, ((2 ^ (2 * N) : ℕ) : ℚ) * frostmanTreeCap T M u (k,i) = z := by
  cases ht : T (k,i) with
  | false => exact ⟨0, by simp [frostmanTreeCap, ht]⟩
  | true =>
    let d := ⌊u * k⌋₊
    have hk' : (k : ℚ) ≤ N := by exact_mod_cast hk
    have hq : u * k ≤ ((2 * N : ℕ) : ℚ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hk' (by norm_num))
    have hd : d ≤ 2 * N := (Nat.floor_mono hq).trans_eq (Nat.floor_natCast _)
    refine ⟨(M : ℤ) * 2 ^ (2*N-d), ?_⟩
    simp only [frostmanTreeCap, ht, ↓reduceIte, frostmanAddressCap, ratOfDyadic,
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_natCast,
      Int.cast_pow, Int.cast_ofNat]
    change (2 : ℚ)^(2*N) * (M * (1 / 2^d)) = M * 2^(2*N-d)
    have he : (2 : ℚ)^(2*N) = 2^(2*N-d) * 2^d := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [he]
    field_simp

end Kolmogorov.PointToSet
