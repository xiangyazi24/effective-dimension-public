/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Cases

namespace Kolmogorov.PointToSet

/-- The balanced integer scale at index j in a partition of n into k
positive gaps. Csörnyei–Stull, Proposition 3.4, sparse-scale selection. -/
def sparseScaleValue (n k j : ℕ) : ℕ :=
  j * (n / k) + min j (n % k)

private theorem sparseScaleValue_succ (n k j : ℕ) :
    sparseScaleValue n k (j + 1) =
      sparseScaleValue n k j + n / k +
        (if j < n % k then 1 else 0) := by
  unfold sparseScaleValue
  by_cases hj : j < n % k
  · have hj' : j + 1 ≤ n % k := by omega
    rw [Nat.min_eq_left (Nat.le_of_lt hj),
      Nat.min_eq_left hj']
    simp only [Nat.add_mul, one_mul, ite_eq_left hj]
    omega
  · have hj' : n % k ≤ j := Nat.le_of_not_gt hj
    have hj'' : n % k ≤ j + 1 := by omega
    rw [Nat.min_eq_right hj', Nat.min_eq_right hj'']
    simp only [Nat.add_mul, one_mul, ite_eq_right hj]
    omega

/-- For positive epsilon and n at least ceil(1/epsilon), the balanced
list of coarse scales starts at zero, ends at n, is strictly increasing,
and has every adjacent gap at most ceil(epsilon*n).
Csörnyei–Stull, Proposition 3.4, sparse-scale selection. -/
theorem exists_sparse_scale_list (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (hn : ⌈ε⁻¹⌉₊ ≤ n) :
    ∃ scales : List ℕ,
      scales = List.ofFn
        (fun j : Fin (⌈ε⁻¹⌉₊ + 1) =>
          sparseScaleValue n ⌈ε⁻¹⌉₊ j.val) ∧
      scales.length = ⌈ε⁻¹⌉₊ + 1 ∧
      sparseScaleValue n ⌈ε⁻¹⌉₊ 0 = 0 ∧
      sparseScaleValue n ⌈ε⁻¹⌉₊ ⌈ε⁻¹⌉₊ = n ∧
      (∀ i : Fin ⌈ε⁻¹⌉₊,
        sparseScaleValue n ⌈ε⁻¹⌉₊ i.val <
          sparseScaleValue n ⌈ε⁻¹⌉₊ (i.val + 1)) ∧
      (∀ i : Fin ⌈ε⁻¹⌉₊,
        sparseScaleValue n ⌈ε⁻¹⌉₊ (i.val + 1) -
          sparseScaleValue n ⌈ε⁻¹⌉₊ i.val ≤ ⌈ε * n⌉₊) := by
  let k : ℕ := ⌈ε⁻¹⌉₊
  have hkpos : 0 < k := by
    have hpos : (0 : ℝ) < ε⁻¹ := by positivity
    have hceil : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.mpr hpos
    exact hceil
  have hkR : ε⁻¹ ≤ (k : ℝ) := by
    simpa only [k] using (Nat.le_ceil (ε⁻¹))
  have hdecomp : n / k * k + n % k = n := Nat.div_add_mod' n k
  have hqkNat : n / k * k ≤ n := by omega
  have hqkR : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hqkNat
  have hqdiv : ((n / k : ℕ) : ℝ) / ε ≤ (n : ℝ) := by
    calc
      ((n / k : ℕ) : ℝ) / ε =
          ((n / k : ℕ) : ℝ) * ε⁻¹ := by ring
      _ ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hkR (Nat.cast_nonneg (n / k))
      _ ≤ (n : ℝ) := hqkR
  have hqeps : ((n / k : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
    have h := (div_le_iff₀ hε).mp hqdiv
    nlinarith
  have hqceilR :
      ((n / k : ℕ) : ℝ) ≤ (⌈ε * (n : ℝ)⌉₊ : ℝ) :=
    le_trans hqeps (Nat.le_ceil (ε * (n : ℝ)))
  have hqceil : n / k ≤ ⌈ε * (n : ℝ)⌉₊ := by
    exact_mod_cast hqceilR
  have hscale0 : sparseScaleValue n k 0 = 0 := by
    simp [sparseScaleValue]
  have hscaleK : sparseScaleValue n k k = n := by
    have hr : n % k < k := Nat.mod_lt _ hkpos
    unfold sparseScaleValue
    rw [Nat.min_eq_right (Nat.le_of_lt hr)]
    simpa [Nat.mul_comm, Nat.add_comm] using hdecomp
  have hqpos : 0 < n / k := Nat.div_pos hn hkpos
  have hstepBound :
      n % k ≠ 0 → n / k + 1 ≤ ⌈ε * (n : ℝ)⌉₊ := by
    intro hr
    have hrpos : 0 < n % k := Nat.pos_of_ne_zero hr
    have hqklt : n / k * k < n := by omega
    have hqkltR :
        ((n / k : ℕ) : ℝ) * (k : ℝ) < (n : ℝ) := by
      exact_mod_cast hqklt
    have hqdivlt : ((n / k : ℕ) : ℝ) / ε < (n : ℝ) := by
      calc
        ((n / k : ℕ) : ℝ) / ε =
            ((n / k : ℕ) : ℝ) * ε⁻¹ := by ring
        _ ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hkR (Nat.cast_nonneg (n / k))
        _ < (n : ℝ) := hqkltR
    have hqepslt : ((n / k : ℕ) : ℝ) < ε * (n : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hqdivlt
      nlinarith
    have hceil : n / k < ⌈ε * (n : ℝ)⌉₊ :=
      Nat.lt_ceil.mpr hqepslt
    exact Nat.succ_le_of_lt hceil
  have hscale0' :
      sparseScaleValue n ⌈ε⁻¹⌉₊ 0 = 0 := by
    simpa only [k] using hscale0
  have hscaleK' :
      sparseScaleValue n ⌈ε⁻¹⌉₊ ⌈ε⁻¹⌉₊ = n := by
    simpa only [k] using hscaleK
  have hqpos' : 0 < n / ⌈ε⁻¹⌉₊ := by
    simpa only [k] using hqpos
  have hqceil' :
      n / ⌈ε⁻¹⌉₊ ≤ ⌈ε * (n : ℝ)⌉₊ := by
    simpa only [k] using hqceil
  have hstep (j : ℕ) :
      sparseScaleValue n ⌈ε⁻¹⌉₊ (j + 1) =
        sparseScaleValue n ⌈ε⁻¹⌉₊ j + n / ⌈ε⁻¹⌉₊ +
          (if j < n % ⌈ε⁻¹⌉₊ then 1 else 0) := by
    simpa only [k] using (sparseScaleValue_succ n k j)
  have hgap (j : ℕ) :
      sparseScaleValue n ⌈ε⁻¹⌉₊ (j + 1) -
        sparseScaleValue n ⌈ε⁻¹⌉₊ j =
      n / ⌈ε⁻¹⌉₊ +
        (if j < n % ⌈ε⁻¹⌉₊ then 1 else 0) := by
    rw [hstep j]
    omega
  refine ⟨List.ofFn (fun j : Fin (⌈ε⁻¹⌉₊ + 1) =>
      sparseScaleValue n ⌈ε⁻¹⌉₊ j.val),
    rfl, by simp, hscale0', hscaleK', ?_, ?_⟩
  · intro i
    rw [hstep i.val]
    by_cases hi : i.val < n % ⌈ε⁻¹⌉₊
    · simp only [ite_eq_left hi]
      have hstrict :
          sparseScaleValue n ⌈ε⁻¹⌉₊ i.val <
            sparseScaleValue n ⌈ε⁻¹⌉₊ i.val + n / ⌈ε⁻¹⌉₊ :=
        Nat.lt_add_of_pos_right hqpos'
      exact hstrict.trans_le (Nat.le_succ _)
    · simp only [ite_eq_right hi, add_zero]
      have hstrict :
          sparseScaleValue n ⌈ε⁻¹⌉₊ i.val <
            sparseScaleValue n ⌈ε⁻¹⌉₊ i.val + n / ⌈ε⁻¹⌉₊ :=
        Nat.lt_add_of_pos_right hqpos'
      exact hstrict
  · intro i
    rw [hgap i.val]
    by_cases hi : i.val < n % ⌈ε⁻¹⌉₊
    · have hi' : i.val < n % k := by
        simpa only [k] using hi
      have hr : n % k ≠ 0 := by omega
      have hbound := hstepBound hr
      have hbound' :
          n / ⌈ε⁻¹⌉₊ + 1 ≤ ⌈ε * (n : ℝ)⌉₊ := by
        simpa only [k] using hbound
      simp [hi]
      exact hbound'
    · simp [hi]
      exact hqceil'

end Kolmogorov.PointToSet
