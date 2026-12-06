/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RationalLineCircle
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Kolmogorov.PointToSet

open scoped BigOperators

private theorem bounded_product_error {a b a' b' δ : ℝ}
    (ha : |a| ≤ 1) (hb' : |b'| ≤ 1) (hae : |a-a'| ≤ δ) (hbe : |b-b'| ≤ δ) :
    |a*b-a'*b'| ≤ 2*δ := by
  rw [show a*b-a'*b' = a*(b-b')+b'*(a-a') by ring]
  have h₁ : |a*(b-b')| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul ha hbe (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
  have h₂ : |b'*(a-a')| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul hb' hae (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
  exact (abs_add_le ..).trans (by linarith)

/-- Coefficient perturbation from the two finite rational vectors. Unit bounds
are coordinatewise; no accuracy of retained placeholders is demanded at the
two omitted indices. The right-hand side is one common error allowance for
all four coefficients. -/
theorem rationalLineCircleCoefficients_error {n : ℕ} (i j : Fin n)
    (v e : Fin n → ℝ) (v' e' : Fin n → ℚ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hv : ∀ k, |v k| ≤ 1) (hv' : ∀ k, |v k - (v' k : ℝ)| ≤ δ)
    (he : ∀ k, k ≠ i → k ≠ j → |e k| ≤ 1)
    (he' : ∀ k, k ≠ i → k ≠ j → |(e' k : ℝ)| ≤ 1)
    (hee : ∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ δ) :
    let K := Finset.univ.erase i |>.erase j
    let cfs := rationalLineCircleCoefficients i j v' e'
    let E := (2*(n : ℝ)+1)*δ
    |v i-(cfs.1 : ℝ)| ≤ E ∧ |v j-(cfs.2.1 : ℝ)| ≤ E ∧
    |(0-∑ k ∈ K, v k*e k)-(cfs.2.2.1 : ℝ)| ≤ E ∧
    |(1-∑ k ∈ K, e k*e k)-(cfs.2.2.2 : ℝ)| ≤ E := by
  let K := Finset.univ.erase i |>.erase j
  have hw : δ ≤ (2*(n : ℝ)+1)*δ := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hδ]
  have hs {f g : Fin n → ℝ}
      (hf : ∀ k ∈ K, |f k-g k| ≤ 2*δ) :
      |(∑ k ∈ K, f k)-(∑ k ∈ K, g k)| ≤ (2*(n : ℝ)+1)*δ := by
    rw [← Finset.sum_sub_distrib]
    have hK : K.card ≤ n := by
      simpa using Finset.card_le_card (Finset.subset_univ K)
    calc
      _ ≤ ∑ k ∈ K, |f k-g k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ K, 2*δ := Finset.sum_le_sum hf
      _ = (K.card : ℝ)*(2*δ) := by simp
      _ ≤ (n : ℝ)*(2*δ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
      _ ≤ _ := by linarith
  have key (k : Fin n) (hk : k ∈ K) : k ≠ i ∧ k ≠ j := by
    simp [K, and_comm] at hk
    exact hk
  have hc := hs
    (f := fun k => v k*e k) (g := fun k => (v' k : ℝ)*(e' k : ℝ))
    (fun k hk => bounded_product_error (hv k) (he' k (key k hk).1 (key k hk).2)
      (hv' k) (hee k (key k hk).1 (key k hk).2))
  have hq := hs
    (f := fun k => e k*e k) (g := fun k => (e' k : ℝ)*(e' k : ℝ))
    (fun k hk => bounded_product_error (he k (key k hk).1 (key k hk).2)
      (he' k (key k hk).1 (key k hk).2)
      (hee k (key k hk).1 (key k hk).2) (hee k (key k hk).1 (key k hk).2))
  refine ⟨(hv' i).trans hw, (hv' j).trans hw, ?_, ?_⟩
  · simp only [rationalLineCircleCoefficients, Rat.cast_sub, Rat.cast_zero,
      Rat.cast_sum, Rat.cast_mul]
    change |(0-(∑ k ∈ K, v k*e k))-(0-(∑ k ∈ K, (v' k : ℝ)*(e' k : ℝ)))| ≤ _
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hc
  · simp only [rationalLineCircleCoefficients, Rat.cast_sub, Rat.cast_one,
      Rat.cast_sum, Rat.cast_mul]
    change |(1-(∑ k ∈ K, e k*e k))-(1-(∑ k ∈ K, (e' k : ℝ)*(e' k : ℝ)))| ≤ _
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hq

/-- Exact normalized-displacement orthogonality and a unit direction produce
the two fibre equations used by the rational branch decoder. -/
theorem lineCircle_retained_equations {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (v e : Fin n → ℝ) (horth : ∑ k, v k*e k = 0)
    (hunit : ∑ k, e k*e k = 1) :
    let K := Finset.univ.erase i |>.erase j
    v i*e i + v j*e j = 0-∑ k ∈ K, v k*e k ∧
    (e i)^2 + (e j)^2 = 1-∑ k ∈ K, e k*e k := by
  let K := Finset.univ.erase i |>.erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  have hsplit (f : Fin n → ℝ) :
      (∑ k ∈ K, f k) + f j + f i = ∑ k, f k := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have h1 := hsplit (fun k => v k*e k)
  have h2 := hsplit (fun k => e k*e k)
  rw [horth] at h1
  rw [hunit] at h2
  constructor
  · change v i*e i + v j*e j = 0-(∑ k ∈ K, v k*e k)
    linarith
  · change (e i)^2 + (e j)^2 = 1-(∑ k ∈ K, e k*e k)
    rw [pow_two, pow_two]
    linarith

end Kolmogorov.PointToSet
