/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchDict
import EffectiveDimension.Geometry.OSBranchDecomp
import EffectiveDimension.Geometry.OSProp75
import EffectiveDimension.Geometry.OSThmA1

/-!
# Orponen–Shmerkin, §9: from the block decomposition to the hypotheses of Proposition 7.5

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §9 (text l. 2088–2200).

The block decomposition `os_branch_decomp` of the branching function `f = osLogf ℓ Nf` gives block
endpoints `e 0 = 0 < e 1 < … < e n = m` on the fine scale `ℓ`. Here we pass to the coarse scales
`k' j = ℓ e (min j n)`:

* `os_uniform_coarse`: a set uniform on the fine scales is uniform on the coarse ones, with
  `N'_j = ∏_{e_j ≤ r < e_{j+1}} N_r`;
* `os91_normal`, `os91_good`: the normal / good block hypotheses of Proposition 7.5, from Lemma 8.3
  (`os_between_of_logf`, `os_regBetween_of_logf`);
* `os91_gain_prod`: the product `∏_j (2^{-L_j})^{-gain_j}` as a power of `2`, with the total length
  split into the normal, bad and good parts.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem os_seq_mono {e : ℕ → ℕ} {n : ℕ} (he : ∀ j < n, e j < e (j + 1)) :
    ∀ a b, a ≤ b → b ≤ n → e a ≤ e b := by
  intro a b hab hbn
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (he b (by omega)).le

theorem os_coarse_mono {ℓ n : ℕ} {e : ℕ → ℕ} (he : ∀ j < n, e j < e (j + 1)) :
    Monotone (fun j => ℓ * e (min j n)) := fun _ b hab =>
  Nat.mul_le_mul_left ℓ (os_seq_mono he _ _ (min_le_min_right n hab) (min_le_right b n))

/-- Uniformity on the fine scales `ℓ i` gives uniformity on the coarse scales `ℓ e_j`. -/
theorem os_uniform_coarse {ℓ m n : ℕ} {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {e : ℕ → ℕ} (he : ∀ j < n, e j < e (j + 1))
    (hen : e n = m) :
    OSUniformOn (fun j => ℓ * e (min j n))
      (fun j => ∏ r ∈ Ico (e (min j n)) (e (min (j + 1) n)), Nf r) 0 n (ℓ * m) P := by
  intro j _ hj Q hQ
  have h1 : min j n = j := min_eq_left hj.le
  have h2 : min (j + 1) n = j + 1 := min_eq_left hj
  simp only [h1, h2] at hQ ⊢
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  exact card_osChildren_of_uniform (k := (ℓ * ·)) hk rfl hU (he j hj).le
    (hen ▸ os_seq_mono he _ _ (by omega) le_rfl) hQ

/-- **Normal blocks.** -/
theorem os91_normal {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {a b : ℕ} (hab : a < b) (hbm : b ≤ m) {s : ℝ}
    (hs : 0 ≤ s) (hnorm : ∀ x, a ≤ x → x ≤ b → osLogf ℓ Nf a + s * ((x : ℝ) - a) ≤ osLogf ℓ Nf x) :
    1 ≤ ℓ * b - ℓ * a ∧ OSBetween (ℓ * a) (ℓ * b) (ℓ * m) s ((2 : ℝ) ^ ((ℓ : ℝ) * s)) P := by
  refine ⟨?_, ?_⟩
  · have : ℓ * a + ℓ ≤ ℓ * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left ℓ hab
    omega
  · have h := os_between_of_logf hℓ hne hU hab.le hbm (E := 0) hs fun x h1 h2 => by
      have := hnorm x h1 h2; linarith
    rwa [add_zero] at h

/-- **Good blocks.** -/
theorem os91_good {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {a b : ℕ} (hab : a < b) (hbm : b ≤ m) {η : ℝ}
    (hσ : 0 ≤ (osLogf ℓ Nf b - osLogf ℓ Nf a) / ((b : ℝ) - a))
    (hlin : OSEpsLinear (osLogf ℓ Nf) η a b) :
    OSRegBetween (ℓ * a) (ℓ * b) (ℓ * m) ((osLogf ℓ Nf b - osLogf ℓ Nf a) / ((b : ℝ) - a))
      ((2 : ℝ) ^ ((ℓ : ℝ) * ((osLogf ℓ Nf b - osLogf ℓ Nf a) / ((b : ℝ) - a) +
        η * ((b : ℝ) - a)))) P :=
  os_regBetween_of_logf hℓ hne hU hab.le hbm hσ hlin

/-- The total gain `∏_j (2^{-L_j})^{-gain_j}` on the coarse scales `ℓ e_j`. -/
theorem os91_gain_prod {s c : ℝ} {n ℓ : ℕ} {e : ℕ → ℕ} {ty : ℕ → OSBlockType}
    (he : ∀ j < n, e j < e (j + 1)) :
    ∏ j ∈ range n, FrostmanDyadic.side (ℓ * e (min (j + 1) n) - ℓ * e (min j n)) ^
        (-osGain s c (ty j)) =
      (2 : ℝ) ^ ((ℓ : ℝ) * (s * ((e n : ℝ) - e 0) -
        s * ∑ j ∈ (range n).filter (ty · = .bad), ((e (j + 1) : ℝ) - e j) +
        c * ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j))) := by
  have hterm : ∀ j ∈ range n,
      FrostmanDyadic.side (ℓ * e (min (j + 1) n) - ℓ * e (min j n)) ^ (-osGain s c (ty j)) =
        (2 : ℝ) ^ ((ℓ : ℝ) * (s * ((e (j + 1) : ℝ) - e j) -
          (if ty j = .bad then s * ((e (j + 1) : ℝ) - e j) else 0) +
          (if ty j = .good then c * ((e (j + 1) : ℝ) - e j) else 0))) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [min_eq_left hj'.le, min_eq_left hj', side_rpow_eq_two_rpow]
    have hle : ℓ * e j ≤ ℓ * e (j + 1) := Nat.mul_le_mul_left ℓ (he j hj').le
    rw [Nat.cast_sub hle]
    congr 1
    push_cast
    cases ty j <;> simp [osGain] <;> ring
  rw [prod_congr rfl hterm, ← Real.rpow_sum_of_pos (by norm_num), ← mul_sum]
  congr 2
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_sub (fun j => (e j : ℝ)),
    sum_filter, sum_filter, mul_sum, mul_sum]
  simp only [mul_ite, mul_zero]

/-- Polynomial losses `(2^25 (2N+5))^A 2^B` are eventually below `2^{κ N}`. -/
theorem os_poly_le_exp (A B : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ A * (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (κ * N) := by
  set κ' := κ / (2 * ((A : ℝ) + 1)) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_linear_le_two_rpow_pow hκ'0
  refine ⟨max n₀ ⌈2 * (6 * (A : ℝ) + B) / κ⌉₊, fun N hN => ?_⟩
  have hN1 := hn₀ N (le_of_max_le_left hN)
  have hN2 : 2 * (6 * (A : ℝ) + B) / κ ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
  have eN : ((2 : ℝ) ^ κ') ^ N = (2 : ℝ) ^ (κ' * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [eN] at hN1
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5) ≤ (2 : ℝ) ^ ((6 : ℝ) + κ' * N) := by
    rw [Real.rpow_add (by norm_num)]
    have : (2 : ℝ) ^ (6 : ℝ) = 2 ^ 6 := by norm_num
    rw [this]
    nlinarith
  have h2 : ((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ A ≤ (2 : ℝ) ^ (((6 : ℝ) + κ' * N) * A) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h1 A
  have h3 : (2 : ℝ) ^ B = (2 : ℝ) ^ (B : ℝ) := (Real.rpow_natCast 2 B).symm
  rw [h3]
  calc ((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ A * (2 : ℝ) ^ (B : ℝ)
      ≤ (2 : ℝ) ^ (((6 : ℝ) + κ' * N) * A) * (2 : ℝ) ^ (B : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 : ℝ) ^ (((6 : ℝ) + κ' * N) * A + B) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (κ * N) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
        have e1 : κ' * N * A ≤ κ * N / 2 := by
          rw [hκ']
          have : κ / (2 * ((A : ℝ) + 1)) * A ≤ κ / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          nlinarith
        have e2 : 6 * (A : ℝ) + B ≤ κ * N / 2 := by
          rw [div_le_iff₀ hκ] at hN2; linarith
        nlinarith

end

end Kolmogorov.PointToSet
