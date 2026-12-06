/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangProp46SeparatedScales

/-!
# Ren–Wang, Proposition 4.6: the polynomial losses

All losses other than the powers `2^{cn/L0}` are `poly(n)^{O(L0)} C^{O(1)}`.

`RWPoly f`: `0 ≤ f n ≤ A n^k` for `n ≥ 1`; closed under constants, `n`, sums, products and powers, and eventually
below `2^{cn}` for every `c > 0`. With `K = 3n + 4` (so `|P|, |⋃ T(p)| ≤ 2^K`) and `a = log₂(νL0) + 6`:

* `rw46_hbig_le`: the left side of the item-(1) condition of `renWang_prop46_separatedScales` is `≤ rw46F L0 n · C'²`;
* `rw46W_le`: the total loss `rw46W` is `≤ rw46G L0 C5 n · C'⁶`;
* both `rw46F L0` and `rw46G L0 C5` are `RWPoly`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- Polynomially bounded nonnegative sequences. -/
def RWPoly (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∃ A : ℝ, ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ A * (n : ℝ) ^ k

theorem RWPoly.const {c : ℝ} (hc : 0 ≤ c) : RWPoly fun _ => c :=
  ⟨fun _ => hc, c, 0, fun n _ => by simp⟩

theorem RWPoly.natCast : RWPoly fun n => (n : ℝ) :=
  ⟨fun n => Nat.cast_nonneg n, 1, 1, fun n _ => by simp⟩

theorem RWPoly.coeff_nonneg {f : ℕ → ℝ} (hf : RWPoly f) {A : ℝ} {k : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → f n ≤ A * (n : ℝ) ^ k) : 0 ≤ A := by
  have := h 1 le_rfl
  simp only [Nat.cast_one, one_pow, mul_one] at this
  exact (hf.1 1).trans this

theorem RWPoly.mul {f g : ℕ → ℝ} (hf : RWPoly f) (hg : RWPoly g) : RWPoly fun n => f n * g n := by
  obtain ⟨hf0, A, k, hA⟩ := hf
  obtain ⟨hg0, B, j, hB⟩ := hg
  refine ⟨fun n => mul_nonneg (hf0 n) (hg0 n), A * B, k + j, fun n hn => ?_⟩
  calc f n * g n ≤ (A * (n : ℝ) ^ k) * (B * (n : ℝ) ^ j) :=
        mul_le_mul (hA n hn) (hB n hn) (hg0 n) ((hf0 n).trans (hA n hn))
    _ = A * B * (n : ℝ) ^ (k + j) := by rw [pow_add]; ring

theorem RWPoly.add {f g : ℕ → ℝ} (hf : RWPoly f) (hg : RWPoly g) : RWPoly fun n => f n + g n := by
  obtain ⟨A, k, hA⟩ := hf.2
  obtain ⟨B, j, hB⟩ := hg.2
  have hA0 := hf.coeff_nonneg hA
  have hB0 := hg.coeff_nonneg hB
  refine ⟨fun n => add_nonneg (hf.1 n) (hg.1 n), A + B, k + j, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ k ≤ (n : ℝ) ^ (k + j) := pow_le_pow_right₀ hn1 (by omega)
  have h2 : (n : ℝ) ^ j ≤ (n : ℝ) ^ (k + j) := pow_le_pow_right₀ hn1 (by omega)
  calc f n + g n ≤ A * (n : ℝ) ^ k + B * (n : ℝ) ^ j := add_le_add (hA n hn) (hB n hn)
    _ ≤ A * (n : ℝ) ^ (k + j) + B * (n : ℝ) ^ (k + j) := by gcongr
    _ = (A + B) * (n : ℝ) ^ (k + j) := by ring

theorem RWPoly.pow {f : ℕ → ℝ} (e : ℕ) (hf : RWPoly f) : RWPoly fun n => f n ^ e := by
  induction e with
  | zero => simpa using RWPoly.const (c := 1) zero_le_one
  | succ e ih =>
    have := ih.mul hf
    simpa [pow_succ] using this

/-- Eventually below `2^{cn}`. -/
theorem RWPoly.eventually {f : ℕ → ℝ} (hf : RWPoly f) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, f n ≤ (2 : ℝ) ^ (c * n) := by
  obtain ⟨A, k, hA⟩ := hf.2
  filter_upwards [rw_eventually_poly_le A c hc k, Filter.eventually_ge_atTop 1] with n h1 h2
  exact (hA n h2).trans h1

/-- Builds `RWPoly` for products, sums and powers of constants and `n`. -/
macro "rwpoly" : tactic =>
  `(tactic| repeat (first
    | refine RWPoly.const (by positivity)
    | exact RWPoly.natCast
    | refine RWPoly.mul ?_ ?_
    | refine RWPoly.add ?_ ?_
    | refine RWPoly.pow _ ?_))

/-- The item-(1) loss, with `C'` factored out. -/
def rw46F (L0 n : ℕ) : ℝ :=
  (2 ^ 30 * Real.exp 108 * (64 * (L0 : ℝ) * n) ^ 4 * (3 * (n : ℝ) + 5) ^ 8) ^ (4 * L0) *
    (8 * (3 * (n : ℝ) + 5) ^ 4 * rw46Λ0 n L0) ^ 2 *
    (32 * rw46Λ (3 * n + 4) L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1))

/-- The total loss, with `C'` factored out. -/
def rw46G (L0 : ℕ) (C5 : ℝ) (n : ℕ) : ℝ :=
  rw46Lt n (3 * n + 4) L0 * (4 * rw46Λ (3 * n + 4) L0) ^ 3 *
    (4 * (16 * (2 * rw46Λ (3 * n + 4) L0) ^ 2 *
      (1 + 10800 * n * (2 * rw46Λ (3 * n + 4) L0 * rw46Λ0 n L0) ^ 2)) * (2 * (n : ℝ) + 1) ^ 3) ^ 3 *
    max C5 1

theorem rw46Λ_cast (n L0 : ℕ) :
    rw46Λ (3 * n + 4) L0 = 128 * (3 * (n : ℝ) + 5) ^ 6 * (128 * (3 * (n : ℝ) + 5) ^ 7) ^ (4 * L0 - 1) := by
  unfold rw46Λ; push_cast; ring_nf

theorem rwpoly_Λ (L0 : ℕ) : RWPoly fun n => rw46Λ (3 * n + 4) L0 := by
  simp only [rw46Λ_cast]; rwpoly

theorem rwpoly_Λ0 (L0 : ℕ) : RWPoly fun n => rw46Λ0 n L0 := by
  unfold rw46Λ0; rwpoly

theorem rwpoly_Lt (L0 : ℕ) : RWPoly fun n => rw46Lt n (3 * n + 4) L0 := by
  unfold rw46Lt
  refine RWPoly.mul (rwpoly_Λ0 L0) (RWPoly.mul (RWPoly.mul (RWPoly.const (by norm_num)) (rwpoly_Λ L0)) ?_)
  rwpoly

theorem rwpoly_F (L0 : ℕ) : RWPoly (rw46F L0) := by
  unfold rw46F
  refine RWPoly.mul (RWPoly.mul ?_ (RWPoly.pow _ (RWPoly.mul ?_ (rwpoly_Λ0 L0))))
    (RWPoly.mul (RWPoly.mul (RWPoly.const (by norm_num)) (rwpoly_Λ L0)) ?_) <;> rwpoly

theorem rwpoly_G (L0 : ℕ) {C5 : ℝ} : RWPoly (rw46G L0 C5) := by
  unfold rw46G
  have hΛ := rwpoly_Λ L0
  have h2Λ : RWPoly fun n => 2 * rw46Λ (3 * n + 4) L0 := RWPoly.mul (RWPoly.const (by norm_num)) hΛ
  refine RWPoly.mul (RWPoly.mul (RWPoly.mul (rwpoly_Lt L0)
    (RWPoly.pow _ (RWPoly.mul (RWPoly.const (by norm_num)) hΛ))) (RWPoly.pow _ ?_))
    (RWPoly.const (le_trans zero_le_one (le_max_right _ _)))
  refine RWPoly.mul (RWPoly.mul (RWPoly.const (by norm_num)) (RWPoly.mul
    (RWPoly.mul (RWPoly.const (by norm_num)) (RWPoly.pow _ h2Λ)) ?_)) ?_
  · refine RWPoly.add (RWPoly.const (by norm_num)) (RWPoly.mul ?_ (RWPoly.pow _ (RWPoly.mul h2Λ (rwpoly_Λ0 L0))))
    rwpoly
  · rwpoly

/-- The item-(1) condition, with `a = log₂(νL0) + 6`, `K = 3n + 4`. -/
theorem rw46_hbig_le {n ν L0 : ℕ} (hn : 1 ≤ n) (hνn : ν * (4 * L0) ≤ n) (hL0 : 1 ≤ L0) {C' : ℝ}
    (hC' : 1 ≤ C') :
    rw44Γ (Nat.log 2 (ν * L0) + 6) (3 * n + 4) ^ (4 * L0) *
        (8 * (((3 * n + 4 : ℕ) : ℝ) + 1) ^ 4 * (rw46Λ0 n L0 * C')) ^ 2 *
        (32 * rw46Λ (3 * n + 4) L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1)) ≤
      rw46F L0 n * C' ^ 2 := by
  set a := Nat.log 2 (ν * L0) + 6 with ha
  have h2a : (2 : ℝ) ^ a ≤ 64 * L0 * n := by
    have hnat : 2 ^ a ≤ 64 * L0 * n := by
      rw [ha, pow_add]
      have h1 : 2 ^ Nat.log 2 (ν * L0) ≤ max (ν * L0) 1 := by
        rcases Nat.eq_zero_or_pos (ν * L0) with h0 | hpos
        · rw [h0]; simp
        · exact (Nat.pow_log_le_self 2 hpos.ne').trans (le_max_left _ _)
      have h2 : max (ν * L0) 1 ≤ L0 * n := by
        apply max_le
        · have : ν * L0 ≤ n := by nlinarith
          nlinarith
        · nlinarith
      calc 2 ^ Nat.log 2 (ν * L0) * 2 ^ 6 ≤ L0 * n * 64 := by norm_num; omega
        _ = 64 * L0 * n := by ring
    exact_mod_cast hnat
  have hK : (((3 * n + 4 : ℕ) : ℝ) + 1) = 3 * (n : ℝ) + 5 := by push_cast; ring
  have hΓ : rw44Γ a (3 * n + 4) ≤ 2 ^ 30 * Real.exp 108 * (64 * (L0 : ℝ) * n) ^ 4 * (3 * (n : ℝ) + 5) ^ 8 := by
    unfold rw44Γ
    rw [hK]
    have e16 : (16 : ℝ) ^ a = ((2 : ℝ) ^ a) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e16]
    gcongr
  have hΓ0 : 0 ≤ rw44Γ a (3 * n + 4) := le_trans zero_le_one (rw44Γ_ge _ _).1
  rw [hK]
  unfold rw46F
  have hΛ0 := rw46Λ0_ge n L0
  have hΛ := rw46Λ_ge (3 * n + 4) L0
  calc rw44Γ a (3 * n + 4) ^ (4 * L0) * (8 * (3 * (n : ℝ) + 5) ^ 4 * (rw46Λ0 n L0 * C')) ^ 2 *
        (32 * rw46Λ (3 * n + 4) L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1))
      = rw44Γ a (3 * n + 4) ^ (4 * L0) * (8 * (3 * (n : ℝ) + 5) ^ 4 * rw46Λ0 n L0) ^ 2 *
        (32 * rw46Λ (3 * n + 4) L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1)) * C' ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The total loss with `C'` factored out. -/
theorem rw46W_le {n L0 : ℕ} {C' C5 : ℝ} (hC' : 1 ≤ C') :
    rw46W n (3 * n + 4) L0 C' C5 ≤ rw46G L0 C5 n * C' ^ 6 := by
  set Λ := rw46Λ (3 * n + 4) L0 with hΛ
  set Λ0 := rw46Λ0 n L0 with hΛ0
  have hΛg : 1 ≤ Λ := rw46Λ_ge _ _
  have hΛ0g : 1 ≤ Λ0 := rw46Λ0_ge _ _
  set B' := 16 * (2 * Λ) ^ 2 * (1 + 10800 * (n : ℝ) * (2 * Λ * Λ0) ^ 2) with hB'
  have hC2 : 1 ≤ C' ^ 2 := one_le_pow₀ hC'
  have hB : rw46B n (3 * n + 4) L0 (Λ0 * C') ≤ B' * C' ^ 2 := by
    unfold rw46B
    rw [← hΛ, hB']
    have hx : 0 ≤ 10800 * (n : ℝ) * (2 * Λ * Λ0) ^ 2 := by positivity
    have e : (2 * Λ * (Λ0 * C')) ^ 2 = (2 * Λ * Λ0) ^ 2 * C' ^ 2 := by ring
    rw [e]
    have : 1 + 10800 * (n : ℝ) * ((2 * Λ * Λ0) ^ 2 * C' ^ 2) ≤
        (1 + 10800 * (n : ℝ) * (2 * Λ * Λ0) ^ 2) * C' ^ 2 := by nlinarith
    calc 16 * (2 * Λ) ^ 2 * (1 + 10800 * (n : ℝ) * ((2 * Λ * Λ0) ^ 2 * C' ^ 2))
        ≤ 16 * (2 * Λ) ^ 2 * ((1 + 10800 * (n : ℝ) * (2 * Λ * Λ0) ^ 2) * C' ^ 2) := by gcongr
      _ = _ := by ring
  have hB0 : 0 ≤ rw46B n (3 * n + 4) L0 (Λ0 * C') := le_trans zero_le_one rw46B_ge
  unfold rw46W rw46G
  rw [← hΛ, ← hΛ0, ← hB']
  have hN : (0 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 3 := by positivity
  calc rw46Lt n (3 * n + 4) L0 * (4 * Λ) ^ 3 *
        (4 * rw46B n (3 * n + 4) L0 (Λ0 * C') * (2 * (n : ℝ) + 1) ^ 3) ^ 3 * max C5 1
      ≤ rw46Lt n (3 * n + 4) L0 * (4 * Λ) ^ 3 * (4 * (B' * C' ^ 2) * (2 * (n : ℝ) + 1) ^ 3) ^ 3 *
          max C5 1 := by
        have := rw46Lt_ge n (3 * n + 4) L0
        gcongr
    _ = rw46Lt n (3 * n + 4) L0 * (4 * Λ) ^ 3 * (4 * B' * (2 * (n : ℝ) + 1) ^ 3) ^ 3 * max C5 1 *
          C' ^ 6 := by ring

end

end Kolmogorov.PointToSet
