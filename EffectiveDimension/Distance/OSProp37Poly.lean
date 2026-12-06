/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Polynomially bounded quantities

Bookkeeping for the proof of Orponen–Shmerkin, Proposition 3.7 (arXiv:2301.10199): the constants produced by
Propositions 3.6 and 3.9 are bounded by `B M^L` in the Frostman constant `M`, which is what allows the choice
`M = δ^{-ε}` at the end. `PolyBd f` says that `0 ≤ f M ≤ B M^L` for `M ≥ 1`; it is closed under the operations
used there.
-/

namespace Kolmogorov.PointToSet

/-- `f` is nonnegative and at most `B M^L` on `[1, ∞)`. -/
def PolyBd (f : ℝ → ℝ) : Prop := ∃ B L : ℝ, 0 ≤ L ∧ ∀ M : ℝ, 1 ≤ M → 0 ≤ f M ∧ f M ≤ B * M ^ L

namespace PolyBd

variable {f g : ℝ → ℝ}

theorem nonneg (hf : PolyBd f) {M : ℝ} (hM : 1 ≤ M) : 0 ≤ f M := by
  obtain ⟨B, L, -, h⟩ := hf; exact (h M hM).1

theorem B_nonneg {B L : ℝ} (h : ∀ M : ℝ, 1 ≤ M → 0 ≤ f M ∧ f M ≤ B * M ^ L) : 0 ≤ B := by
  have := h 1 le_rfl
  rw [Real.one_rpow, mul_one] at this
  exact this.1.trans this.2

theorem const {c : ℝ} (hc : 0 ≤ c) : PolyBd fun _ => c :=
  ⟨c, 0, le_rfl, fun M _ => ⟨hc, by rw [Real.rpow_zero, mul_one]⟩⟩

theorem id' : PolyBd fun M => M :=
  ⟨1, 1, zero_le_one, fun M hM => ⟨by linarith, by rw [Real.rpow_one, one_mul]⟩⟩

theorem mono (hf : PolyBd f) (hg : ∀ M : ℝ, 1 ≤ M → 0 ≤ g M ∧ g M ≤ f M) : PolyBd g := by
  obtain ⟨B, L, hL, h⟩ := hf
  exact ⟨B, L, hL, fun M hM => ⟨(hg M hM).1, (hg M hM).2.trans (h M hM).2⟩⟩

theorem add (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun M => f M + g M := by
  obtain ⟨B₁, L₁, hL₁, h₁⟩ := hf
  obtain ⟨B₂, L₂, hL₂, h₂⟩ := hg
  have hB₁ := B_nonneg h₁
  have hB₂ := B_nonneg h₂
  refine ⟨B₁ + B₂, max L₁ L₂, le_max_of_le_left hL₁, fun M hM => ⟨add_nonneg (h₁ M hM).1 (h₂ M hM).1, ?_⟩⟩
  have e₁ : M ^ L₁ ≤ M ^ max L₁ L₂ := Real.rpow_le_rpow_of_exponent_le hM (le_max_left _ _)
  have e₂ : M ^ L₂ ≤ M ^ max L₁ L₂ := Real.rpow_le_rpow_of_exponent_le hM (le_max_right _ _)
  calc f M + g M ≤ B₁ * M ^ L₁ + B₂ * M ^ L₂ := add_le_add (h₁ M hM).2 (h₂ M hM).2
    _ ≤ B₁ * M ^ max L₁ L₂ + B₂ * M ^ max L₁ L₂ := by gcongr
    _ = _ := by ring

theorem mul (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun M => f M * g M := by
  obtain ⟨B₁, L₁, hL₁, h₁⟩ := hf
  obtain ⟨B₂, L₂, hL₂, h₂⟩ := hg
  have hB₁ := B_nonneg h₁
  refine ⟨B₁ * B₂, L₁ + L₂, add_nonneg hL₁ hL₂, fun M hM => ⟨mul_nonneg (h₁ M hM).1 (h₂ M hM).1, ?_⟩⟩
  have hM0 : 0 < M := by linarith
  calc f M * g M ≤ (B₁ * M ^ L₁) * (B₂ * M ^ L₂) :=
        mul_le_mul (h₁ M hM).2 (h₂ M hM).2 (h₂ M hM).1 (by positivity)
    _ = B₁ * B₂ * M ^ (L₁ + L₂) := by rw [Real.rpow_add hM0]; ring

theorem rpow (hf : PolyBd f) {p : ℝ} (hp : 0 ≤ p) : PolyBd fun M => f M ^ p := by
  obtain ⟨B, L, hL, h⟩ := hf
  have hB := B_nonneg h
  refine ⟨B ^ p, L * p, mul_nonneg hL hp, fun M hM => ⟨Real.rpow_nonneg (h M hM).1 _, ?_⟩⟩
  have hM0 : 0 ≤ M := by linarith
  calc f M ^ p ≤ (B * M ^ L) ^ p := Real.rpow_le_rpow (h M hM).1 (h M hM).2 hp
    _ = B ^ p * M ^ (L * p) := by
        rw [Real.mul_rpow hB (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0]

theorem max (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun M => max (f M) (g M) :=
  (hf.add hg).mono fun _ hM =>
    ⟨le_max_of_le_left (hf.nonneg hM), max_le (le_add_of_nonneg_right (hg.nonneg hM))
      (le_add_of_nonneg_left (hf.nonneg hM))⟩

theorem const_mul (hf : PolyBd f) {c : ℝ} (hc : 0 ≤ c) : PolyBd fun M => c * f M :=
  (const hc).mul hf

theorem pow (hf : PolyBd f) (n : ℕ) : PolyBd fun M => f M ^ n := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hf

end PolyBd

end Kolmogorov.PointToSet
