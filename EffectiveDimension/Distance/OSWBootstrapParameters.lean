/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exponents and a fixed finite reverse bootstrap schedule -/

namespace Kolmogorov.PointToSet

/-- One exponent strictly above the eventual forward target q is enough
for the transposition theorem. -/
theorem osw_reverse_target_range {p q : ℝ} (hp : 1 < p) (hpq : p+q ≤ 2) :
    q < q+(p-1)/2 ∧ q+(p-1)/2 < p+q-1 ∧ q+(p-1)/2 < 1 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Throughout the prescribed reverse bootstrap, the Riesz exponent is
positive and below the pin dimension. The sum of exponents stays strictly
subcritical, and the incidence gap pays two copies of each increment. -/
theorem osw_reverse_step_exponents {p q σ η : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hpq : p+q ≤ 2)
    (hσ₀ : p-1 ≤ σ) (hσ₁ : σ ≤ q+(p-1)/2) (hη : η ≤ (p-1)/32) :
    let κ := min q (p-1)/8
    let a := min q σ - κ
    let e := (p+σ+a-1)/2
    0 < a ∧ a < q ∧ a ≤ σ ∧ σ+a ≤ 2 ∧ p+σ+a < 3 ∧
      (p-1)/8 ≤ e-σ-2*η := by
  dsimp
  have hmin : min q (p-1) ≤ min q σ := min_le_min le_rfl hσ₀
  have hκ : 0 < min q (p-1)/8 := by positivity
  have hκ' : min q (p-1)/8 ≤ (p-1)/8 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have ha : 0 < min q σ - min q (p-1)/8 := by linarith
  have haq : min q σ - min q (p-1)/8 < q := by
    linarith [min_le_left q σ]
  have haσ : min q σ - min q (p-1)/8 ≤ σ := by
    linarith [min_le_right q σ]
  have hσ : σ < 1 := hσ₁.trans_lt (osw_reverse_target_range hp hpq).2.2
  have hcritical : p+σ+(min q σ-min q (p-1)/8) < 3 := by
    linarith
  refine ⟨ha, haq, haσ, by linarith, hcritical, ?_⟩
  rcases le_total q σ with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- Starting below the target, a finite arithmetic schedule with a clipped
last step reaches it. Each increment before the first reach is positive.
If the seed already reaches the target, zero steps suffice. -/
theorem osw_reverse_schedule {p q : ℝ} (hp : 1 < p) :
    let σ₀ := p-1
    let α := q+(p-1)/2
    let η := (p-1)/32
    α ≤ σ₀ ∨
      ∃ N : ℕ, 0 < N ∧
        min α (σ₀+(N:ℝ)*η) = α ∧
        ∀ k : ℕ, k < N →
          let s := min α (σ₀+(k:ℝ)*η)
          let t := min α (σ₀+((k+1:ℕ):ℝ)*η)
          σ₀ ≤ s ∧ t ≤ α ∧ 0 < t-s ∧ t-s ≤ η := by
  dsimp
  let σ₀ := p-1
  let α := q+(p-1)/2
  let η := (p-1)/32
  change α ≤ σ₀ ∨ _
  by_cases h : α ≤ σ₀
  · exact Or.inl h
  right
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((α-σ₀)/η)
  have hP : ∃ k : ℕ, α ≤ σ₀+(k:ℝ)*η :=
    ⟨n, by linarith only [(div_le_iff₀ hη).mp hn]⟩
  let N := Nat.find hP
  have hN : α ≤ σ₀+(N:ℝ)*η := Nat.find_spec hP
  refine ⟨N, ?_, min_eq_left hN, ?_⟩
  · by_contra! hzero
    have hz : N = 0 := by omega
    exact h (by simpa [hz] using hN)
  · intro k hk
    have hraw : σ₀+(k:ℝ)*η < α := lt_of_not_ge (Nat.find_min hP hk)
    have hk0 : 0 ≤ (k:ℝ)*η := by positivity
    have hav : σ₀+(k:ℝ)*η < σ₀+((k+1:ℕ):ℝ)*η := by
      push_cast
      linarith
    change σ₀ ≤ min α (σ₀+(k:ℝ)*η) ∧
      min α (σ₀+((k+1:ℕ):ℝ)*η) ≤ α ∧
      0 < min α (σ₀+((k+1:ℕ):ℝ)*η)-min α (σ₀+(k:ℝ)*η) ∧
      min α (σ₀+((k+1:ℕ):ℝ)*η)-min α (σ₀+(k:ℝ)*η) ≤ η
    rw [min_eq_right hraw.le]
    refine ⟨by linarith, min_le_left _ _, sub_pos.mpr (lt_min hraw hav), ?_⟩
    have hz := min_le_right α (σ₀+((k+1:ℕ):ℝ)*η)
    push_cast at hz ⊢
    linarith

end Kolmogorov.PointToSet
