/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKTube

/-!
# Orponen–Shmerkin 2301.10199, §4.8: choosing `θ₀` (Cauchy–Schwarz)

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.8, the first display (text l. 1833–1850).

`osk_pick_row`: if `w(K_θ) ≥ λ` for every `θ ∈ F` and all `K_θ` lie in a set of weight at most `C`,
then some `θ₀ ∈ F` has `Σ_{θ ∈ F} w(K_{θ₀} ∩ K_θ) ≥ λ²|F|/(4C)` (the paper's (4.65)). The paper uses
Cauchy–Schwarz; here the points of multiplicity `≥ λ|F|/(2C)` carry half of `Σ_θ w(K_θ)`, which gives
the same bound on `Σ_{θ,θ'} w(K_θ ∩ K_θ')` without square roots.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

variable {ι : Type*}

/-- The weight of `J ⊆ X` as a sum over `X`. -/
theorem osk_sum_eq_ite {X J : Finset (ℤ × ℤ)} (hJ : J ⊆ X) (w : ℤ × ℤ → ℝ) :
    ∑ p ∈ J, w p = ∑ p ∈ X, if p ∈ J then w p else 0 := by
  rw [sum_ite_mem, inter_eq_right.2 hJ]

/-- **§4.8, choice of `θ₀`.** -/
theorem osk_pick_row {F : Finset ι} (hF : F.Nonempty) {K : ι → Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) {X : Finset (ℤ × ℤ)} (hKX : ∀ k ∈ F, K k ⊆ X) {C lam : ℝ} (hlam : 0 < lam)
    (hX : ∑ p ∈ X, w p ≤ C) (hK : ∀ k ∈ F, lam ≤ ∑ p ∈ K k, w p) :
    ∃ k₀ ∈ F, lam ^ 2 * F.card / (4 * C) ≤ ∑ k ∈ F, ∑ p ∈ K k₀ ∩ K k, w p := by
  classical
  obtain ⟨k₁, hk₁⟩ := hF
  have hlamC : lam ≤ C := (hK k₁ hk₁).trans ((sum_le_sum_of_subset_of_nonneg (hKX k₁ hk₁)
    fun p _ _ => hw p).trans hX)
  have hC : 0 < C := hlam.trans_le hlamC
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast card_pos.2 ⟨k₁, hk₁⟩
  -- multiplicities
  set m : ℤ × ℤ → ℝ := fun p => ∑ k ∈ F, if p ∈ K k then (1 : ℝ) else 0 with hmdef
  have hm0 : ∀ p, 0 ≤ m p := fun p => sum_nonneg fun k _ => by split_ifs <;> norm_num
  have hsum1 : ∑ k ∈ F, ∑ p ∈ K k, w p = ∑ p ∈ X, w p * m p := by
    calc ∑ k ∈ F, ∑ p ∈ K k, w p = ∑ k ∈ F, ∑ p ∈ X, if p ∈ K k then w p else 0 :=
          sum_congr rfl fun k hk => osk_sum_eq_ite (hKX k hk) w
      _ = ∑ p ∈ X, ∑ k ∈ F, if p ∈ K k then w p else 0 := sum_comm
      _ = ∑ p ∈ X, w p * m p := by
          refine sum_congr rfl fun p _ => ?_
          rw [hmdef, mul_sum]
          exact sum_congr rfl fun k _ => by split_ifs <;> simp
  have hsum2 : ∑ k ∈ F, ∑ k' ∈ F, ∑ p ∈ K k ∩ K k', w p = ∑ p ∈ X, w p * m p * m p := by
    calc ∑ k ∈ F, ∑ k' ∈ F, ∑ p ∈ K k ∩ K k', w p
        = ∑ k ∈ F, ∑ k' ∈ F, ∑ p ∈ X, if p ∈ K k ∩ K k' then w p else 0 :=
          sum_congr rfl fun k hk => sum_congr rfl fun k' _ =>
            osk_sum_eq_ite (inter_subset_left.trans (hKX k hk)) w
      _ = ∑ p ∈ X, ∑ k ∈ F, ∑ k' ∈ F, if p ∈ K k ∩ K k' then w p else 0 := by
          exact (sum_congr rfl fun k _ => sum_comm).trans sum_comm
      _ = ∑ p ∈ X, w p * m p * m p := by
          refine sum_congr rfl fun p _ => ?_
          simp only [hmdef, mul_sum, sum_mul]
          refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
          by_cases h1 : p ∈ K k <;> by_cases h2 : p ∈ K k' <;> simp [h1, h2, mem_inter]
  -- the heavy points
  have hlow : lam * F.card ≤ ∑ p ∈ X, w p * m p := by
    rw [← hsum1]
    calc lam * F.card = ∑ _k ∈ F, lam := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hK
  set c := lam * F.card / (2 * C)
  have hc0 : 0 ≤ c := by positivity
  have hsplit : ∑ p ∈ X, w p * m p ≤
      ∑ p ∈ X, w p * c + ∑ p ∈ X.filter (fun p => c ≤ m p), w p * m p := by
    rw [← sum_filter_add_sum_filter_not X (fun p => c ≤ m p) (fun p => w p * m p)]
    have : ∑ p ∈ X.filter (fun p => ¬ c ≤ m p), w p * m p ≤ ∑ p ∈ X, w p * c := by
      refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ X)
        fun p _ _ => mul_nonneg (hw p) hc0)
      exact mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 hp).2).le (hw p)
    linarith
  have hXc : ∑ p ∈ X, w p * c ≤ C * c := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hX hc0
  have hCc : C * c = lam * F.card / 2 := by simp only [c]; field_simp
  have hG : lam * F.card / 2 ≤ ∑ p ∈ X.filter (fun p => c ≤ m p), w p * m p := by linarith
  have hpair : c * (lam * F.card / 2) ≤ ∑ k ∈ F, ∑ k' ∈ F, ∑ p ∈ K k ∩ K k', w p := by
    rw [hsum2]
    calc c * (lam * F.card / 2) ≤ c * ∑ p ∈ X.filter (fun p => c ≤ m p), w p * m p :=
          mul_le_mul_of_nonneg_left hG hc0
      _ = ∑ p ∈ X.filter (fun p => c ≤ m p), w p * m p * c := by
          rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ X.filter (fun p => c ≤ m p), w p * m p * m p := sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (mem_filter.1 hp).2 (mul_nonneg (hw p) (hm0 p))
      _ ≤ ∑ p ∈ X, w p * m p * m p := sum_le_sum_of_subset_of_nonneg (filter_subset _ X)
          fun p _ _ => mul_nonneg (mul_nonneg (hw p) (hm0 p)) (hm0 p)
  -- an average row
  obtain ⟨k₀, hk₀, hk₀big⟩ : ∃ k₀ ∈ F, lam ^ 2 * F.card / (4 * C) ≤ ∑ k' ∈ F, ∑ p ∈ K k₀ ∩ K k', w p := by
    by_contra hne
    push Not at hne
    have : ∑ k ∈ F, ∑ k' ∈ F, ∑ p ∈ K k ∩ K k', w p < ∑ _k ∈ F, lam ^ 2 * F.card / (4 * C) :=
      sum_lt_sum_of_nonempty ⟨k₁, hk₁⟩ hne
    rw [sum_const, nsmul_eq_mul] at this
    have e : c * (lam * F.card / 2) = F.card * (lam ^ 2 * F.card / (4 * C)) := by
      simp only [c]; field_simp; ring
    linarith
  exact ⟨k₀, hk₀, hk₀big⟩

end

end Kolmogorov.PointToSet
