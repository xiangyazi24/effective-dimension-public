/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKPair

/-!
# Orponen–Shmerkin 2301.10199, §4.8: heavy cells, tubes and the heavy tube

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.8, (4.67)–(4.78) (text l. 1849–1966).

Counting tools in cell form (level `N`, coarse level `h ≤ N`):
* `osk_sum_heavy`: the heavy part of a sum (the paper's light/heavy split of `B_Δ`, (4.68));
* `osk_card_tubes_mul_le`: if every heavy cell meets `≥ β` `δ`-bins of `π_θ(K)` then the number of
  tubes `⌊π_θ(B)⌋` times `β` is at most `3 |π_θ(K)|_δ` (the count before (4.71));
* `osk_card_le_osMult`: cells in one tube within a window of a point `p` are counted by the
  multiplicity of `p` (used for `|B(T₀)| ≲ Δ^{-σ}` and Lemma 4.75);
* `osk_dense_row`: the averaging step from (4.73) to (4.77).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **(4.68)**: the cells with value at least `S / (2D)` carry half of a sum `≥ S` over `≤ D` cells. -/
theorem osk_sum_heavy {Y : Finset (ℤ × ℤ)} {v : ℤ × ℤ → ℝ} {S D : ℝ} (hD : 0 < D) (hS0 : 0 ≤ S)
    (hY : (Y.card : ℝ) ≤ D) (hS : S ≤ ∑ B ∈ Y, v B) :
    S / 2 ≤ ∑ B ∈ Y.filter (fun B => S / (2 * D) ≤ v B), v B := by
  classical
  have h := sum_filter_add_sum_filter_not Y (fun B => S / (2 * D) ≤ v B) v
  have hl : ∑ B ∈ Y.filter (fun B => ¬ S / (2 * D) ≤ v B), v B ≤ S / 2 := by
    refine (sum_le_sum fun B hB => (not_le.1 (mem_filter.1 hB).2).le).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h1 : ((Y.filter fun B => ¬ S / (2 * D) ≤ v B).card : ℝ) ≤ D :=
      (Nat.cast_le.2 (card_filter_le _ _)).trans hY
    calc _ ≤ D * (S / (2 * D)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = S / 2 := by field_simp
  linarith

/-- A `δ`-bin of `π_l(q)` lies in the range `[m 2^{N-h}, (m+3) 2^{N-h})` of the tube of the
level-`h` ancestor of `q`, `m = ⌊π_l(osAnc h N q)⌋`. -/
theorem osk_bin_in_tube {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {h N : ℕ} (q : ℤ × ℤ) :
    ⌊osPi l (osAnc h N q)⌋ ≤ ⌊osPi l q⌋ / 2 ^ (N - h) ∧
      ⌊osPi l q⌋ / 2 ^ (N - h) ≤ ⌊osPi l (osAnc h N q)⌋ + 2 := by
  obtain ⟨b1, b2⟩ := osPi_anc_bounds hl0 hl1 h N q
  set m := ⌊osPi l (osAnc h N q)⌋
  have hm1 : (m : ℝ) ≤ osPi l (osAnc h N q) := Int.floor_le _
  have hm2 : osPi l (osAnc h N q) < m + 1 := Int.lt_floor_add_one _
  have hD : (0 : ℤ) < 2 ^ (N - h) := by positivity
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ (N - h) := by positivity
  constructor
  · apply Int.le_ediv_of_mul_le hD
    apply Int.le_floor.2
    push_cast
    nlinarith
  · apply Int.lt_add_one_iff.1
    apply Int.ediv_lt_of_lt_mul hD
    apply Int.floor_lt.2
    push_cast
    nlinarith

/-- **Count of tubes** (before (4.71)): every `δ`-bin lies in at most three tube ranges. -/
theorem osk_card_tubes_mul_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {h N : ℕ}
    {S H : Finset (ℤ × ℤ)} {β : ℝ}
    (hβ : ∀ B ∈ H, β ≤ (osBins l (S.filter fun p => osAnc h N p = B)).card) :
    ((H.image fun B => ⌊osPi l B⌋).card : ℝ) * β ≤ 3 * (osBins l S).card := by
  classical
  set Tm := H.image fun B => ⌊osPi l B⌋
  set D : ℤ := 2 ^ (N - h)
  have hrep : ∀ m ∈ Tm, ∃ B ∈ H, ⌊osPi l B⌋ = m := fun m hm => by simpa [Tm] using hm
  choose! Bm hBm hBmm using hrep
  set R : ℤ → Finset ℤ := fun m => (osBins l S).filter fun b => m ≤ b / D ∧ b / D ≤ m + 2
  have hsub : ∀ m ∈ Tm, osBins l (S.filter fun p => osAnc h N p = Bm m) ⊆ R m := by
    intro m hm b hb
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
    obtain ⟨hqS, hqB⟩ := mem_filter.1 hq
    have ht := osk_bin_in_tube hl0 hl1 (h := h) (N := N) q
    rw [hqB, hBmm m hm] at ht
    exact mem_filter.2 ⟨mem_image.2 ⟨q, hqS, rfl⟩, ht⟩
  have h1 : (Tm.card : ℝ) * β ≤ ∑ m ∈ Tm, ((R m).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun m hm => (hβ _ (hBm m hm)).trans (Nat.cast_le.2 (card_le_card (hsub m hm)))
  have h2 : ∑ m ∈ Tm, (R m).card ≤ 3 * (osBins l S).card := by
    have e : ∑ m ∈ Tm, (R m).card = ∑ b ∈ osBins l S, (Tm.filter fun m => m ≤ b / D ∧ b / D ≤ m + 2).card := by
      simp only [R, card_eq_sum_ones, sum_filter]
      exact sum_comm
    rw [e, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun b _ => ?_
    calc (Tm.filter fun m => m ≤ b / D ∧ b / D ≤ m + 2).card ≤ (Icc (b / D - 2) (b / D)).card :=
          card_le_card fun m hm => by
            obtain ⟨_, h1, h2⟩ := mem_filter.1 hm
            exact mem_Icc.2 ⟨by omega, h1⟩
      _ = 3 := by rw [Int.card_Icc]; omega
  exact h1.trans (by exact_mod_cast h2)

/-- **Cells of one tube inside a window** are counted by the multiplicity at level `h`. -/
theorem osk_card_le_osMult {ω l : ℝ} (hω : 1 ≤ ω) {h N j : ℕ} {P Z : Finset (ℤ × ℤ)} {m : ℤ}
    (hZP : Z ⊆ P.image (osAnc h N)) (hZm : ∀ B ∈ Z, ⌊osPi l B⌋ = m) {p : ℤ × ℤ}
    (hpm : ⌊osPi l (osAnc h N p)⌋ = m) (hwin : ∀ B ∈ Z, osInWin (osAnc h N p) j B) :
    Z.card ≤ osMult ω N h j l P p := by
  classical
  refine card_le_card fun B hB => ?_
  refine mem_filter.2 ⟨mem_filter.2 ⟨hZP hB, hwin B hB⟩, (osLineNbr_iff _ _ _ _).2 ?_⟩
  exact (Int.abs_sub_lt_one_of_floor_eq_floor ((hZm B hB).trans hpm.symm)).le.trans hω

/-- **(4.73) ⟹ (4.77)**: a sum `≥ G |F|` of terms `≤ U` has `≥ G|F|/(2U)` terms `≥ G/2`. -/
theorem osk_dense_row {ι : Type*} {F : Finset ι} {u : ι → ℝ} {G U : ℝ} (hG : 0 ≤ G)
    (hsum : G * F.card ≤ ∑ k ∈ F, u k) (hU : ∀ k ∈ F, u k ≤ U) :
    G * F.card ≤ 2 * U * (F.filter fun k => G / 2 ≤ u k).card := by
  classical
  have h := sum_filter_add_sum_filter_not F (fun k => G / 2 ≤ u k) u
  have h1 : ∑ k ∈ F.filter (fun k => G / 2 ≤ u k), u k ≤ U * (F.filter fun k => G / 2 ≤ u k).card := by
    refine (sum_le_sum fun k hk => hU k (mem_filter.1 hk).1).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ k ∈ F.filter (fun k => ¬ G / 2 ≤ u k), u k ≤ G / 2 * F.card := by
    refine (sum_le_sum fun k hk => (not_le.1 (mem_filter.1 hk).2).le).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_le _ _) (by linarith)
  linarith

end

end Kolmogorov.PointToSet
