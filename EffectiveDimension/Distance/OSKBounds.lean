/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKContra

/-!
# Orponen–Shmerkin 2301.10199, §4.6–4.7: the named bounds for `K_θ`

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, (4.47), Lemmas 4.55, 4.61, 4.82 and the
regularity of `μ` (text l. 1690–1830).

`oskK` is the paper's `K_θ = B(1) ∩ H_θ(K, δ^{-σ'}) \ H_{θ,loc}(K, σ, δ, δ^{ε})` in cell form
(`osHigh` at level `N` minus `osLocHigh`, inside the unit cell). The lemmas below derive the
hypotheses `CU, D, Q, Nb, Wc, Mc, Qb, NA` of `osk_contra` from the Frostman and regularity
constant `C` and the locality of `oskK`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **`K_θ`** in cell form. -/
def oskK (ω' ωL : ℝ) (N : ℕ) (σ M : ℝ) (j₀ : ℕ) (l : ℝ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  ((osHigh ω' N N N l M P) \ (osLocHigh ωL N σ j₀ l P)).filter fun p => osAnc 0 N p = (0, 0)

section

variable {ω' ωL : ℝ} {N : ℕ} {σ M : ℝ} {j₀ : ℕ} {l : ℝ} {P : Finset (ℤ × ℤ)}

theorem oskK_subset : oskK ω' ωL N σ M j₀ l P ⊆ P := fun _ hp =>
  (mem_filter.1 (mem_sdiff.1 (mem_filter.1 hp).1).1).1

theorem oskK_unit {p : ℤ × ℤ} (hp : p ∈ oskK ω' ωL N σ M j₀ l P) :
    (0 ≤ p.1 ∧ p.1 < 2 ^ N) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ N) :=
  (osAnc_zero_eq_zero_iff N p).1 (mem_filter.1 hp).2

theorem oskK_high {p : ℤ × ℤ} (hp : p ∈ oskK ω' ωL N σ M j₀ l P) :
    M ≤ (osMult ω' N N N l P p : ℝ) :=
  (mem_filter.1 (mem_sdiff.1 (mem_filter.1 hp).1).1).2

theorem oskK_loc {p : ℤ × ℤ} (hp : p ∈ oskK ω' ωL N σ M j₀ l P) {b j : ℕ} (hb : b ≤ N)
    (hj₀ : j₀ ≤ j) (hjb : j ≤ b) : (osMult ωL N b j l P p : ℝ) < 4 * 2 ^ (σ * j) := by
  have h := (mem_sdiff.1 (mem_filter.1 hp).1).2
  rw [mem_osLocHigh] at h
  by_contra hc
  push Not at hc
  exact h ⟨oskK_subset hp, b, mem_range.2 (Nat.lt_succ_of_le hb), j, mem_Icc.2 ⟨hj₀, hjb⟩, hc⟩

end

variable {N : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}

/-- The unit cell carries weight `≤ C`. -/
theorem osk_unit_weight (hF : OSFrostW N t C P w) :
    ∑ p ∈ P.filter (fun p => osAnc 0 N p = (0, 0)), w p ≤ C := by
  have h := hF.2 0 (Nat.zero_le _) (0, 0) 0
  simp only [Nat.cast_zero, sub_zero, mul_zero, Real.rpow_zero, mul_one] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF.1 p) h
  obtain ⟨hpP, hp0⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hpP, ?_⟩
  rw [hp0]; simp

/-- A level-`h` cell carries weight `≤ C 2^{-th}`. -/
theorem osk_cell_weight (hF : OSFrostW N t C P w) {h : ℕ} (hhN : h ≤ N) (B : ℤ × ℤ) :
    ∑ p ∈ P.filter (fun p => osAnc h N p = B), w p ≤ C * (2 : ℝ) ^ (-(t * h)) := by
  have h1 := hF.2 h hhN B 0
  have e : t * (((0 : ℕ) : ℝ) - h) = -(t * h) := by push_cast; ring
  rw [e] at h1
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF.1 p) h1
  obtain ⟨hpP, hpB⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hpP, ?_⟩
  rw [hpB]; constructor <;> simp

/-- The level-`h` cells of the unit cell number `≤ C 2^{th}`. -/
theorem osk_card_cells (hR : OSRegW N t C P) {h : ℕ} (hhN : h ≤ N) {S : Finset (ℤ × ℤ)}
    (hSP : S ⊆ P) (hU : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 < 2 ^ N) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ N)) :
    ((S.image (osAnc h N)).card : ℝ) ≤ C * (2 : ℝ) ^ (t * h) := by
  refine le_trans (Nat.cast_le.2 (card_le_card fun B hB => ?_)) (hR h hhN (0, 0) h)
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hB
  refine mem_filter.2 ⟨mem_image_of_mem _ (hSP hp), ?_⟩
  have hu := osk_anc_unit (hU p hp) hhN
  exact osk_inWin_unit hu ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩

/-- **Lemma 4.82** (weight per bin per cell). -/
theorem osk_bin_cell_weight {ω σ l : ℝ} (hω : 1 ≤ ω) (hC0 : 0 ≤ C) (hF : OSFrostW N t C P w) {h : ℕ}
    (hN : h + h = N) {S : Finset (ℤ × ℤ)} (hSP : S ⊆ P)
    (hL : ∀ p ∈ S, (osMult ω N N h l P p : ℝ) < 4 * 2 ^ (σ * h)) (B : ℤ × ℤ) (b : ℤ) :
    ∑ p ∈ (S.filter fun p => osAnc h N p = B).filter (fun p => ⌊osPi l p⌋ = b), w p ≤
      4 * 2 ^ (σ * h) * (C * (2 : ℝ) ^ (-(t * N))) := by
  rw [filter_filter]
  have hc := card_cell_bin_lt hω hN hSP hL B b
  have hC : 0 ≤ C * (2 : ℝ) ^ (-(t * N)) := mul_nonneg hC0 (by positivity)
  refine (hF.sum_le_card ((filter_subset _ _).trans hSP)).trans ?_
  exact mul_le_mul_of_nonneg_right hc.le hC

/-- **Lemma 4.61 on a tube**, (4.74) and (4.79): the `δ`-bins of `π_{k'δ}(K_{k'} ∩ T)` for a tube
`T` of level-`h` cells with `⌊π_{kδ}(B)⌋ = m`, `|k - k'| ≤ 2^h`. -/
theorem osk_tube_bins {ω' ωL σ M δ : ℝ} {h j₀ : ℕ} (hN : h + h = N) (hω' : 0 ≤ ω')
    (hω'D : ω' ≤ 2 ^ h) (hωL : 8 ≤ ωL) (h15 : 15 ≤ 2 ^ h) (hC : 0 ≤ C) (hR : OSRegW N t C P)
    (hj₀ : j₀ ≤ h) (hδ : 0 < δ) (hδN : δ * 2 ^ N = 1) {k k' : ℤ} (hk : 0 ≤ k ∧ k < 2 ^ N)
    (hk' : 0 ≤ k' ∧ k' < 2 ^ N) (hkk : |k' - k| ≤ 2 ^ h) {Bc : Finset (ℤ × ℤ)} {m : ℤ}
    (hBm : ∀ B ∈ Bc, ⌊osPi ((k : ℝ) * δ) B⌋ = m) :
    ((osBins ((k' : ℝ) * δ) ((oskK ω' ωL N σ M j₀ ((k' : ℝ) * δ) P).filter
      fun p => osAnc h N p ∈ Bc)).card : ℝ) * M ≤
      (2 * ω' + 2) * ((8 * 2 ^ (σ * h) + 2 * 2 ^ (t * (5 : ℕ))) * (C * 2 ^ (t * h))) := by
  classical
  have hhN : h ≤ N := by omega
  have hNh : N - h = h := by omega
  have hD : (2 : ℝ) ^ (N - h) = 2 ^ h := by rw [hNh]
  have hDpos : (0 : ℝ) < 2 ^ h := by positivity
  have hkr : ∀ x : ℤ, 0 ≤ x ∧ x < 2 ^ N → 0 ≤ (x : ℝ) * δ ∧ (x : ℝ) * δ < 1 := fun x hx => by
    have h0 : (0 : ℝ) ≤ x := by exact_mod_cast hx.1
    have h1 : (x : ℝ) < 2 ^ N := by exact_mod_cast hx.2
    exact ⟨by positivity, by nlinarith⟩
  have key := card_bins_tube_mul_le (W := 5) (e := 5) (a := h) (n := N) (ω := ωL) (σ := σ)
    (L := ((m - 1 : ℤ) : ℝ) * 2 ^ h) (P := P)
    (S := (oskK ω' ωL N σ M j₀ ((k' : ℝ) * δ) P).filter fun p => osAnc h N p ∈ Bc)
    (hkr k' hk').1 (hkr k' hk').2 hω' (by rw [hD]; exact hω'D) (by push_cast; linarith)
    (by omega) (by norm_num) hC hhN hR (fun p hp => oskK_unit (mem_filter.1 hp).1)
    (fun p hp => oskK_high (mem_filter.1 hp).1)
    (fun p hp => oskK_loc (mem_filter.1 hp).1 hhN hj₀ le_rfl) ?_
  · rw [hNh] at key; exact key
  intro p hp
  obtain ⟨hpK, hpB⟩ := mem_filter.1 hp
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := oskK_unit hpK
  obtain ⟨b1, b2⟩ := osPi_anc_bounds (hkr k hk).1 (hkr k hk).2 h N p
  rw [hD] at b1 b2
  have hm := hBm _ hpB
  have hm1 : (m : ℝ) ≤ osPi ((k : ℝ) * δ) (osAnc h N p) := by rw [← hm]; exact Int.floor_le _
  have hm2 : osPi ((k : ℝ) * δ) (osAnc h N p) < m + 1 := by rw [← hm]; exact Int.lt_floor_add_one _
  have hid : osPi ((k' : ℝ) * δ) p = osPi ((k : ℝ) * δ) p + ((k' - k : ℤ) : ℝ) * δ * p.2 := by
    simp only [osPi]; push_cast; ring
  have hp2 : (0 : ℝ) ≤ p.2 := by exact_mod_cast u3
  have hp2' : (p.2 : ℝ) < 2 ^ N := by exact_mod_cast u4
  have hkk' : |((k' - k : ℤ) : ℝ)| ≤ 2 ^ h := by exact_mod_cast hkk
  have hsh : |((k' - k : ℤ) : ℝ) * δ * p.2| < 2 ^ h := by
    rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg hp2]
    calc |((k' - k : ℤ) : ℝ)| * δ * p.2 ≤ 2 ^ h * δ * p.2 := by gcongr
      _ < 2 ^ h * δ * 2 ^ N := by
          by_cases hz : (p.2 : ℝ) = 0
          · rw [hz, mul_zero]; positivity
          · exact mul_lt_mul_of_pos_left hp2' (by positivity)
      _ = 2 ^ h := by rw [mul_assoc, hδN, mul_one]
  rw [abs_lt] at hsh
  have e1 : (m : ℝ) * 2 ^ h ≤ 2 ^ h * osPi ((k : ℝ) * δ) (osAnc h N p) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm1 hDpos.le
  have e2 : 2 ^ h * osPi ((k : ℝ) * δ) (osAnc h N p) < 2 ^ h * ((m : ℝ) + 1) :=
    mul_lt_mul_of_pos_left hm2 hDpos
  rw [hid]
  push_cast
  push_cast at hsh
  constructor <;> nlinarith

end

end Kolmogorov.PointToSet
