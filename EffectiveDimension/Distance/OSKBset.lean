/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKGoodTube

/-!
# Orponen–Shmerkin 2301.10199, Lemma 4.75 and Corollary 4.85 in cell form

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Lemma 4.75 and Corollary 4.85 (text l. 1925–2050).

`osk_bset_delta`: the second coordinates `B` of the heavy cells `B(T₀)` in one tube form a
`(Δ, σ, C')`-set with `C' = 24 · 2^{j₀} · Δ^{-σ} / |B(T₀)|`, where `2^{j₀} Δ` is the smallest radius
at which the local multiplicity bound `osMult ω N h j < 4 · 2^{σ j}` holds (`j₀ ≤ j ≤ h`).
The paper's proof covers `B(x, R)` by `B(x₀, 8R)` around one point `x₀ ∈ K₀`; here the anchor is
one cell of the tube inside the ball, and the window around it has radius `≤ 6 R / Δ`.
Below `2^{j₀} Δ` the count is bounded by the window `2^{j₀}` (the paper's trivial estimate in
Cor. 4.85).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- `2^{σ j} ≤ y^σ` when `2^j ≤ y`. -/
theorem osk_two_rpow_le {σ y : ℝ} (hσ : 0 ≤ σ) {j : ℕ} (hj : (2 : ℝ) ^ j ≤ y) :
    (2 : ℝ) ^ (σ * j) ≤ y ^ σ := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) hj hσ

/-- Cells of one tube are determined by their second coordinate. -/
theorem osk_tube_snd_inj {l : ℝ} {m : ℤ} {Bc : Finset (ℤ × ℤ)} (hBm : ∀ B ∈ Bc, ⌊osPi l B⌋ = m) :
    Set.InjOn Prod.snd (Bc : Set (ℤ × ℤ)) := by
  intro B hB B' hB' he
  have h := Int.abs_sub_lt_one_of_floor_eq_floor ((hBm B hB).trans (hBm B' hB').symm)
  simp only [osPi, he] at h
  have h1 : |((B.1 - B'.1 : ℤ) : ℝ)| < 1 := by push_cast; simpa using h
  have h2 : B.1 = B'.1 := by
    have : |B.1 - B'.1| < 1 := by exact_mod_cast h1
    rw [abs_lt] at this; omega
  exact Prod.ext h2 he

/-- **Lemma 4.75 / Corollary 4.85.** -/
theorem osk_bset_delta {ω l σ δ : ℝ} (hω : 1 ≤ ω) (hl : |l| ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ)
    {h N j₀ : ℕ} (hhN : h ≤ N) (hj₀ : j₀ ≤ h) (hδh : δ * 2 ^ h = 1) {P K₀ Bc : Finset (ℤ × ℤ)} {m₀ : ℤ}
    (hBcK : Bc ⊆ K₀.image (osAnc h N)) (hKP : K₀ ⊆ P)
    (hU : ∀ p ∈ K₀, (0 ≤ p.1 ∧ p.1 < 2 ^ N) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ N))
    (hBm : ∀ B ∈ Bc, ⌊osPi l B⌋ = m₀)
    (hloc : ∀ p ∈ K₀, ∀ j : ℕ, j₀ ≤ j → j ≤ h → (osMult ω N h j l P p : ℝ) < 4 * 2 ^ (σ * j))
    (hne : Bc.Nonempty) :
    IsDeltaSetZ δ σ (24 * 2 ^ j₀ * 2 ^ (σ * h) / Bc.card) (Bc.image Prod.snd) := by
  classical
  refine ⟨hne.image _, fun x r hr hr1 => ?_⟩
  rw [card_image_of_injOn (osk_tube_snd_inj hBm)]
  have hBc : (0 : ℝ) < Bc.card := by exact_mod_cast card_pos.2 hne
  have hh2 : (0 : ℝ) < 2 ^ h := by positivity
  set E := r * 2 ^ h with hEdef
  have hE1 : 1 ≤ E := by rw [← hδh]; exact mul_le_mul_of_nonneg_right hr hh2.le
  have hrhs : 24 * 2 ^ j₀ * 2 ^ (σ * h) / Bc.card * r ^ σ * Bc.card = 24 * 2 ^ j₀ * E ^ σ := by
    rw [hEdef, Real.mul_rpow (by linarith) hh2.le, mul_comm σ, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    field_simp
  rw [hrhs, filter_image]
  refine (Nat.cast_le.2 card_image_le).trans ?_
  set Z := Bc.filter fun B => |(B.2 : ℝ) * δ - x| < r
  have hEσ : 1 ≤ E ^ σ := Real.one_le_rpow hE1 hσ0
  rcases Z.eq_empty_or_nonempty with hZ | ⟨B', hB'⟩
  · rw [hZ, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hB'Bc, hB'x⟩ := mem_filter.1 hB'
  obtain ⟨p, hp, hpB'⟩ := mem_image.1 (hBcK hB'Bc)
  -- all of `Z` is close to `B'`
  have hclose : ∀ B ∈ Z, |((B.1 - B'.1 : ℤ) : ℝ)| ≤ 3 * E ∧ |((B.2 - B'.2 : ℤ) : ℝ)| ≤ 3 * E := by
    intro B hB
    obtain ⟨hBBc, hBx⟩ := mem_filter.1 hB
    have h2 : |((B.2 - B'.2 : ℤ) : ℝ)| ≤ 2 * E := by
      have hd : |((B.2 - B'.2 : ℤ) : ℝ)| * δ < 2 * r := by
        rw [← abs_of_pos hδ, ← abs_mul]; push_cast
        calc |((B.2 : ℝ) - B'.2) * δ| = |((B.2 : ℝ) * δ - x) - ((B'.2 : ℝ) * δ - x)| := by ring_nf
          _ ≤ |(B.2 : ℝ) * δ - x| + |(B'.2 : ℝ) * δ - x| := abs_sub _ _
          _ < 2 * r := by linarith
      have : |((B.2 - B'.2 : ℤ) : ℝ)| = |((B.2 - B'.2 : ℤ) : ℝ)| * δ * 2 ^ h := by
        rw [mul_assoc, hδh, mul_one]
      rw [this, hEdef]
      nlinarith
    refine ⟨?_, h2.trans (by linarith)⟩
    have hf := Int.abs_sub_lt_one_of_floor_eq_floor ((hBm B hBBc).trans (hBm B' hB'Bc).symm)
    simp only [osPi] at hf
    have e : ((B.1 - B'.1 : ℤ) : ℝ) = ((B.1 : ℝ) + l * B.2 - (B'.1 + l * B'.2)) -
        l * ((B.2 - B'.2 : ℤ) : ℝ) := by push_cast; ring
    rw [e]
    calc _ ≤ |(B.1 : ℝ) + l * B.2 - (B'.1 + l * B'.2)| + |l * ((B.2 - B'.2 : ℤ) : ℝ)| := abs_sub _ _
      _ ≤ 1 + 1 * (2 * E) := by
          rw [abs_mul]
          exact add_le_add hf.le (mul_le_mul hl h2 (abs_nonneg _) zero_le_one)
      _ ≤ 3 * E := by linarith
  have hpm : ⌊osPi l (osAnc h N p)⌋ = m₀ := by rw [hpB']; exact hBm B' hB'Bc
  have hZP : Z ⊆ P.image (osAnc h N) :=
    (filter_subset _ _).trans (hBcK.trans (image_subset_image hKP))
  have hcount : ∀ j : ℕ, j₀ ≤ j → j ≤ h → (∀ B ∈ Z, osInWin (osAnc h N p) j B) →
      (Z.card : ℝ) < 4 * 2 ^ (σ * j) := fun j hj1 hj2 hw =>
    (Nat.cast_le.2 (osk_card_le_osMult hω hZP (fun B hB => hBm B (mem_filter.1 hB).1) hpm hw)).trans_lt
      (hloc p hp j hj1 hj2)
  have hwinZ : ∀ j : ℕ, 3 * E ≤ 2 ^ j → ∀ B ∈ Z, osInWin (osAnc h N p) j B := by
    intro j hj B hB
    obtain ⟨c1, c2⟩ := hclose B hB
    rw [hpB']
    constructor
    · have : ((|B.1 - B'.1| : ℤ) : ℝ) ≤ ((2 ^ j : ℤ) : ℝ) := by push_cast at c1 ⊢; linarith
      exact_mod_cast this
    · have : ((|B.2 - B'.2| : ℤ) : ℝ) ≤ ((2 ^ j : ℤ) : ℝ) := by push_cast at c2 ⊢; linarith
      exact_mod_cast this
  have hex : ∃ j : ℕ, 3 * E ≤ 2 ^ j :=
    (pow_unbounded_of_one_lt (3 * E) one_lt_two).imp fun _ h => h.le
  set j := Nat.find hex
  have hj : 3 * E ≤ 2 ^ j := Nat.find_spec hex
  have hj1 : 1 ≤ j := by
    by_contra h0; push Not at h0
    have : j = 0 := by omega
    rw [this, pow_zero] at hj; linarith
  have hjlt : (2 : ℝ) ^ (j - 1) < 3 * E := not_le.1 (Nat.find_min hex (by omega))
  have hjpow : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hE0 : 0 ≤ E := by linarith
  have hEσ0 : 0 ≤ E ^ σ := Real.rpow_nonneg hE0 σ
  have hc_le : ∀ c : ℝ, 1 ≤ c → (c * E) ^ σ ≤ c * E ^ σ := fun c hc => by
    rw [Real.mul_rpow (by linarith) hE0]
    refine mul_le_mul_of_nonneg_right ?_ hEσ0
    calc c ^ σ ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc hσ1
      _ = c := Real.rpow_one c
  have h2j₀ : (1 : ℝ) ≤ 2 ^ j₀ := one_le_pow₀ one_le_two
  rcases le_or_gt j j₀ with hjj | hjj
  · -- window `2^{j₀}`
    have h1 := hcount j₀ le_rfl hj₀ (hwinZ j₀ (hj.trans (pow_le_pow_right₀ one_le_two hjj)))
    have h2 : (2 : ℝ) ^ (σ * j₀) ≤ 2 ^ j₀ := by
      refine (osk_two_rpow_le hσ0 le_rfl).trans ?_
      calc ((2 : ℝ) ^ j₀) ^ σ ≤ ((2 : ℝ) ^ j₀) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2j₀ hσ1
        _ = 2 ^ j₀ := Real.rpow_one _
    nlinarith
  rcases le_or_gt j h with hjh | hjh
  · -- window `2^j ≤ 6E`
    have h1 := hcount j hjj.le hjh (hwinZ j hj)
    have h2 : (2 : ℝ) ^ (σ * j) ≤ 6 * E ^ σ :=
      (osk_two_rpow_le hσ0 (show (2 : ℝ) ^ j ≤ 6 * E by linarith)).trans (hc_le 6 (by norm_num))
    nlinarith
  · -- window `2^h`, all of the unit cell
    have hwin : ∀ B ∈ Z, osInWin (osAnc h N p) h B := by
      intro B hB
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (hBcK (mem_filter.1 hB).1)
      exact osk_inWin_unit (osk_anc_unit (hU q hq) hhN) (osk_anc_unit (hU p hp) hhN)
    have h1 := hcount h hj₀ le_rfl hwin
    have h3 : (2 : ℝ) ^ h ≤ 3 * E :=
      (pow_le_pow_right₀ one_le_two (show h ≤ j - 1 by omega)).trans hjlt.le
    have h2 : (2 : ℝ) ^ (σ * h) ≤ 3 * E ^ σ :=
      (osk_two_rpow_le hσ0 h3).trans (hc_le 3 (by norm_num))
    nlinarith

end

end Kolmogorov.PointToSet
