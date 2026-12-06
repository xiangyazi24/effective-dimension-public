/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW46Poly
import EffectiveDimension.Geometry.OSThmA1Heavy

/-!
# Ren–Wang, Proposition 4.6

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Proposition 4.6 (text l. 600–611) and its proof (l. 694–787).

With `δ = 2^{-n}`, `ε = 1/L0`, `Δ = 2^{-l}`: for a `(δ, s, C, M)`-nice configuration (`C ≤ δ^{-ε²}`) satisfying the
spacing conditions (14) above `Δ` and (15) below `Δ` (`RWSemiWellSpaced`),
`|T| ≥ c_ε δ^{35ε} min(M |P|, M^{3/2} |P|^{1/2}, δ^{-1} M)` (`rw_prop_46`).

The proof (`rw46_disj`): small `n` from `|T| ≥ M`; case A (`l L0 ≤ 8n`) from `rw46_caseA`; otherwise `l` is lowered to
`ν · 4L0 ≤ min(l, n - 7)` and `renWang_prop46_separatedScales` applies with `a = log₂(νL0) + 6`, `K = 3n + 4`, its polynomial losses
absorbed by `2^{cn/L0}` for `n ≥ n₀(L0)` (`RWPoly.eventually`).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

theorem rw46_rpow_add (x y : ℝ) : (2 : ℝ) ^ (x + y) = (2 : ℝ) ^ x * (2 : ℝ) ^ y :=
  Real.rpow_add two_pos x y

theorem rw46_rpow_mono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem rw46_rpow_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (x * 2) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) x 2]; norm_num

/-- `|P|, |⋃ T(p)| ≤ 2^{3n+4}`. -/
theorem rw46_cards_le {n M : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p)
    (hTf : ∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) :
    P.card ≤ 2 ^ (3 * n + 4) ∧ (P.biUnion Tf).card ≤ 2 ^ (3 * n + 4) := by
  have h4 : P.card ≤ 4 ^ n := rw46_card_le_four_pow hP
  have e4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  constructor
  · rw [e4] at h4; exact h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · calc (P.biUnion Tf).card ≤ ∑ p ∈ P, (Tf p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 ^ (n + 4) := sum_le_sum fun p hp => card_tubes_through_le (hP p hp) (hTf p hp).2.2
      _ = P.card * 2 ^ (n + 4) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ (2 * n) * 2 ^ (n + 4) := by rw [← e4]; exact Nat.mul_le_mul_right _ h4
      _ = 2 ^ (3 * n + 4) := by rw [← pow_add]; ring_nf

private theorem rw46_eventual_losses {L0 ν0 : ℕ} {C5 D : ℝ} (hL0r : (0 : ℝ) < L0) (hD0 : 0 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop, (L0 ^ 2 * (ν0 + 2) ≤ n ∧ 7 ≤ n) ∧
      rw46F L0 n * (D * 64) ≤ (2 : ℝ) ^ ((4 / (L0 : ℝ) ^ 2) * n) ∧
      rw46G L0 C5 n * D ^ 3 ≤ (2 : ℝ) ^ ((24 / (L0 : ℝ)) * n) ∧
      64 * 10801 * (n : ℝ) ≤ (2 : ℝ) ^ ((1 / (L0 : ℝ)) * n) := by
  have h1 : RWPoly fun n => rw46F L0 n * (D * 64) := (rwpoly_F L0).mul (RWPoly.const (by positivity))
  have h2 : RWPoly fun n => rw46G L0 C5 n * D ^ 3 := (rwpoly_G L0).mul (RWPoly.const (by positivity))
  have h3 : RWPoly fun n => 64 * 10801 * (n : ℝ) := by rwpoly
  filter_upwards [Filter.eventually_ge_atTop (L0 ^ 2 * (ν0 + 2) + 7),
    h1.eventually (c := 4 / (L0 : ℝ) ^ 2) (by positivity), h2.eventually (c := 24 / (L0 : ℝ)) (by positivity),
    h3.eventually (c := 1 / (L0 : ℝ)) (by positivity)]
    with n hn e1 e2 e3
  exact ⟨⟨by omega, by omega⟩, e1, e2, e3⟩

private theorem rw46_short_scale_loss {n l L0 : ℕ} {C : ℝ}
    (hL0r : (0 : ℝ) < L0) (hn1 : (1 : ℝ) ≤ n) (hC : 1 ≤ C)
    (hcase : l * L0 ≤ 8 * n)
    (hA : 64 * 10801 * (n : ℝ) ≤ (2 : ℝ) ^ ((1 / (L0 : ℝ)) * n))
    (hCsq : C ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2))
    (hexp1 : (n : ℝ) / L0 ^ 2 * 2 ≤ 1 / L0 * n) :
    64 * (1 + 10800 * n * (16 ^ l * C ^ 2)) ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) := by
  have h16 : (16 : ℝ) ^ l ≤ (2 : ℝ) ^ ((32 / (L0 : ℝ)) * n) := by
    have e : (16 : ℝ) ^ l = (2 : ℝ) ^ (((4 * l : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast, pow_mul]; norm_num
    rw [e]
    apply rw46_rpow_mono
    have hc' : (l : ℝ) * L0 ≤ 8 * n := by exact_mod_cast hcase
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0r]
    push_cast; nlinarith
  have hX1 : (1 : ℝ) ≤ 16 ^ l * C ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ hC)
  have hnX : (1 : ℝ) ≤ n * (16 ^ l * C ^ 2) := one_le_mul_of_one_le_of_one_le hn1 hX1
  calc 64 * (1 + 10800 * n * (16 ^ l * C ^ 2)) ≤ (64 * 10801 * (n : ℝ)) * 16 ^ l * C ^ 2 := by
        nlinarith
    _ ≤ (2 : ℝ) ^ ((1 / (L0 : ℝ)) * n) * (2 : ℝ) ^ ((32 / (L0 : ℝ)) * n) *
        (2 : ℝ) ^ ((1 / (L0 : ℝ)) * n) := by
        gcongr
        exact hCsq.trans (rw46_rpow_mono hexp1)
    _ = (2 : ℝ) ^ ((1 / (L0 : ℝ)) * n + (32 / (L0 : ℝ)) * n + (1 / (L0 : ℝ)) * n) := by
        rw [rw46_rpow_add, rw46_rpow_add]
    _ = (2 : ℝ) ^ ((34 * n : ℝ) / L0) := by congr 1; field_simp; ring

private theorem rw46_lowered_scale {n l L0 : ℕ} (hln : l ≤ n) (hn7 : 7 ≤ n) (hcase : ¬ l * L0 ≤ 8 * n) :
    let ν := min l (n - 7) / (4 * L0)
    let X := ν * (4 * L0)
    X ≤ l ∧ X + 7 ≤ n ∧ l - X ≤ 4 * L0 + 6 ∧ 2 * n ≤ L0 ^ 2 * (ν + 2) := by
  dsimp only
  push Not at hcase
  have hL09 : 9 ≤ L0 := by
    by_contra h9
    push Not at h9
    have : l * L0 ≤ n * 8 := Nat.mul_le_mul hln (by omega)
    omega
  set l1 := min l (n - 7) with hl1
  set ν := l1 / (4 * L0) with hν
  have hdiv := Nat.div_add_mod l1 (4 * L0)
  have hmod := Nat.mod_lt l1 (show 0 < 4 * L0 by omega)
  set X := ν * (4 * L0) with hX
  set r := l1 % (4 * L0) with hr
  have hXr : X + r = l1 := by rw [hX, mul_comm]; exact hdiv
  have hXl : X ≤ l := by omega
  have hXn : X + 7 ≤ n := by omega
  have hlX : l - X ≤ 4 * L0 + 6 := by omega
  have hl1lt : l1 < 4 * L0 * (ν + 1) := by
    have : 4 * L0 * (ν + 1) = X + 4 * L0 := by rw [hX]; ring
    omega
  have h2n : 2 * n ≤ L0 ^ 2 * (ν + 2) := by
    rcases le_total l (n - 7) with h | h
    · have hl1l : l1 = l := min_eq_left h
      rw [hl1l] at hl1lt
      have h1 : l * L0 < 4 * L0 * (ν + 1) * L0 := Nat.mul_lt_mul_of_pos_right hl1lt (by omega)
      have e : 4 * L0 * (ν + 1) * L0 = 4 * (L0 ^ 2 * (ν + 1)) := by ring
      have e2 : L0 ^ 2 * (ν + 2) = L0 ^ 2 * (ν + 1) + L0 ^ 2 := by ring
      omega
    · have hl1l : l1 = n - 7 := min_eq_right h
      rw [hl1l] at hl1lt
      have hsq : 9 * L0 ≤ L0 ^ 2 := by nlinarith
      have h8 : 8 * L0 * (ν + 1) ≤ L0 ^ 2 * (ν + 1) := Nat.mul_le_mul_right _ (by omega)
      have h81 : 81 ≤ L0 ^ 2 := by nlinarith
      have e : 4 * L0 * (ν + 1) * 2 = 8 * L0 * (ν + 1) := by ring
      have e2 : L0 ^ 2 * (ν + 2) = L0 ^ 2 * (ν + 1) + L0 ^ 2 := by ring
      omega

  exact ⟨hXl, hXn, hlX, h2n⟩

private theorem rw46_log_bounds {ν L0 : ℕ} (hν1 : 1 ≤ ν) (hL0 : 2 ≤ L0)
    (h64 : 64 * L0 * ν ≤ 2 ^ ν) :
    let a := Nat.log 2 (ν * L0) + 6
    a ≤ ν ∧ 14 * (ν * (4 * L0)) ≤ (2 ^ a - 5) ^ 2 := by
  dsimp only
  set a := Nat.log 2 (ν * L0) + 6 with ha
  have hY1 : 1 ≤ ν * L0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have haν : a ≤ ν := by
    have h1 : 2 ^ a ≤ 64 * (ν * L0) := by
      rw [ha, pow_add]
      have := Nat.pow_log_le_self 2 (show ν * L0 ≠ 0 by omega)
      norm_num; omega
    have h2 : 2 ^ a ≤ 2 ^ ν := h1.trans (by rw [← mul_assoc, mul_comm 64 ν]; nlinarith)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have h14 : 14 * (ν * (4 * L0)) ≤ (2 ^ a - 5) ^ 2 := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (ν * L0)
    have h32 : 32 * (ν * L0) < 2 ^ a := by
      rw [ha, show Nat.log 2 (ν * L0) + 6 = (Nat.log 2 (ν * L0)).succ + 5 by omega, pow_add]
      norm_num; omega
    have h27 : 27 * (ν * L0) ≤ 2 ^ a - 5 := by omega
    have hsq : (27 * (ν * L0)) ^ 2 ≤ (2 ^ a - 5) ^ 2 := Nat.pow_le_pow_left h27 2
    have e : 14 * (ν * (4 * L0)) = 56 * (ν * L0) := by ring
    rw [e]
    nlinarith

  exact ⟨haν, h14⟩

private theorem rw46_incidence_threshold {n ν L0 : ℕ} {C' D : ℝ}
    (hn7 : 7 ≤ n) (hXn : ν * (4 * L0) + 7 ≤ n) (hL0 : 2 ≤ L0)
    (hC'1 : 1 ≤ C') (h2n : 2 * n ≤ L0 ^ 2 * (ν + 2))
    (hF : rw46F L0 n * (D * 64) ≤ (2 : ℝ) ^ ((4 / (L0 : ℝ) ^ 2) * n))
    (hC'sq : C' ^ 2 ≤ D * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2)) :
    rw44Γ (Nat.log 2 (ν * L0) + 6) (3 * n + 4) ^ (4 * L0) *
      (8 * (((3 * n + 4 : ℕ) : ℝ) + 1) ^ 4 * (rw46Λ0 n L0 * C')) ^ 2 *
      (32 * rw46Λ (3 * n + 4) L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1)) ≤ 2 ^ (3 * ν) := by
  have hFle := rw46_hbig_le (ν := ν) (by omega : 1 ≤ n) (by omega) (by omega : 1 ≤ L0) hC'1
  have hF0 : 0 ≤ rw46F L0 n := by
    have := (rwpoly_F L0).1 n; exact this
  have hexp : (4 / (L0 : ℝ) ^ 2) * n + (n : ℝ) / L0 ^ 2 * 2 ≤ ((3 * ν : ℕ) : ℝ) + 6 := by
    have h2nr : (2 : ℝ) * n ≤ (L0 : ℝ) ^ 2 * (ν + 2) := by exact_mod_cast h2n
    have e : (4 / (L0 : ℝ) ^ 2) * n + (n : ℝ) / L0 ^ 2 * 2 = 6 * n / (L0 : ℝ) ^ 2 := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    push_cast; nlinarith
  calc _ ≤ rw46F L0 n * C' ^ 2 := hFle
    _ ≤ rw46F L0 n * (D * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2)) := by gcongr
    _ = rw46F L0 n * (D * 64) * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2) / 64 := by ring
    _ ≤ (2 : ℝ) ^ ((4 / (L0 : ℝ) ^ 2) * n) * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2) / 64 := by gcongr
    _ = (2 : ℝ) ^ ((4 / (L0 : ℝ) ^ 2) * n + (n : ℝ) / L0 ^ 2 * 2) / 64 := by rw [rw46_rpow_add]
    _ ≤ (2 : ℝ) ^ (((3 * ν : ℕ) : ℝ) + 6) / 64 :=
        div_le_div_of_nonneg_right (rw46_rpow_mono hexp) (by norm_num)
    _ = 2 ^ (3 * ν) := by
        rw [rw46_rpow_add, Real.rpow_natCast]
        norm_num

private theorem rw46_total_loss {n L0 : ℕ} {C' C5 D : ℝ} (hL0r : (0 : ℝ) < L0) (hL0r2 : (2 : ℝ) ≤ L0)
    (hC'1 : 1 ≤ C')
    (hG : rw46G L0 C5 n * D ^ 3 ≤ (2 : ℝ) ^ ((24 / (L0 : ℝ)) * n))
    (hC'sq : C' ^ 2 ≤ D * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2)) :
    rw46W n (3 * n + 4) L0 C' C5 ≤ (2 : ℝ) ^ ((30 * n : ℝ) / L0) := by
  have hn0r : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := rw46W_le (n := n) (L0 := L0) (C5 := C5) hC'1
  have hG0 : 0 ≤ rw46G L0 C5 n := (rwpoly_G L0).1 n
  have h6 : C' ^ 6 ≤ D ^ 3 * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2 * 3) := by
    have : C' ^ 6 = (C' ^ 2) ^ 3 := by ring
    have e3 : (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2 * 3) = ((2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2)) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) _ 3]; norm_num
    rw [this, e3, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hC'sq 3
  have hexp : (24 / (L0 : ℝ)) * n + (n : ℝ) / L0 ^ 2 * 2 * 3 ≤ (30 * n : ℝ) / L0 := by
    have h1' : (n : ℝ) / L0 ^ 2 ≤ n / L0 :=
      div_le_div_of_nonneg_left hn0r hL0r (by nlinarith)
    have e : (30 * n : ℝ) / L0 = (24 / (L0 : ℝ)) * n + n / L0 * 6 := by field_simp; ring
    rw [e]; linarith
  calc rw46W n (3 * n + 4) L0 C' C5 ≤ rw46G L0 C5 n * C' ^ 6 := h1
    _ ≤ rw46G L0 C5 n * (D ^ 3 * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2 * 3)) := by gcongr
    _ = rw46G L0 C5 n * D ^ 3 * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2 * 3) := by ring
    _ ≤ (2 : ℝ) ^ ((24 / (L0 : ℝ)) * n) * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2 * 3) := by gcongr
    _ = (2 : ℝ) ^ ((24 / (L0 : ℝ)) * n + (n : ℝ) / L0 ^ 2 * 2 * 3) := by rw [rw46_rpow_add]
    _ ≤ _ := rw46_rpow_mono hexp

private theorem rw46_absorb_loss {n L0 : ℕ} {c W Tc Pc M : ℝ}
    (hc1 : c ≤ 1) (hT0 : 0 ≤ Tc) (hP0 : 0 ≤ Pc) (hM0 : 0 ≤ M)
    (hn0r : (0 : ℝ) ≤ n) (hL0r : (0 : ℝ) < L0)
    (hWle : W ≤ (2 : ℝ) ^ ((30 * n : ℝ) / L0))
    (hcore' : Pc * M ≤ W * Tc ∨
      M * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) ≤ W * Tc ∨
      Pc * M ^ 3 ≤ W * (2 : ℝ) ^ ((5 * n : ℝ) / L0) * Tc ^ 2) :
    c * (Pc * M) ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc ∨
    c * ((2 : ℝ) ^ n * M) ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc ∨
    c * (Pc * M ^ 3) ≤ (2 : ℝ) ^ ((70 * n : ℝ) / L0) * Tc ^ 2 := by
  have hE30 : (2 : ℝ) ^ ((30 * n : ℝ) / L0) ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) :=
    rw46_rpow_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (30 : ℝ) ≤ 34) hn0r) hL0r.le)
  rcases hcore' with hi | hi | hi
  · left
    calc c * (Pc * M) ≤ 1 * (Pc * M) := by gcongr
      _ = Pc * M := one_mul _
      _ ≤ W * Tc := hi
      _ ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc := by gcongr; exact hWle.trans hE30
  · right; left
    have e : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) * (2 : ℝ) ^ ((2 * n : ℝ) / L0) := by
      rw [← rw46_rpow_add, ← Real.rpow_natCast]; congr 1; ring
    have hexp : (30 * n : ℝ) / L0 + (2 * n : ℝ) / L0 ≤ (34 * n : ℝ) / L0 := by
      rw [← add_div, ← add_mul]; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (30 : ℝ) + 2 ≤ 34) hn0r) hL0r.le
    calc c * ((2 : ℝ) ^ n * M) ≤ 1 * ((2 : ℝ) ^ n * M) := by gcongr
      _ = (M * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0)) * (2 : ℝ) ^ ((2 * n : ℝ) / L0) := by rw [e]; ring
      _ ≤ (W * Tc) * (2 : ℝ) ^ ((2 * n : ℝ) / L0) := by gcongr
      _ ≤ ((2 : ℝ) ^ ((30 * n : ℝ) / L0) * Tc) * (2 : ℝ) ^ ((2 * n : ℝ) / L0) := by gcongr
      _ = (2 : ℝ) ^ ((30 * n : ℝ) / L0 + (2 * n : ℝ) / L0) * Tc := by rw [rw46_rpow_add]; ring
      _ ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc := mul_le_mul_of_nonneg_right (rw46_rpow_mono hexp) hT0
  · right; right
    have hexp : (30 * n : ℝ) / L0 + (5 * n : ℝ) / L0 ≤ (70 * n : ℝ) / L0 := by
      rw [← add_div, ← add_mul]; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (30 : ℝ) + 5 ≤ 70) hn0r) hL0r.le
    calc c * (Pc * M ^ 3) ≤ 1 * (Pc * M ^ 3) := by gcongr
      _ = Pc * M ^ 3 := one_mul _
      _ ≤ W * (2 : ℝ) ^ ((5 * n : ℝ) / L0) * Tc ^ 2 := hi
      _ ≤ (2 : ℝ) ^ ((30 * n : ℝ) / L0) * (2 : ℝ) ^ ((5 * n : ℝ) / L0) * Tc ^ 2 := by gcongr
      _ = (2 : ℝ) ^ ((30 * n : ℝ) / L0 + (5 * n : ℝ) / L0) * Tc ^ 2 := by rw [rw46_rpow_add]
      _ ≤ (2 : ℝ) ^ ((70 * n : ℝ) / L0) * Tc ^ 2 :=
          mul_le_mul_of_nonneg_right (rw46_rpow_mono hexp) (by positivity)

/-- **Proposition 4.6**, as a three-way bound. -/
theorem rw46_disj {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (n l : ℕ) (s C : ℝ) (M : ℕ) (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
    0 ≤ s → s ≤ 1 → 1 ≤ C → C ≤ (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2) → l ≤ n →
    (∀ p ∈ P, OSUnitCell n p) → P.Nonempty →
    (∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) →
    RWSemiWellSpaced n l s C P →
    c * ((P.card : ℝ) * M) ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * (P.biUnion Tf).card ∨
    c * ((2 : ℝ) ^ n * M) ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * (P.biUnion Tf).card ∨
    c * ((P.card : ℝ) * (M : ℝ) ^ 3) ≤ (2 : ℝ) ^ ((70 * n : ℝ) / L0) * ((P.biUnion Tf).card : ℝ) ^ 2 := by
  obtain ⟨C5, hC5, hcore⟩ := renWang_prop46_separatedScales hL0
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast (show 0 < L0 by omega)
  have hL0r2 : (2 : ℝ) ≤ L0 := by exact_mod_cast hL0
  obtain ⟨ν0, hν0⟩ := Filter.eventually_atTop.mp (rw_eventually_poly_le_pow (64 * L0) 1)
  set D : ℝ := (16 : ℝ) ^ (4 * L0 + 6) with hD
  have hD0 : 0 ≤ D := by positivity
  have hev := rw46_eventual_losses (ν0 := ν0) (C5 := C5) hL0r hD0
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 / 2 ^ n0, by positivity, by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num), ?_⟩
  intro n l s C M P Tf hs hs1 hC hCn hln hP hne hTf hsp
  set c : ℝ := 1 / 2 ^ n0 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  set Tc : ℝ := ((P.biUnion Tf).card : ℝ) with hTc
  have hT0 : 0 ≤ Tc := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨p0, hp0⟩ := hne
  have hMT : (M : ℝ) ≤ Tc := by
    rw [hTc, ← (hTf p0 hp0).2.1]
    exact_mod_cast card_le_card (subset_biUnion_of_mem Tf hp0)
  have hn0r : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hE1 : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 : ℝ) ^ x := fun x hx => Real.one_le_rpow one_le_two hx
  by_cases hsmall : n < n0
  · right; left
    have hc2 : c * (2 : ℝ) ^ n ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact pow_le_pow_right₀ one_le_two hsmall.le
    calc c * ((2 : ℝ) ^ n * M) = (c * (2 : ℝ) ^ n) * M := by ring
      _ ≤ 1 * M := by gcongr
      _ ≤ 1 * Tc := by rw [one_mul, one_mul]; exact hMT
      _ ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc := by gcongr; exact hE1 _ (by positivity)
  push Not at hsmall
  obtain ⟨⟨hnν, hn7⟩, hF, hG, hA⟩ := hn0 n hsmall
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hPK, hTK⟩ := rw46_cards_le hP hTf
  -- `C² ≤ 2^{2n/L0²}`
  have hCsq : C ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2) := by
    rw [← rw46_rpow_sq]; exact pow_le_pow_left₀ (by linarith) hCn 2
  have hexp1 : (n : ℝ) / L0 ^ 2 * 2 ≤ 1 / L0 * n := by
    have e : (n : ℝ) / L0 ^ 2 * 2 = 1 / L0 * n * (2 / L0) := by field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hL0r]; exact hL0r2)
  by_cases hcase : l * L0 ≤ 8 * n
  · -- case A
    left
    have h := rw46_caseA hln hs hs1 hC hP hTf hsp
    have hloss := rw46_short_scale_loss hL0r hn1 hC hcase hA hCsq hexp1
    calc c * ((P.card : ℝ) * M) ≤ 1 * ((P.card : ℝ) * M) := by gcongr
      _ = (P.card : ℝ) * M := one_mul _
      _ ≤ 64 * (1 + 10800 * n * (16 ^ l * C ^ 2)) * Tc := h
      _ ≤ (2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc := by gcongr
  -- main case
  let ν := min l (n - 7) / (4 * L0)
  let X := ν * (4 * L0)
  obtain ⟨hXl, hXn, hlX, h2n⟩ := rw46_lowered_scale hln hn7 hcase
  change X ≤ l at hXl
  change X + 7 ≤ n at hXn
  change l - X ≤ 4 * L0 + 6 at hlX
  change 2 * n ≤ L0 ^ 2 * (ν + 2) at h2n
  have hL0sq : 0 < L0 ^ 2 := by positivity
  have hνν0 : 2 * ν0 + 2 ≤ ν := by
    have : L0 ^ 2 * (2 * ν0 + 4) ≤ L0 ^ 2 * (ν + 2) := by
      have e : L0 ^ 2 * (2 * ν0 + 4) = 2 * (L0 ^ 2 * (ν0 + 2)) := by ring
      omega
    have := Nat.le_of_mul_le_mul_left this hL0sq
    omega
  have hν1 : 1 ≤ ν := by omega
  have h64 : 64 * L0 * ν ≤ 2 ^ ν := by
    have h := hν0 ν (by omega)
    rw [pow_one] at h
    exact_mod_cast h
  set a := Nat.log 2 (ν * L0) + 6 with ha
  obtain ⟨haν, h14⟩ := rw46_log_bounds hν1 hL0 h64
  -- the lowered spacing condition
  set C' : ℝ := 4 ^ (l - X) * C with hC'
  have hsp' : RWSemiWellSpaced n X s C' P := hsp.lower hXl hln hs (by linarith)
  have hC'1 : 1 ≤ C' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC
  have hCC' : C ≤ C' := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hC'sq : C' ^ 2 ≤ D * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2) := by
    have h4 : (4 : ℝ) ^ (l - X) ≤ 4 ^ (4 * L0 + 6) := pow_le_pow_right₀ (by norm_num) hlX
    have e : ((4 : ℝ) ^ (4 * L0 + 6)) ^ 2 = D := by rw [hD, ← pow_mul, mul_comm, pow_mul]; norm_num
    calc C' ^ 2 = ((4 : ℝ) ^ (l - X)) ^ 2 * C ^ 2 := by rw [hC']; ring
      _ ≤ ((4 : ℝ) ^ (4 * L0 + 6)) ^ 2 * C ^ 2 := by gcongr
      _ ≤ D * (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2 * 2) := by rw [e]; gcongr
  -- item (1)
  have hbig := rw46_incidence_threshold (ν := ν) hn7 hXn hL0 hC'1 h2n hF hC'sq
  set W := rw46W n (3 * n + 4) L0 C' C5 with hW
  have hWle : W ≤ (2 : ℝ) ^ ((30 * n : ℝ) / L0) :=
    rw46_total_loss hL0r hL0r2 hC'1 hG hC'sq
  have hcore' := hcore n ν a (3 * n + 4) s C' M P Tf hν1 (by omega) (by omega) haν h14 hs hs1 hC'1 hP
    ⟨p0, hp0⟩ (fun p hp => ⟨(hTf p hp).1.mono_const hCC', (hTf p hp).2⟩) hsp' hPK hTK hbig
  rw [← hW, ← hTc] at hcore'
  exact rw46_absorb_loss hc1 hT0 hP0 hM0 hn0r hL0r hWle hcore'

/-- **Proposition 4.6 of Ren–Wang**: `|T| ≳_ε δ^{35ε} min(M |P|, M^{3/2} |P|^{1/2}, δ^{-1} M)`. -/
theorem rw_prop_46 {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ c : ℝ, 0 < c ∧
    ∀ (n l : ℕ) (s C : ℝ) (M : ℕ) (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
    0 ≤ s → s ≤ 1 → 1 ≤ C → C ≤ (2 : ℝ) ^ ((n : ℝ) / L0 ^ 2) → l ≤ n →
    (∀ p ∈ P, OSUnitCell n p) → P.Nonempty →
    (∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) →
    RWSemiWellSpaced n l s C P →
    c * (2 : ℝ) ^ (-(35 * n : ℝ) / L0) *
      min (min ((M : ℝ) * P.card) ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ))) ((2 : ℝ) ^ n * M) ≤
      (P.biUnion Tf).card := by
  obtain ⟨c, hc0, hc1, hdisj⟩ := rw46_disj hL0
  refine ⟨c, hc0, ?_⟩
  intro n l s C M P Tf hs hs1 hC hCn hln hP hne hTf hsp
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast (show 0 < L0 by omega)
  set Tc : ℝ := ((P.biUnion Tf).card : ℝ) with hTc
  have hT0 : 0 ≤ Tc := Nat.cast_nonneg _
  set e : ℝ := (2 : ℝ) ^ (-(35 * n : ℝ) / L0) with he
  have he0 : 0 ≤ e := by positivity
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set m := min (min ((M : ℝ) * P.card) ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)))
    ((2 : ℝ) ^ n * M) with hm
  have hm0 : 0 ≤ m := le_min (le_min (by positivity) (by positivity)) (by positivity)
  -- `e · 2^{34n/L0} ≤ 1`
  have he34 : e * (2 : ℝ) ^ ((34 * n : ℝ) / L0) ≤ 1 := by
    rw [he, ← rw46_rpow_add]
    apply Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    rw [neg_div, neg_add_le_iff_le_add, add_zero]
    exact div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hL0r.le
  rcases hdisj n l s C M P Tf hs hs1 hC hCn hln hP hne hTf hsp with h | h | h
  · calc c * e * m ≤ c * e * ((M : ℝ) * P.card) := by
          gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
      _ = e * (c * ((P.card : ℝ) * M)) := by ring
      _ ≤ e * ((2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc) := by gcongr
      _ = (e * (2 : ℝ) ^ ((34 * n : ℝ) / L0)) * Tc := by ring
      _ ≤ 1 * Tc := by gcongr
      _ = Tc := one_mul _
  · calc c * e * m ≤ c * e * ((2 : ℝ) ^ n * M) := by gcongr; exact min_le_right _ _
      _ = e * (c * ((2 : ℝ) ^ n * M)) := by ring
      _ ≤ e * ((2 : ℝ) ^ ((34 * n : ℝ) / L0) * Tc) := by gcongr
      _ = (e * (2 : ℝ) ^ ((34 * n : ℝ) / L0)) * Tc := by ring
      _ ≤ 1 * Tc := by gcongr
      _ = Tc := one_mul _
  · have hm3 : m ≤ (M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hsq : ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (P.card : ℝ) * (M : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hM0, ← Real.rpow_mul_natCast hP0]
      norm_num; ring
    have he2 : e ^ 2 * (2 : ℝ) ^ ((70 * n : ℝ) / L0) = 1 := by
      rw [he, rw46_rpow_sq, ← rw46_rpow_add]
      rw [show -(35 * n : ℝ) / L0 * 2 + (70 * n : ℝ) / L0 = 0 by ring, Real.rpow_zero]
    have hx0 : 0 ≤ c * e * ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)) := by positivity
    have key : (c * e * ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ))) ^ 2 ≤ Tc ^ 2 := by
      calc (c * e * ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ))) ^ 2
          = c * e ^ 2 * (c * ((P.card : ℝ) * (M : ℝ) ^ 3)) := by rw [mul_pow, mul_pow, hsq]; ring
        _ ≤ 1 * e ^ 2 * ((2 : ℝ) ^ ((70 * n : ℝ) / L0) * Tc ^ 2) := by gcongr
        _ = (e ^ 2 * (2 : ℝ) ^ ((70 * n : ℝ) / L0)) * Tc ^ 2 := by ring
        _ = Tc ^ 2 := by rw [he2, one_mul]
    have := (pow_le_pow_iff_left₀ hx0 hT0 (by norm_num : (2 : ℕ) ≠ 0)).mp key
    calc c * e * m ≤ c * e * ((M : ℝ) ^ (3 / 2 : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ ≤ Tc := this

end

end Kolmogorov.PointToSet
