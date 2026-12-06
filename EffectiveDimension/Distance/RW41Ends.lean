/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW47
import EffectiveDimension.Geometry.OSElementaryIncidence
import EffectiveDimension.Geometry.OSThm91BlockEstimates
import EffectiveDimension.Geometry.OSKaufmanAverage

/-!
# Ren–Wang, Theorem 4.1, the two end ranges

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Theorem 4.1 (text l. 1330–1340).

For `δ = 2^{-N}`, a `(δ, t, δ^{-η})`-set `P` of squares in `[0,1)²` and, for each `p ∈ P`, a
`(δ, s, δ^{-η})`-set `T(p)` of `M` tubes through `p`:

* `rw41_low`: if `t ≤ s`, then `|⋃ T(p)| ≥ δ^{-t + ε} M`. This is the elementary bound
  (Orponen–Shmerkin, Corollary 2.14, `os_card_union_ge` with `θ = 1`, after weakening the tube
  exponent from `s` to `t`).
* `rw41_high`: if `t ≥ 2 - s`, then `|⋃ T(p)| ≥ δ^{-1 + ε} M`. `P` is a `(δ, 2 - s, δ^{-η})`-set,
  so it satisfies the spacing hypothesis of Corollary 4.7 (`rw_cor_47`) with `t' = 2 - s`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Theorem 4.1 for `t ≤ s`.** -/
theorem rw41_low {s t : ℝ} (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ))
      (M : ℕ), (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t ((2 : ℝ) ^ (ε / 4 * N)) P →
      (∀ p ∈ P, IsDyadicNonconcentrated N s ((2 : ℝ) ^ (ε / 4 * N)) (Tf p) ∧ (Tf p).card = M ∧
        ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T) →
      (M : ℝ) * (2 : ℝ) ^ ((t - ε) * N) ≤ ((P.biUnion Tf).card : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := os_poly_le_exp 1 15 (κ := ε / 2) (by positivity)
  refine ⟨ε / 4, by positivity, max N₁ 1, fun N hN P Tf M hP hPnc hT => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hpoly := hN₁ N (le_of_max_le_left hN)
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0; simp
  set C : ℝ := (2 : ℝ) ^ (ε / 4 * N) with hC
  have hC1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by positivity)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have h21600 : (21600 : ℝ) * N ≤ (2 : ℝ) ^ (ε / 2 * N) := by
    refine le_trans ?_ hpoly
    rw [pow_one]
    have : (2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5) * (2 : ℝ) ^ 15 = 2 ^ 40 * (2 * N + 5) := by ring
    rw [this]; nlinarith
  have hmain := os_card_union_ge (s := t) (t := t) (θ := 1) (CP := C) (CT := C) (m := M)
    (M := M) hP (fun p hp => (hT p hp).2.2) ht0 (le_trans hts hs1) zero_le_one le_rfl
    (by ring) hC1 hPnc (fun p hp => (hT p hp).1.of_le_exp ht0 hts) hMR
    (fun p hp => by rw [(hT p hp).2.1]) (fun p hp => by rw [(hT p hp).2.1]) hN1
  refine le_trans (le_min ?_ ?_) hmain
  · -- `M |P| / 2`
    have hPc := hPnc.two_rpow_le
    have h2 : 2 * C ≤ (2 : ℝ) ^ (ε * N) := by
      have e : (2 : ℝ) ^ (ε * N) = C * (2 : ℝ) ^ (3 * ε / 4 * N) := by
        rw [hC, ← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [e, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * N) := by nlinarith
      exact this.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
    have e2 : (2 : ℝ) ^ (t * N) = (2 : ℝ) ^ ((t - ε) * N) * (2 : ℝ) ^ (ε * N) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((t - ε) * N) := by positivity
    have : (2 : ℝ) ^ ((t - ε) * N) * (2 * C) ≤ C * P.card := by
      calc (2 : ℝ) ^ ((t - ε) * N) * (2 * C) ≤ (2 : ℝ) ^ ((t - ε) * N) * (2 : ℝ) ^ (ε * N) :=
            mul_le_mul_of_nonneg_left h2 hpos.le
        _ = _ := e2.symm
        _ ≤ _ := hPc
    have h3 : 2 * (2 : ℝ) ^ ((t - ε) * N) ≤ P.card := by
      have hC0 : 0 < C := by linarith
      nlinarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  · -- `M² / (21600 N C (C M δ^t))`
    rw [Real.rpow_one, side_rpow_eq_two_rpow]
    have hpos : (0 : ℝ) < 21600 * N * C * (C * M * (2 : ℝ) ^ (-(t * N))) := by positivity
    rw [le_div_iff₀ hpos]
    have e : (2 : ℝ) ^ ((t - ε) * N) * (C * C * (2 : ℝ) ^ (-(t * N))) =
        (2 : ℝ) ^ (-(ε / 2 * N)) := by
      rw [hC, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; ring
    have h4 : (21600 : ℝ) * N * (2 : ℝ) ^ (-(ε / 2 * N)) ≤ 1 := by
      have h5 : (2 : ℝ) ^ (ε / 2 * N) * (2 : ℝ) ^ (-(ε / 2 * N)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      have h6 : (0 : ℝ) < (2 : ℝ) ^ (-(ε / 2 * N)) := by positivity
      nlinarith
    have : (M : ℝ) * (2 : ℝ) ^ ((t - ε) * N) * (21600 * N * C * (C * M * (2 : ℝ) ^ (-(t * N)))) =
        M ^ 2 * (21600 * N * ((2 : ℝ) ^ ((t - ε) * N) * (C * C * (2 : ℝ) ^ (-(t * N))))) := by
      ring
    rw [this, e]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
    calc (M : ℝ) ^ 2 * (21600 * N * (2 : ℝ) ^ (-(ε / 2 * N))) ≤ (M : ℝ) ^ 2 * 1 := by
          have : (21600 : ℝ) * N * (2 : ℝ) ^ (-(ε / 2 * N)) =
              21600 * (N : ℝ) * (2 : ℝ) ^ (-(ε / 2 * N)) := rfl
          exact mul_le_mul_of_nonneg_left h4 hM2
      _ = _ := by ring

/-- **Theorem 4.1 for `t ≥ 2 - s`.** -/
theorem rw41_high {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 2 - s ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ))
      (M : ℕ), (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t ((2 : ℝ) ^ (η * N)) P →
      (∀ p ∈ P, IsDyadicNonconcentrated N s ((2 : ℝ) ^ (η * N)) (Tf p) ∧ (Tf p).card = M ∧
        ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T) →
      (M : ℝ) * (2 : ℝ) ^ ((1 - ε) * N) ≤ ((P.biUnion Tf).card : ℝ) := by
  set L0 : ℕ := ⌈72 / ε⌉₊ + 2 with hL0def
  have hL0 : 2 ≤ L0 := by omega
  have hL0R : (0 : ℝ) < L0 := by exact_mod_cast (show 0 < L0 by omega)
  have hL0ε : 36 / (L0 : ℝ) ≤ ε / 2 := by
    have h1 : (72 / ε : ℝ) ≤ L0 := by
      have := Nat.le_ceil (72 / ε); rw [hL0def]; push_cast; linarith
    rw [div_le_iff₀ hL0R]
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨c, hc0, hcor⟩ := rw_cor_47 hL0
  set η : ℝ := 1 / (2 * (L0 : ℝ) ^ 2) with hηdef
  have hη : 0 < η := by positivity
  set κ : ℝ := min (ε / 2) η with hκdef
  have hκ : 0 < κ := lt_min (by positivity) hη
  set B : ℕ := ⌈1 / c⌉₊ + 2 with hBdef
  obtain ⟨N₁, hN₁⟩ := os_poly_le_exp 0 B (κ := κ) hκ
  refine ⟨η, hη, N₁, fun N hN P Tf M hP hPnc hT => ?_⟩
  have hpoly := hN₁ N hN
  rw [pow_zero, one_mul] at hpoly
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set C : ℝ := (2 : ℝ) ^ (η * N) with hC
  have hC1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by positivity)
  have hB4 : (4 : ℝ) ≤ (2 : ℝ) ^ B := by
    have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hBc : 1 / c ≤ (2 : ℝ) ^ B := by
    have h1 : (1 / c : ℝ) ≤ B := by
      have := Nat.le_ceil (1 / c); rw [hBdef]; push_cast; linarith
    have h2 : (B : ℝ) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hBκ : (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (κ * N) := by
    have : ((2 : ℕ) : ℝ) ^ B = (2 : ℝ) ^ (B : ℝ) := by norm_num
    simpa using hpoly
  have hκε : (2 : ℝ) ^ (κ * N) ≤ (2 : ℝ) ^ (ε / 2 * N) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hNR)
  have hκη : (2 : ℝ) ^ (κ * N) ≤ (2 : ℝ) ^ (η * N) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hNR)
  have h4C : 4 * C ≤ (2 : ℝ) ^ ((N : ℝ) / L0 ^ 2) := by
    have e : (2 : ℝ) ^ ((N : ℝ) / L0 ^ 2) = (2 : ℝ) ^ (η * N) * (2 : ℝ) ^ (η * N) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hηdef]; field_simp; ring
    rw [e, mul_comm 4 C]
    exact mul_le_mul_of_nonneg_left (hB4.trans (hBκ.trans hκη)) (by positivity)
  have hP2 : IsDyadicNonconcentrated N (2 - s) C P := hPnc.of_le_exp (by linarith) ht
  have hmain := hcor N s (2 - s) C M P Tf hs0 hs1 (by linarith) (by linarith) hC1 h4C hP
    hPnc.1 hT hP2.two_rpow_le (fun r hr Q => (hP2.descendant_le r hr Q).trans ?_)
  · rw [show (s + (2 - s)) * (N : ℝ) / 2 = N by ring] at hmain
    refine le_trans ?_ hmain
    have hMR : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have e : (2 : ℝ) ^ ((1 - ε) * N) * (2 : ℝ) ^ (ε / 2 * N) =
        (2 : ℝ) ^ (-(ε / 2 * N)) * (2 : ℝ) ^ ((N : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    have h36 : (2 : ℝ) ^ (-(ε / 2 * N)) ≤ (2 : ℝ) ^ (-(36 * N : ℝ) / L0) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (36 * N : ℝ) / L0 = 36 / L0 * N := by ring
      rw [neg_div, this]; nlinarith
    have hc1 : 1 ≤ c * (2 : ℝ) ^ (ε / 2 * N) := by
      have := hBc.trans (hBκ.trans hκε)
      rw [div_le_iff₀ hc0] at this; linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - ε) * N) := by positivity
    have key : (2 : ℝ) ^ ((1 - ε) * N) ≤ c * (2 : ℝ) ^ (-(36 * N : ℝ) / L0) * (2 : ℝ) ^ (N : ℝ) := by
      calc (2 : ℝ) ^ ((1 - ε) * N) ≤ (2 : ℝ) ^ ((1 - ε) * N) * (c * (2 : ℝ) ^ (ε / 2 * N)) :=
            le_mul_of_one_le_right hpos.le hc1
        _ = c * ((2 : ℝ) ^ ((1 - ε) * N) * (2 : ℝ) ^ (ε / 2 * N)) := by ring
        _ = c * ((2 : ℝ) ^ (-(ε / 2 * N)) * (2 : ℝ) ^ ((N : ℝ))) := by rw [e]
        _ ≤ c * ((2 : ℝ) ^ (-(36 * N : ℝ) / L0) * (2 : ℝ) ^ ((N : ℝ))) := by gcongr
        _ = _ := by ring
    calc (M : ℝ) * (2 : ℝ) ^ ((1 - ε) * N)
        ≤ M * (c * (2 : ℝ) ^ (-(36 * N : ℝ) / L0) * (2 : ℝ) ^ (N : ℝ)) :=
          mul_le_mul_of_nonneg_left key hMR
      _ = _ := by ring
  · have hC0 : 0 ≤ C := by linarith
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hC0 |>.trans_eq' (by ring)

end

end Kolmogorov.PointToSet
