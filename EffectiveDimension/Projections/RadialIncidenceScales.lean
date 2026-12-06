/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51Induct
import EffectiveDimension.Geometry.OSBranchDict

/-!
# Scale losses in finite radial incidence estimates

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. A finite sequence
of incidence estimates permits positive losses at every step. At a
nontrivial reverse threshold, the current scale is fine enough to
absorb the losses in the point and tube counts.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- A fixed multiplicative loss is absorbed by any strict difference
of dyadic exponents, uniformly at all sufficiently fine scales. -/
theorem eventually_radial_side_power_le (C : ℝ) {u v : ℝ} (h : v < u) :
    ∀ᶠ N : ℕ in Filter.atTop, C * FrostmanDyadic.side N ^ u ≤ FrostmanDyadic.side N ^ v := by
  filter_upwards [rw_eventually_poly_le C (u-v) (sub_pos.mpr h) 0] with N hN
  simp only [pow_zero,mul_one] at hN
  rw [side_rpow_eq_two_rpow,side_rpow_eq_two_rpow]
  refine (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (by norm_num) _)).trans ?_
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  linarith

/-- Choose a sequence of losses backwards from the prescribed output loss.
The common overlap exponent works for every step, including the first. -/
theorem exists_radial_incidence_losses (J : ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (κ : ℕ → ℝ) (γ : ℝ), 0 < γ ∧ γ < 1 / 100 ∧ κ J = ε ∧
      (∀ i, 0 < κ i ∧ κ i ≤ ε ∧ 32 * γ < κ i) ∧
      ∀ i < J, κ i + 32 * γ ≤ ρ * κ (i + 1) := by
  let r := min (ρ / 4) (1 / 4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr₁ : r ≤ 1 := (min_le_right ..).trans (by norm_num)
  have hrρ : 4 * r ≤ ρ := by
    have h : r ≤ ρ / 4 := min_le_left ..
    linarith only [h]
  let κ (i : ℕ) := ε * r ^ (J - i)
  let γ := min 1 (κ 0) / 200
  have hpos (i : ℕ) : 0 < κ i := mul_pos hε (pow_pos hr _)
  have hγ : 0 < γ := div_pos (lt_min one_pos (hpos 0)) (by norm_num)
  have hγ₁ : γ < 1 / 100 := by
    dsimp only [γ]
    linarith only [min_le_left (1:ℝ) (κ 0)]
  have hκγ (i : ℕ) : 32 * γ < κ i := by
    have hi : κ 0 ≤ κ i := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact pow_le_pow_of_le_one hr.le hr₁ (by omega)
    dsimp only [γ]
    linarith only [min_le_right (1:ℝ) (κ 0), hpos 0, hi]
  refine ⟨κ, γ, hγ, hγ₁, by simp [κ], fun i => ⟨hpos i, ?_, hκγ i⟩, ?_⟩
  · exact mul_le_of_le_one_right hε.le (pow_le_one₀ hr.le hr₁)
  · intro i hi
    have hrec : κ i = r * κ (i + 1) := by
      have h : J - i = (J - (i + 1)) + 1 := by omega
      dsimp only [κ]
      rw [h, pow_succ]
      ring
    have h := mul_le_mul_of_nonneg_right hrρ (hpos (i+1)).le
    linarith only [hrec, hκγ i, h, hpos i]

/-- A nontrivial reverse threshold forces `k > κ' N`. -/
theorem radial_scale_gt_of_threshold_lt_one {N k : ℕ} {κ' β : ℝ} (hβ : β ≤ 1)
    (h : FrostmanDyadic.side N ^ (-κ') * FrostmanDyadic.side k ^ β < 1) :
    κ' * N < k := by
  rw [side_rpow_eq_two_rpow, side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)] at h
  have he := ((Real.rpow_lt_one_iff_of_pos (by norm_num : (0:ℝ) < 2)).mp h).resolve_right
    (fun h => (by norm_num : ¬ (2:ℝ) < 1) h.1)
  have hk := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  linarith only [he.2, hk]

/-- Uniform numerical margins at every scale at which the threshold is
below one. The point constant is `C δ⁻η`, the tube constant is `δ⁻κ`,
and the two retained weight cutoffs are `δ⁸ᵞ` and `δ⁹ᵞ`. -/
theorem eventually_radial_incidence_margins {κ κ' ρ γ η β C : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (hη : η ≤ κ) (hκ : κ + 32 * γ ≤ ρ * κ')
    (hgain : 32 * γ < κ') (hβ : β ≤ 1) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ,
      FrostmanDyadic.side N ^ (-κ') * FrostmanDyadic.side k ^ β < 1 →
      2 * (C * FrostmanDyadic.side N ^ (-η)) ≤
        (2 : ℝ) ^ (ρ * k) * FrostmanDyadic.side N ^ (9 * γ) ∧
      2 * FrostmanDyadic.side N ^ (-κ) ≤
        (2 : ℝ) ^ (ρ * k) * (FrostmanDyadic.side N ^ (8 * γ)) ^ (2 : ℕ) ∧
      2 < (FrostmanDyadic.side N ^ (-κ') * FrostmanDyadic.side k ^ β) *
        FrostmanDyadic.side N ^ (8 * γ) * (2 : ℝ) ^ (β * k) := by
  filter_upwards [rw_eventually_poly_le (2*C) γ hγ 0,
    rw_eventually_poly_le 4 γ hγ 0] with N hC h4
  simp only [pow_zero, mul_one] at hC h4
  intro k hH
  have hk := mul_le_mul_of_nonneg_left (radial_scale_gt_of_threshold_lt_one hβ hH).le hρ.le
  have hm := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg N)
  have he := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg N)
  have hg := mul_le_mul_of_nonneg_right hgain.le (Nat.cast_nonneg N)
  have hp := mul_nonneg hγ.le (Nat.cast_nonneg N)
  simp only [side_rpow_eq_two_rpow, sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by norm_num) _)).trans ?_
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    linarith only [hk, hm, he, hp]
  constructor
  · refine (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (2:ℝ) ≤ 4) h4)
      (Real.rpow_nonneg (by norm_num) _)).trans ?_
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    linarith only [hk, hm, hp]
  · refine lt_of_lt_of_le (by norm_num : (2:ℝ) < 4) (h4.trans ?_)
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    linarith only [hg, hp]

private theorem radial_incidence_loss_le {M u V : ℝ} (hM : 1 ≤ M) (hu : 0 < u)
    (hu₁ : u ≤ 1) (hV : V ≤ u^8) (habs : 1200 * M^2 * u ≤ 1) :
    16 * V + u^8 * (18 * (64 / u + 1)) + M * (u^8 + V + M * u^9) ≤ u^6 := by
  have h8 : u^8 ≤ u^7 := pow_le_pow_of_le_one hu.le hu₁ (by decide : 7 ≤ 8)
  have h9 : u^9 ≤ u^7 := pow_le_pow_of_le_one hu.le hu₁ (by decide : 7 ≤ 9)
  have hstrip : u^8 * (18 * (64 / u + 1)) = 1152 * u^7 + 18 * u^8 := by
    field_simp
    ring
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hMM : M ≤ M^2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hcoef : 16 + 1152 + 18 + M * (1 + 1 + M) ≤ 1200 * M^2 := by
    linarith only [hMM, hM]
  rw [hstrip]
  calc
    _ ≤ 16 * u^7 + (1152 * u^7 + 18 * u^7) + M * (u^7 + u^7 + M * u^7) := by
      gcongr <;> exact hV.trans h8
    _ = (16 + 1152 + 18 + M * (1 + 1 + M)) * u^7 := by ring
    _ ≤ 1200 * M^2 * u^7 := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (1200 * M^2 * u) * u^6 := by ring
    _ ≤ u^6 := mul_le_of_le_one_left (by positivity) habs

/-- The two weight-class selections and the geometric overlap together
cost at most `δ^(6γ)` per scale, uniformly in the level `k ≤ N`. -/
theorem eventually_radial_incidence_loss {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 100) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k ≤ N,
      let δ := FrostmanDyadic.side N
      let M := (6 * N + 1 : ℕ)
      16 * (4:ℝ)^k * δ^(6:ℝ) + δ^(8*γ) * (18 * (64 / δ^γ + 1)) +
        (M:ℝ) * (δ^(8*γ) + (4:ℝ)^k * δ^(6:ℝ) + (M:ℝ) * δ^(9*γ)) ≤ δ^(6*γ) := by
  filter_upwards [rw_eventually_poly_le 58800 γ hγ 2,
    Filter.eventually_ge_atTop 1] with N hpoly hN
  intro k hk
  let δ := FrostmanDyadic.side N
  let u := δ^γ
  let M : ℝ := 6*N+1
  have hδ := FrostmanDyadic.side_pos N
  have hδ₁ : δ ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu : 0 < u := Real.rpow_pos_of_pos hδ _
  have hu₁ : u ≤ 1 := Real.rpow_le_one hδ.le hδ₁ hγ.le
  have hcast : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hcast]
  have hM' : M ≤ 7*N := by dsimp [M]; linarith only [hcast]
  have hN' : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hpow : u * (2:ℝ)^(γ*N) = 1 := by
    dsimp only [u, δ]
    rw [side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have habs : 1200 * M^2 * u ≤ 1 := by
    rw [← hpow, mul_comm u]
    apply mul_le_mul_of_nonneg_right _ hu.le
    refine le_trans ?_ hpoly
    have hz := mul_self_le_mul_self (zero_le_one.trans hM) hM'
    nlinarith only [hz]
  have hrpow (j : ℕ) : δ^((j:ℝ)*γ) = u^j := by
    dsimp only [u]
    rw [mul_comm (j:ℝ), Real.rpow_mul_natCast hδ.le]
  have hfour : (4:ℝ)^k * δ^(6:ℝ) ≤ u^8 := by
    rw [← hrpow, show (4:ℝ)^k = (2:ℝ)^(2*(k:ℝ)) by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, show (2:ℝ)^(2:ℝ) = 4 by norm_num]]
    dsimp only [δ]
    rw [side_rpow_eq_two_rpow, side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have hkn : (k:ℝ) ≤ N := by exact_mod_cast hk
    have hsmall := mul_le_mul_of_nonneg_right hγ₁.le hN'
    push_cast
    linarith only [hsmall, hkn, hN']
  change 16 * (4:ℝ)^k * δ^(6:ℝ) + δ^(8*γ) * (18 * (64/u+1)) +
      ((6*N+1:ℕ):ℝ) * (δ^(8*γ) + (4:ℝ)^k * δ^(6:ℝ) + ((6*N+1:ℕ):ℝ) * δ^(9*γ)) ≤ δ^(6*γ)
  push_cast
  rw [show δ^(8*γ) = u^8 by exact hrpow 8, show δ^(9*γ) = u^9 by exact hrpow 9,
    show δ^(6*γ) = u^6 by exact hrpow 6, mul_assoc 16]
  exact radial_incidence_loss_le hM hu hu₁ hfour habs

end

end Kolmogorov.PointToSet
