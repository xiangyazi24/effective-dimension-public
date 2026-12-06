/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThm62Unif

/-!
# Orponen–Shmerkin, Proposition 7.5: the one-block estimates

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §7.1 (text l. 1645–1680) and (7.11)–(7.13)
(l. 1700–1716). For a nice configuration `(P, T)` at a single level (every `p ∈ P` carries `M` tubes of
`T` forming a `(δ, s, C_T)`-set):

* bad block: `|T| ≥ M` (trivial);
* `os_one_scale_normal` (normal block, (7.6)/(7.12)): if `P` is a `(δ, s, C_P)`-set then
  `M ≤ 21600 n C_P C_T δ^s |T|` (Corollary 2.14 with `t = s`, `θ = 1`);
* `os_one_scale_good` (good block, (7.7)/(7.13)): if `P` is `(δ, t̄, δ^{-c}, δ^{-c})`-regular for some
  `t̄ ∈ [t, 2]` and the tube families are `(δ, s, δ^{-c})`-sets, then `|T| ≥ M δ^{-s-c}`. The proof is
  the case chase of §7.1: Corollary 2.14 (with `min t 1`) when `M δ^s ≥ δ^{-γ}`, and the
  uniform Theorem 6.2 (`os_thm_62_unif`) otherwise. Here one constant `c` plays the roles
  of both `η` and `ϵ_G`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Normal block ((7.6), (7.12)).** Corollary 2.14 with `t = s`, `θ = 1`. -/
theorem os_one_scale_normal {n : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    {s CP CT : ℝ} {M : ℕ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hCT : 1 ≤ CT)
    (hPnc : IsDyadicNonconcentrated n s CP P) (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s CT (Tf p))
    (hM : 0 < M) (hcard : ∀ p ∈ P, (Tf p).card = M) (hn : 1 ≤ n) :
    (M : ℝ) ≤ 21600 * n * CP * CT * FrostmanDyadic.side n ^ s * ((P.biUnion Tf).card : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h := os_card_union_ge hP hT (s := s) (t := s) (θ := 1) (CP := CP) (CT := CT) (m := M) (M := M)
    hs0 hs1 zero_le_one le_rfl (by ring) hCT hPnc hTnc hMr (fun p hp => by rw [hcard p hp])
    (fun p hp => by rw [hcard p hp]) hn
  rw [Real.rpow_one] at h
  set a := FrostmanDyadic.side n ^ s with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
  have hCP : 0 ≤ CP := hPnc.2.2.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set U : ℝ := ((P.biUnion Tf).card : ℝ) with hU
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have h1 : 1 ≤ CP * a * P.card := one_le_nonconc_mul hPnc
  rcases min_cases ((M : ℝ) * P.card / 2) ((M : ℝ) ^ 2 / (21600 * n * CP * (CT * M * a))) with
    hmin | hmin
  · rw [hmin.1] at h
    have h2 : (2 : ℝ) ≤ 21600 * n * CT := by nlinarith
    calc (M : ℝ) = M * 1 := by ring
      _ ≤ M * (CP * a * P.card) := mul_le_mul_of_nonneg_left h1 hMr.le
      _ = 2 * CP * a * (M * P.card / 2) := by ring
      _ ≤ 2 * CP * a * U := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 21600 * n * CT * CP * a * U := by
          apply mul_le_mul_of_nonneg_right _ hU0
          apply mul_le_mul_of_nonneg_right _ ha0.le
          exact mul_le_mul_of_nonneg_right h2 hCP
      _ = 21600 * n * CP * CT * a * U := by ring
  · rw [hmin.1] at h
    rcases hCP.lt_or_eq with hCP0 | hCP0
    · have hden : 0 < 21600 * n * CP * (CT * M * a) := by
        have : (0 : ℝ) < n := by linarith
        have : (0 : ℝ) < CT := by linarith
        positivity
      rw [div_le_iff₀ hden] at h
      have : (M : ℝ) * M ≤ M * (21600 * n * CP * CT * a * U) := by
        calc (M : ℝ) * M = M ^ 2 := by ring
          _ ≤ U * (21600 * n * CP * (CT * M * a)) := h
          _ = M * (21600 * n * CP * CT * a * U) := by ring
      exact le_of_mul_le_mul_left this hMr
    · -- `C_P = 0` is impossible
      rw [← hCP0] at h1; norm_num at h1

private theorem good_block_growth_bounds {n : ℕ} {c d : ℝ}
    (h₁ : 2 ^ 20 * ((n : ℝ) + 5) ≤ ((2 : ℝ) ^ c) ^ n)
    (h₂ : 2 ^ 20 * ((n : ℝ) + 5) ≤ ((2 : ℝ) ^ d) ^ n) :
    21600 * (n : ℝ) ≤ FrostmanDyadic.side n ^ (-c) ∧
      2 * FrostmanDyadic.side n ^ d ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  constructor
  · rw [side_rpow_neg_eq_pow]
    linarith only [h₁, hn]
  · have h4 : 2 ≤ FrostmanDyadic.side n ^ (-d) := by
      rw [side_rpow_neg_eq_pow]
      linarith only [h₂, hn]
    have hu := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) d
    calc 2 * FrostmanDyadic.side n ^ d
        ≤ FrostmanDyadic.side n ^ (-d) * FrostmanDyadic.side n ^ d :=
          mul_le_mul_of_nonneg_right h4 hu.le
      _ = 1 := by
        rw [mul_comm]
        exact rpow_neg_mul_self (FrostmanDyadic.side_pos n) d

private theorem good_block_half_bound {a u e E q M K U : ℝ}
    (he0 : 0 < e) (hu0 : 0 < u) (hMr : 0 ≤ M) (hq : 0 ≤ q)
    (hE0 : 0 < E) (hK : 0 ≤ K)
    (heE : e * E = 1) (haneg : a * q = 1)
    (hu2 : 2 * u ≤ 1) (hue : u ≤ e ^ 2)
    {w : ℝ} (hw : w ≤ a * u ^ 2) (h1 : 1 ≤ E * w * K)
    (hcor : M * K / 2 ≤ U) :
    M * (q * E) ≤ U := by
  have h2 : e ≤ a * u ^ 2 * K := by
    calc e = e * 1 := (mul_one e).symm
      _ ≤ e * (E * w * K) := mul_le_mul_of_nonneg_left h1 he0.le
      _ = (e * E) * w * K := by ring
      _ = w * K := by rw [heE, one_mul]
      _ ≤ a * u ^ 2 * K := mul_le_mul_of_nonneg_right hw hK
  have h3 : 2 ≤ e * a * K := by
    have hk : 2 * u ^ 2 ≤ (e * a * K) * u ^ 2 := by
      calc 2 * u ^ 2 = u * (2 * u) := by ring
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu2 hu0.le
        _ = u := mul_one u
        _ ≤ e ^ 2 := hue
        _ = e * e := by ring
        _ ≤ e * (a * u ^ 2 * K) := mul_le_mul_of_nonneg_left h2 he0.le
        _ = (e * a * K) * u ^ 2 := by ring
    exact le_of_mul_le_mul_right hk (pow_pos hu0 2)
  calc M * (q * E) = M * (q * E) * 1 := (mul_one _).symm
    _ ≤ M * (q * E) * (e * a * K / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3]) (mul_nonneg hMr (mul_nonneg hq hE0.le))
    _ = (a * q) * (e * E) * (M * K / 2) := by ring
    _ = M * K / 2 := by rw [haneg, heE, one_mul, one_mul]
    _ ≤ U := hcor

private theorem good_block_quadratic_bound {δ s c γ β θ M N U : ℝ}
    (hδ0 : 0 < δ) (hMr : 0 < M) (hN0 : 0 < N)
    (hθ1 : θ ≤ 1) (hβ0 : 0 < β) (hθdef : θ = 1 - β)
    (hγβ : γ * β = 4 * c)
    (hE1 : 1 ≤ δ ^ (-c)) (hEn : N ≤ δ ^ (-c))
    (hRγ : δ ^ (-γ) ≤ M * δ ^ s)
    (hcor : M ^ 2 / (N * δ ^ (-c) * (δ ^ (-c) * M * δ ^ s) ^ θ) ≤ U) :
    M * (δ ^ (-s) * δ ^ (-c)) ≤ U := by
  set E := δ ^ (-c) with hE
  set a := δ ^ s
  set R := M * a with hR
  have hE0 : 0 < E := Real.rpow_pos_of_pos hδ0 _
  have ha0 : 0 < a := Real.rpow_pos_of_pos hδ0 _
  have hR0 : 0 < R := mul_pos hMr ha0
  have haneg : a * δ ^ (-s) = 1 := rpow_neg_mul_self hδ0 s
  have hERθ : (E * M * a) ^ θ ≤ E * R ^ θ := by
    rw [show E * M * a = E * R by rw [hR]; ring, Real.mul_rpow hE0.le hR0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR0.le _)
    calc E ^ θ ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 hθ1
      _ = E := Real.rpow_one E
  have hRsplit : R = R ^ θ * R ^ β := by
    rw [← Real.rpow_add hR0, hθdef, show 1 - β + β = 1 by ring, Real.rpow_one]
  have hRβ : E ^ 4 ≤ R ^ β := by
    have h1 : (δ ^ (-γ)) ^ β ≤ R ^ β :=
      Real.rpow_le_rpow (Real.rpow_nonneg hδ0.le _) hRγ hβ0.le
    have h2 : (δ ^ (-γ)) ^ β = E ^ 4 := by
      rw [← Real.rpow_mul hδ0.le, hE, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
      congr 1; push_cast; linarith only [hγβ]
    exact h2 ▸ h1
  have hRθ0 : 0 < R ^ θ := Real.rpow_pos_of_pos hR0 θ
  have hEMa0 : 0 < E * M * a := mul_pos (mul_pos hE0 hMr) ha0
  have hden : 0 < N * E * (E * M * a) ^ θ :=
    mul_pos (mul_pos hN0 hE0) (Real.rpow_pos_of_pos hEMa0 θ)
  rw [div_le_iff₀ hden] at hcor
  have hq : 0 ≤ δ ^ (-s) := Real.rpow_nonneg hδ0.le _
  have hA : N * E * (E * M * a) ^ θ ≤ E * E * (E * R ^ θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hEn hE0.le) hERθ
      (Real.rpow_nonneg hEMa0.le _) (mul_nonneg hE0.le hE0.le)
  have hB : E * (E * E * (E * R ^ θ)) ≤ R ^ θ * R ^ β := by
    calc E * (E * E * (E * R ^ θ)) = R ^ θ * E ^ 4 := by ring
      _ ≤ R ^ θ * R ^ β := mul_le_mul_of_nonneg_left hRβ hRθ0.le
  have hkey : M * (δ ^ (-s) * E) * (N * E * (E * M * a) ^ θ) ≤ M ^ 2 := by
    calc M * (δ ^ (-s) * E) * (N * E * (E * M * a) ^ θ)
        ≤ M * (δ ^ (-s) * E) * (E * E * (E * R ^ θ)) :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg hMr.le (mul_nonneg hq hE0.le))
      _ = M * δ ^ (-s) * (E * (E * E * (E * R ^ θ))) := by ring
      _ ≤ M * δ ^ (-s) * (R ^ θ * R ^ β) :=
          mul_le_mul_of_nonneg_left hB (mul_nonneg hMr.le hq)
      _ = M * δ ^ (-s) * R := by rw [← hRsplit]
      _ = M ^ 2 * (a * δ ^ (-s)) := by rw [hR]; ring
      _ = M ^ 2 := by rw [haneg, mul_one]
  exact le_of_mul_le_mul_right (hkey.trans hcor) hden

private theorem good_block_sparse_bound {n : ℕ} {s c γ ε M : ℝ}
    (hγc : γ + c ≤ ε)
    (hRγ : M * FrostmanDyadic.side n ^ s ≤ FrostmanDyadic.side n ^ (-γ)) :
    M * FrostmanDyadic.side n ^ (-(s + c)) ≤ FrostmanDyadic.side n ^ (-(2 * s + ε)) := by
  set δ := FrostmanDyadic.side n
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hq : 0 ≤ δ ^ (-s) := Real.rpow_nonneg hδ0.le _
  have hE : 0 ≤ δ ^ (-c) := Real.rpow_nonneg hδ0.le _
  calc M * δ ^ (-(s + c)) = M * (δ ^ (-s) * δ ^ (-c)) := by
        rw [← Real.rpow_add hδ0]; ring_nf
    _ = (M * δ ^ s) * (δ ^ (-s) * δ ^ (-s) * δ ^ (-c)) := by
        calc M * (δ ^ (-s) * δ ^ (-c))
            = M * (δ ^ (-s) * δ ^ (-c)) * (δ ^ s * δ ^ (-s)) := by
              rw [rpow_neg_mul_self hδ0 s, mul_one]
          _ = (M * δ ^ s) * (δ ^ (-s) * δ ^ (-s) * δ ^ (-c)) := by ring
    _ ≤ δ ^ (-γ) * (δ ^ (-s) * δ ^ (-s) * δ ^ (-c)) :=
      mul_le_mul_of_nonneg_right hRγ (mul_nonneg (mul_nonneg hq hq) hE)
    _ = δ ^ (-(2 * s + (γ + c))) := by
      rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; ring_nf
    _ ≤ δ ^ (-(2 * s + ε)) := side_rpow_neg_le n (by linarith only [hγc])

private theorem good_block_dense_bound {n : ℕ} {P : Finset (ℤ × ℤ)}
    {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} {M : ℕ} {s t tb t' c γ β θ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hst' : s < t') (ht't : t' ≤ t) (htb : t ≤ tb)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht'eq : t' = s * θ + (1 - θ))
    (hθdef : θ = 1 - β) (hβ0 : 0 < β) (hγβ : γ * β = 4 * c)
    (hc0 : 0 < c) (hc2 : c ≤ (t - s) / 4)
    (hn : 1 ≤ n) (hEn : 21600 * (n : ℝ) ≤ FrostmanDyadic.side n ^ (-c))
    (hu2 : 2 * FrostmanDyadic.side n ^ ((t - s) / 2) ≤ 1)
    (hP : ∀ p ∈ P, OSUnitCell n p)
    (hPnc : IsDyadicNonconcentrated n tb (FrostmanDyadic.side n ^ (-c)) P)
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s (FrostmanDyadic.side n ^ (-c)) (Tf p))
    (hM : 0 < M) (hcard : ∀ p ∈ P, (Tf p).card = M)
    (hRγ : FrostmanDyadic.side n ^ (-γ) ≤ (M : ℝ) * FrostmanDyadic.side n ^ s) :
    (M : ℝ) * FrostmanDyadic.side n ^ (-(s + c)) ≤ ((P.biUnion Tf).card : ℝ) := by
  set δ := FrostmanDyadic.side n with hδ
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  set E := δ ^ (-c) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (neg_nonpos.mpr hc0.le)
  have hE0 : 0 < E := Real.rpow_pos_of_pos hδ0 _
  set u := δ ^ ((t - s) / 2) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hδ0 _
  set e := δ ^ c with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hδ0 _
  have heE : e * E = 1 := rpow_neg_mul_self hδ0 c
  have hue : u ≤ e ^ 2 := by
    rw [hu, he, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by push_cast; linarith only [hc2])
  set a := δ ^ s with ha
  have haneg : a * δ ^ (-s) = 1 := rpow_neg_mul_self hδ0 s
  have hgoal_eq : δ ^ (-(s + c)) = δ ^ (-s) * E := by
    rw [hE, ← Real.rpow_add hδ0]; ring_nf
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : 0 < 21600 * (n : ℝ) := mul_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn))
  have hPnc' : IsDyadicNonconcentrated n t' E P :=
    hPnc.of_le_exp (hs0.trans hst'.le) (ht't.trans htb)
  have hcor := os_card_union_ge hP hT (s := s) (t := t') (θ := θ) (CP := E) (CT := E) (m := M)
    (M := M) hs0 hs1 hθ0 hθ1 ht'eq hE1 hPnc' hTnc hMr (fun p hp => by rw [hcard p hp])
    (fun p hp => by rw [hcard p hp]) hn
  rw [← hδ, ← ha] at hcor
  rw [hgoal_eq]
  rcases min_cases ((M : ℝ) * P.card / 2) ((M : ℝ) ^ 2 / (21600 * n * E * (E * M * a) ^ θ)) with
    hmin | hmin
  · rw [hmin.1] at hcor
    have hw : δ ^ tb ≤ a * u ^ 2 := by
      calc δ ^ tb ≤ δ ^ t := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 htb
        _ = a * u ^ 2 := by
          rw [ha, hu, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0]; push_cast; ring_nf
    have h1 : 1 ≤ E * δ ^ tb * P.card := one_le_nonconc_mul hPnc
    exact good_block_half_bound he0 hu0 hMr.le (Real.rpow_nonneg hδ0.le _) hE0
      (Nat.cast_nonneg _) heE haneg hu2 hue hw h1 hcor
  · rw [hmin.1] at hcor
    exact good_block_quadratic_bound hδ0 hMr hN0 hθ1 hβ0 hθdef hγβ hE1 hEn hRγ hcor

/-- **Good block ((7.7), (7.13)).** Let `0 < s < 1` and `s < t ≤ 2`. There are `c > 0` and `h₀` such that
at every level `2h`, `h ≥ h₀`, with `δ = 2^{-2h}`: if `P` is a `(δ, t̄, δ^{-c})`-set with
`|P|_{δ^{1/2}} ≤ δ^{-t̄/2-c}` for some `t̄ ∈ [t, 2]`, and every `p ∈ P` carries `M` tubes through `p`
forming a `(δ, s, δ^{-c})`-set, then `M δ^{-s-c} ≤ |⋃_p T(p)|`. -/
theorem os_one_scale_good {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, ∀ tb : ℝ, t ≤ tb → tb ≤ 2 → ∀ h ≥ h₀,
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)) (M : ℕ),
      (∀ p ∈ P, OSUnitCell (2 * h) p) →
      IsDyadicNonconcentrated (2 * h) tb (FrostmanDyadic.side (2 * h) ^ (-c)) P →
      ((P.image (osAnc h (2 * h))).card : ℝ) ≤ FrostmanDyadic.side (2 * h) ^ (-(tb / 2 + c)) →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * h) T ∧ osMeets (2 * h) p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated (2 * h) s (FrostmanDyadic.side (2 * h) ^ (-c)) (Tf p)) →
      0 < M → (∀ p ∈ P, (Tf p).card = M) →
      (M : ℝ) * FrostmanDyadic.side (2 * h) ^ (-(s + c)) ≤ ((P.biUnion Tf).card : ℝ) := by
  obtain ⟨ε0, hε0, m₀, H⟩ := os_thm_62_unif hs0 hs1 hst ht2
  set t' := min t 1 with ht'def
  have ht't : t' ≤ t := min_le_left _ _
  have hst' : s < t' := lt_min hst hs1
  set β := (t' - s) / (1 - s) with hβdef
  have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
  have hβ1 : β ≤ 1 := by
    rw [hβdef, div_le_one (by linarith)]; linarith [min_le_right t 1]
  set θ := 1 - β with hθdef
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have ht'eq : t' = s * θ + (1 - θ) := by
    rw [hθdef, hβdef]; field_simp; ring
  set c := min (ε0 * β / 8) ((t - s) / 4) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by linarith)
  have hc1 : c ≤ ε0 * β / 8 := min_le_left _ _
  have hc2 : c ≤ (t - s) / 4 := min_le_right _ _
  set γ := 4 * c / β with hγdef
  have hγβ : γ * β = 4 * c := by rw [hγdef]; field_simp
  have hγc : γ + c ≤ ε0 := by
    have : γ ≤ ε0 / 2 := by
      rw [hγdef, div_le_iff₀ hβ0]; linarith
    have : c ≤ ε0 / 8 := hc1.trans (by nlinarith)
    linarith
  have hγ0 : 0 ≤ γ := by rw [hγdef]; positivity
  have hcε : c ≤ ε0 := by linarith
  obtain ⟨n₀, hn₀⟩ := exists_linear_le_two_rpow_pow hc0
  obtain ⟨n₁, hn₁⟩ := exists_linear_le_two_rpow_pow (show 0 < (t - s) / 2 by linarith)
  refine ⟨c, hc0, max m₀ (max n₀ n₁) + 1, fun tb htb htb2 h hh P Tf M hP hPnc hPΔ hT hTnc hM hcard => ?_⟩
  have hhm : m₀ ≤ h := by omega
  have hn : 1 ≤ 2 * h := by omega
  obtain ⟨hEn, hu2⟩ := good_block_growth_bounds (c := c) (d := (t - s) / 2)
    (hn₀ (2 * h) (by omega)) (hn₁ (2 * h) (by omega))
  by_cases hRγ : FrostmanDyadic.side (2 * h) ^ (-γ) ≤ (M : ℝ) * FrostmanDyadic.side (2 * h) ^ s
  · exact good_block_dense_bound hs0.le hs1.le hst' ht't htb hθ0 hθ1 ht'eq
      hθdef hβ0 hγβ hc0 hc2 hn hEn hu2 hP hPnc hT hTnc hM hcard hRγ
  · have hEε : FrostmanDyadic.side (2 * h) ^ (-c) ≤ FrostmanDyadic.side (2 * h) ^ (-ε0) :=
      side_rpow_neg_le _ hcε
    have h62 := H tb htb htb2 h hhm P Tf hP (hPnc.mono_const hEε)
      (hPΔ.trans (side_rpow_neg_le (2 * h) (by linarith only [hcε]))) hT
      (fun p hp => (hTnc p hp).mono_const hEε)
    exact (good_block_sparse_bound hγc (le_of_lt (lt_of_not_ge hRγ))).trans h62.le

end

end Kolmogorov.PointToSet
