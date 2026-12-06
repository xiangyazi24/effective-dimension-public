/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp417MultiplicityBins

/-!
# Orponen–Shmerkin 2301.10199, Proposition 4.17 (base case `σ = t/2 − η`)

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Proposition 4.17 (text l. 1226–1242).

`os_prop_417`: for `0 < s ≤ 1`, `0 < t < 2` there is `η > 0` with `Projection(s, t/2 − η, t)` at
every width `ω` (`OSProjection ω`, cell form). As in the paper, regularity enters only through the window counts: if the
high multiplicity part `G_k` of the unit cell had weight `> δ^ε` for every slope `kδ ∈ E`, then
`|π_λ(G_k)| ≲ δ^{1 - t/2 - O(ε)}` for every `λ` within `δ` of `kδ` (`os_bins_card_mul_le`,
`projVol_le_bins`), while `|G_k| ≥ δ^{O(ε)} |F|` for the cells `F` of the unit cell. This contradicts
Bourgain's projection theorem in the form of O'Regan–Shmerkin–Wang, Theorem 1.3 (`robust_projection`),
applied to `F` and the smoothed measure of `E`. The paper states the proposition for `t ∈ (0, 2]` and
any `s > 0`; Theorem 4.7 only uses `t < 2` and `s < min(t, 2 − t) ≤ 1`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory Metric

/-- At dyadic scale δ = 2⁻ⁿ, the factor 2^(xn) equals δ^(-x),
as used in OS Proposition 4.17. -/
theorem two_rpow_mul_natCast_eq (n : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (x * n) = ((2 : ℝ) ^ (-(n : ℝ))) ^ (-x) := by
  rw [← Real.rpow_mul (by norm_num)]; congr 1; ring

/-- Arbitrarily small positive dyadic scales exist, as required in OS Proposition 4.17. -/
theorem exists_two_rpow_neg_lt {x : ℝ} (hx : 0 < x) : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℝ)) < x := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨m, ?_⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; rwa [one_div, inv_pow] at hm

/-! The estimates below are separate lemmas so their elaboration does not share
a single heartbeat budget. -/

private theorem card_lt_of_large_mass {n : ℕ} {δ ε t : ℝ}
    {P G : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hδ : 0 < δ) (hpow : ∀ x : ℝ, (2 : ℝ) ^ (x * n) = δ ^ (-x))
    (hF : OSFrostW n t (δ ^ (-ε)) P w) (hGP : G ⊆ P)
    (hmass : (2 : ℝ) ^ (-(ε * n)) < ∑ p ∈ G, w p) :
    δ ^ (2 * ε - t) < (G.card : ℝ) := by
  have h2 := hF.sum_le_card hGP
  rw [show -(t * (n : ℝ)) = (-t) * n by ring, hpow, neg_neg] at h2
  have h3 : δ ^ (-ε) * δ ^ t = δ ^ (t - ε) := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  rw [h3] at h2
  rw [show -(ε * (n : ℝ)) = (-ε) * n by ring, hpow, neg_neg] at hmass
  have h5 : δ ^ ε < G.card * δ ^ (t - ε) := hmass.trans_le h2
  have h6 : δ ^ (2 * ε - t) * δ ^ (t - ε) = δ ^ ε := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  rw [← h6] at h5
  by_contra h
  have hle : (G.card : ℝ) ≤ δ ^ (2 * ε - t) := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hδ (t - ε)).le
  exact (not_lt_of_ge hmul) h5

private theorem unit_cells_card_le {n : ℕ} {δ ε t : ℝ}
    {P F : Finset (ℤ × ℤ)} (hδ : 0 < δ)
    (hpow : ∀ x : ℝ, (2 : ℝ) ^ (x * n) = δ ^ (-x))
    (hRg : OSRegW n t (δ ^ (-ε)) P) (hFP : F ⊆ P)
    (hunit : ∀ p ∈ F, osAnc 0 n p = (0, 0)) :
    (F.card : ℝ) ≤ δ ^ (-ε - t) := by
  have hsub : F ⊆ osWin n n P (0, 0) n := fun p hp => by
    rw [mem_osWin_self]
    have h := (osAnc_zero_eq_zero_iff n p).1 (hunit p hp)
    refine ⟨hFP hp, ?_, ?_⟩ <;> simp only [sub_zero] <;> rw [abs_le] <;>
      constructor <;> omega
  have h1 := hRg n le_rfl (0, 0) n
  rw [hpow, ← Real.rpow_add hδ] at h1
  refine (by exact_mod_cast card_le_card hsub : (F.card : ℝ) ≤ _).trans
    (h1.trans (le_of_eq ?_))
  congr 1

private theorem unit_cells_bounded {n : ℕ} {δ : ℝ} {F : Finset (ℤ × ℤ)}
    (hδ : 0 < δ) (hδn : δ * 2 ^ n = 1)
    (hunit : ∀ p ∈ F, osAnc 0 n p = (0, 0)) :
    ∀ z ∈ cellUnion2 δ F, |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
  intro z hz
  obtain ⟨p, hp, hzp⟩ := mem_cellUnion2.1 hz
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (osAnc_zero_eq_zero_iff n p).1 (hunit p hp)
  obtain ⟨⟨z1a, z1b⟩, ⟨z2a, z2b⟩⟩ := hzp
  have c1 : (0 : ℝ) ≤ p.1 := by exact_mod_cast h1
  have c2 : (p.1 : ℝ) + 1 ≤ 2 ^ n := by
    exact_mod_cast (show p.1 + 1 ≤ 2 ^ n by omega)
  have c3 : (0 : ℝ) ≤ p.2 := by exact_mod_cast h3
  have c4 : (p.2 : ℝ) + 1 ≤ 2 ^ n := by
    exact_mod_cast (show p.2 + 1 ≤ 2 ^ n by omega)
  have d2 : (p.1 + 1 : ℝ) * δ ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ n * δ := mul_le_mul_of_nonneg_right c2 hδ.le
      _ = 1 := by rw [mul_comm, hδn]
  have d4 : (p.2 + 1 : ℝ) * δ ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ n * δ := mul_le_mul_of_nonneg_right c4 hδ.le
      _ = 1 := by rw [mul_comm, hδn]
  exact ⟨abs_le.2 ⟨by nlinarith [mul_nonneg c1 hδ.le], by linarith⟩,
    abs_le.2 ⟨by nlinarith [mul_nonneg c3 hδ.le], by linarith⟩⟩

private theorem unit_cells_area_le {δ ε t : ℝ} {F : Finset (ℤ × ℤ)}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε2 : ε ≤ (2 - t) / 4)
    (ht2 : t < 2) (hFup : (F.card : ℝ) ≤ δ ^ (-ε - t)) :
    δ ^ 2 * F.card ≤ δ ^ ((2 - t) / 2) := by
  have e : δ ^ 2 = δ ^ (2 : ℝ) := by norm_cast
  calc δ ^ 2 * F.card ≤ δ ^ (2 : ℝ) * δ ^ (-ε - t) := by
        rw [e]
        exact mul_le_mul_of_nonneg_left hFup (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (2 - ε - t) := by rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ δ ^ ((2 - t) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hε2, ht2])

private theorem unit_cells_corner_nonconcentration {n : ℕ} {δ ε t : ℝ}
    {P F : Finset (ℤ × ℤ)} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hRg : OSRegW n t (δ ^ (-ε)) P) (hFP : F ⊆ P)
    (hFlow : δ ^ (2 * ε - t) < (F.card : ℝ)) :
    IsDeltaSetZ2 δ t ((4 : ℝ) ^ t * δ ^ (-(3 * ε))) F := by
  have hpos : (0 : ℝ) < F.card := (Real.rpow_pos_of_pos hδ _).trans hFlow
  have hFne : F.Nonempty := card_pos.1 (by exact_mod_cast hpos)
  refine ⟨hFne, fun x r hr _ => ?_⟩
  have h1 := card_corner_ball_le ht hRg hFP hδ x hr
  have hr0 : 0 < r := hδ.trans_le hr
  have e1 : (4 * r / δ) ^ t = 4 ^ t * r ^ t * δ ^ (-t) := by
    rw [Real.div_rpow (by positivity) hδ.le, Real.mul_rpow (by norm_num) hr0.le,
      Real.rpow_neg hδ.le]; ring
  rw [e1] at h1
  have e2 : δ ^ (-(3 * ε)) * δ ^ (2 * ε - t) = δ ^ (-ε) * δ ^ (-t) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
  calc _ ≤ δ ^ (-ε) * (4 ^ t * r ^ t * δ ^ (-t)) := h1
    _ = 4 ^ t * r ^ t * (δ ^ (-(3 * ε)) * δ ^ (2 * ε - t)) := by rw [e2]; ring
    _ ≤ 4 ^ t * r ^ t * (δ ^ (-(3 * ε)) * F.card) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hFlow.le (Real.rpow_nonneg hδ.le _))
        (by positivity)
    _ = _ := by ring

private theorem scale_absorbs_constant {δ εR u K C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : C ≤ K)
    (hu : u ≤ 3 * εR / 8) (hK : K ≤ δ ^ (-(5 * εR / 8))) :
    C * δ ^ (-u) ≤ δ ^ (-εR) := by
  calc C * δ ^ (-u) ≤ δ ^ (-(5 * εR / 8)) * δ ^ (-u) :=
      mul_le_mul_of_nonneg_right (hC.trans hK) (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (-(5 * εR / 8) - u) := by rw [← Real.rpow_add hδ]; congr 1
    _ ≤ δ ^ (-εR) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hu])

private theorem unit_cells_volume_nonconcentration {δ ε εR t D : ℝ}
    {F : Finset (ℤ × ℤ)} (hδ : 0 < δ) (hδh : δ ≤ 1 / 2)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (hε : 0 < ε) (hεle : ε ≤ εR / 8)
    (hD1 : 1 ≤ D) (hK : 252 * D ≤ δ ^ (-(5 * εR / 8)))
    (hZ2 : IsDeltaSetZ2 δ t ((4 : ℝ) ^ t * δ ^ (-(3 * ε))) F) :
    ∀ x ∈ cellUnion2 δ F, ∀ r : ℝ, δ ≤ r →
      volume (cellUnion2 δ F ∩ ball x r) ≤
        ENNReal.ofReal (δ ^ (-εR) * r ^ t) * volume (cellUnion2 δ F) := by
  have hδ1 : δ ≤ 1 := hδh.trans (by norm_num)
  have hC2 : 1 ≤ (4 : ℝ) ^ t * δ ^ (-(3 * ε)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) ht)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith only [hε]))
  have h4t : (4 : ℝ) ^ t ≤ 16 := by
    calc (4 : ℝ) ^ t ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 16 := by norm_num
  have h4 : 4 * ((4 : ℝ) ^ t * δ ^ (-(3 * ε))) ≤ δ ^ (-εR) := by
    rw [← mul_assoc]
    exact scale_absorbs_constant hδ hδ1 (by linarith only [h4t, hD1])
      (by linarith only [hεle]) hK
  intro x _ r hr
  refine (hZ2.volume_ball_le hδ hδh ht ht2 hC2 x hr).trans ?_
  gcongr
  exact Real.rpow_nonneg (hδ.le.trans hr) t

private theorem slope_cells_bounded {n : ℕ} {δ : ℝ} {E : Finset ℤ}
    (hδ : 0 < δ) (hδn : δ * 2 ^ n = 1)
    (hE : ∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) :
    ∀ k ∈ E, -1 ≤ (k : ℝ) * δ ∧ ((k : ℝ) + 1) * δ ≤ 1 := by
  intro k hk
  obtain ⟨h1, h2⟩ := slope_range_wide (hE k hk)
  have c1 : -(2 : ℝ) ^ n ≤ k := by exact_mod_cast h1
  have c2 : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h2
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right c1 hδ.le,
    mul_le_mul_of_nonneg_right c2 hδ.le]

private theorem smoothed_slopes_frostman {δ ε εR s D : ℝ} {E : Finset ℤ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hε : 0 < ε) (hεle : ε ≤ εR / 8) (hεR : 0 < εR)
    (hD1 : 1 ≤ D) (hK : 252 * D ≤ δ ^ (-(5 * εR / 8)))
    (hEs : IsDeltaSetZ δ s (δ ^ (-ε)) E) :
    ∀ x r : ℝ, 0 < r →
      smoothMeasure δ E (ball x r) ≤ ENNReal.ofReal (δ ^ (-εR) * r ^ s) := by
  have hCge1 : 1 ≤ δ ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith only [hε])
  have hbound : 2 * δ ^ (-ε) ≤ δ ^ (-εR) :=
    scale_absorbs_constant hδ hδ1 (by linarith only [hD1])
      (by linarith only [hεle, hεR]) hK
  intro x r hr
  refine (smoothMeasure_ball_le hδ hδ1 hs hs1 hCge1 hEs x r hr).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr _
  nlinarith only [mul_le_mul_of_nonneg_right hbound hrs.le]

private theorem high_projection_threshold {δ ε εR η ηR t D : ℝ}
    {F : Finset (ℤ × ℤ)} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht2 : t ≤ 2) (hD1 : 1 ≤ D)
    (hK : 252 * D ≤ δ ^ (-(5 * εR / 8)))
    (hgap : 2 * ε + η - ηR ≤ -(5 * εR / 8))
    (hFlow : δ ^ (2 * ε - t) < (F.card : ℝ)) :
    7 * D * (2 : ℝ) ^ t * δ ^ (1 - ε - t / 2 - η) ≤
      δ ^ (-ηR) * √(δ ^ 2 * F.card) := by
  have hsq : δ ^ (1 + ε - t / 2) ≤ √(δ ^ 2 * F.card) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have e : (δ ^ (1 + ε - t / 2)) ^ 2 = δ ^ (2 : ℝ) * δ ^ (2 * ε - t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
      congr 1; push_cast; ring
    rw [e, show δ ^ 2 = δ ^ (2 : ℝ) by norm_cast]
    exact mul_le_mul_of_nonneg_left hFlow.le (Real.rpow_nonneg hδ.le _)
  have h1 : δ ^ (-ηR) * δ ^ (1 + ε - t / 2) =
      δ ^ (2 * ε + η - ηR) * δ ^ (1 - ε - t / 2 - η) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
  have h2 : 252 * D ≤ δ ^ (2 * ε + η - ηR) :=
    hK.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hgap)
  have h3 : 0 < δ ^ (1 - ε - t / 2 - η) := Real.rpow_pos_of_pos hδ _
  have h2t : (2 : ℝ) ^ t ≤ 4 := by
    calc (2 : ℝ) ^ t ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 4 := by norm_num
  have hD0 : 0 ≤ D := le_trans (by norm_num) hD1
  have hconst : 7 * D * (2 : ℝ) ^ t ≤ 252 * D := by
    calc _ ≤ 7 * D * 4 := mul_le_mul_of_nonneg_left h2t (by positivity)
      _ ≤ _ := by linarith only [hD0]
  calc 7 * D * (2 : ℝ) ^ t * δ ^ (1 - ε - t / 2 - η)
      ≤ 252 * D * δ ^ (1 - ε - t / 2 - η) :=
        mul_le_mul_of_nonneg_right hconst h3.le
    _ ≤ δ ^ (2 * ε + η - ηR) * δ ^ (1 - ε - t / 2 - η) :=
      mul_le_mul_of_nonneg_right h2 h3.le
    _ = δ ^ (-ηR) * δ ^ (1 + ε - t / 2) := h1.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hδ.le _)

private theorem large_fraction_card_lt {δ ε εR t : ℝ}
    {F G : Finset (ℤ × ℤ)} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : ε ≤ εR / 8) (hεR : 0 < εR)
    (hFup : (F.card : ℝ) ≤ δ ^ (-ε - t))
    (hGcard : δ ^ (2 * ε - t) < (G.card : ℝ)) :
    δ ^ εR * F.card < (G.card : ℝ) := by
  refine lt_of_le_of_lt ?_ hGcard
  calc δ ^ εR * F.card ≤ δ ^ εR * δ ^ (-ε - t) :=
      mul_le_mul_of_nonneg_left hFup (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (εR - ε - t) := by rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ δ ^ (2 * ε - t) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hε, hεR])

private theorem high_bins_length_le {δ ε t η D c : ℝ} (hδ : 0 < δ)
    (hb : c * δ ^ (-(t / 2 - η)) ≤ D * (δ ^ (-ε) * ((2 : ℝ) ^ t * δ ^ (-t)))) :
    7 * δ * c ≤ 7 * D * (2 : ℝ) ^ t * δ ^ (1 - ε - t / 2 - η) := by
  have hMp : 0 < δ ^ (-(t / 2 - η)) := Real.rpow_pos_of_pos hδ _
  have e : δ ^ (-ε) * δ ^ (-t) =
      δ ^ (-ε - t / 2 - η) * δ ^ (-(t / 2 - η)) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
  have hb' : c * δ ^ (-(t / 2 - η)) ≤
      (D * (2 : ℝ) ^ t * δ ^ (-ε - t / 2 - η)) * δ ^ (-(t / 2 - η)) := by
    calc _ ≤ D * (δ ^ (-ε) * ((2 : ℝ) ^ t * δ ^ (-t))) := hb
      _ = D * (2 : ℝ) ^ t * (δ ^ (-ε) * δ ^ (-t)) := by ring
      _ = _ := by rw [e]; ring
  have hc : c ≤ D * (2 : ℝ) ^ t * δ ^ (-ε - t / 2 - η) :=
    by
      by_contra h
      have hlt : D * (2 : ℝ) ^ t * δ ^ (-ε - t / 2 - η) < c := lt_of_not_ge h
      exact (not_lt_of_ge hb') (mul_lt_mul_of_pos_right hlt hMp)
  have e' : δ * δ ^ (-ε - t / 2 - η) = δ ^ (1 - ε - t / 2 - η) := by
    calc δ * δ ^ (-ε - t / 2 - η) = δ ^ (1 : ℝ) * δ ^ (-ε - t / 2 - η) := by
          rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  calc 7 * δ * c ≤ 7 * δ * (D * (2 : ℝ) ^ t * δ ^ (-ε - t / 2 - η)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 7 * D * (2 : ℝ) ^ t * (δ * δ ^ (-ε - t / 2 - η)) := by ring
    _ = _ := by rw [e']

private theorem high_cells_projection_le {n : ℕ} {δ ε t η ω l y M : ℝ}
    {P G : Finset (ℤ × ℤ)} (hδ : 0 < δ) (hδn : δ * 2 ^ n ≤ 1)
    (hpow : ∀ x : ℝ, (2 : ℝ) ^ (x * n) = δ ^ (-x))
    (hRg : OSRegW n t (δ ^ (-ε)) P)
    (hG : ∀ p ∈ G, p ∈ P ∧ osAnc 0 n p = (0, 0) ∧ M ≤ osMult ω n n n l P p)
    (hM : M = δ ^ (-(t / 2 - η))) (hl : |y - l| ≤ δ) (hy : |y| ≤ 1) :
    projVol δ G y ≤ 7 * ((2 * ⌈ω⌉₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t *
      δ ^ (1 - ε - t / 2 - η) := by
  have hb := os_bins_card_mul_le hRg hG
  have e1 : (2 : ℝ) ^ (t * (n + 1 : ℕ)) = 2 ^ t * δ ^ (-t) := by
    rw [← hpow, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  rw [e1, hM] at hb
  exact (projVol_le_bins hδ hδn (fun p hp => (hG p hp).2.1) hl hy).trans
    (high_bins_length_le hδ hb)

private theorem smoothMeasure_one_le_of_cells {δ : ℝ} {E : Finset ℤ} {B : Set ℝ}
    [IsProbabilityMeasure (smoothMeasure δ E)]
    (hsub : ∀ k ∈ E, lineCell δ k ⊆ B) : (1 : ENNReal) ≤ smoothMeasure δ E B := by
  have hcomp : smoothMeasure δ E Bᶜ = 0 := by
    rw [smoothMeasure_apply]
    have hzero : ∀ k ∈ E, cellUnif δ k Bᶜ = 0 := fun k hk => by
      rw [cellUnif_apply]
      have hempty : Bᶜ ∩ lineCell δ k = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 => h1 (hsub k hk h2)
      rw [hempty, measure_empty, mul_zero]
    rw [sum_eq_zero hzero, mul_zero]
  rw [← measure_univ (μ := smoothMeasure δ E), ← Set.union_compl_self B]
  exact (measure_union_le _ _).trans (by rw [hcomp, add_zero])

private theorem projection_at_dyadic_scale {s t εR ηR ε δ ω : ℝ} {n : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht2 : t < 2)
    (hεR : 0 < εR) (hεη : εR ≤ ηR)
    (hε : 0 < ε) (hεle : ε ≤ εR / 8) (hε2 : ε ≤ (2 - t) / 4)
    (hδdef : δ = (2 : ℝ) ^ (-(n : ℝ))) (hδh : δ ≤ 1 / 2)
    (hK : 252 * ((2 * ⌈ω⌉₊ + 1 : ℕ) : ℝ) ≤ δ ^ (-(5 * εR / 8)))
    (hrob : ∀ (F : Finset (ℤ × ℤ)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∀ z ∈ cellUnion2 δ F, |z.1| ≤ 1 ∧ |z.2| ≤ 1) →
      δ ^ 2 * F.card ≤ δ ^ ((2 - t) / 2) →
      (∀ x ∈ cellUnion2 δ F, ∀ r : ℝ, δ ≤ r →
        volume (cellUnion2 δ F ∩ ball x r) ≤
          ENNReal.ofReal (δ ^ (-εR) * r ^ t) * volume (cellUnion2 δ F)) →
      ν (Set.Icc (-1) 1)ᶜ = 0 →
      (∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (δ ^ (-εR) * r ^ s)) →
      ν (robustBad δ F (δ ^ εR) (δ ^ (-ηR) * √(δ ^ 2 * F.card))) ≤ ENNReal.ofReal (δ ^ εR)) :
    OSProjAt ω s (t / 2 - εR / 8) t ε n := by
  classical
  intro P w E hF hRg hE hEs
  rw [← hδdef] at hEs ⊢
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := hδh.trans (by norm_num)
  have hδn : δ * 2 ^ n = 1 := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; simp
  have hpow : ∀ x : ℝ, (2 : ℝ) ^ (x * n) = δ ^ (-x) := fun x => by
    rw [hδdef]; exact two_rpow_mul_natCast_eq n x
  have hC : (2 : ℝ) ^ (ε * n) = δ ^ (-ε) := hpow ε
  rw [hC] at hF hRg hEs
  have hEne := hEs.1
  by_contra hcon
  push Not at hcon
  let D : ℝ := ((2 * ⌈ω⌉₊ + 1 : ℕ) : ℝ)
  have hD1 : 1 ≤ D := by
    dsimp [D]
    exact_mod_cast Nat.le_add_left 1 _
  let η : ℝ := εR / 8
  let F := P.filter fun p => osAnc 0 n p = (0, 0)
  let M : ℝ := (2 : ℝ) ^ ((t / 2 - η) * n)
  let G : ℤ → Finset (ℤ × ℤ) := fun k =>
    (osHigh ω n n n (k * δ) M P).filter fun p => osAnc 0 n p = (0, 0)
  have hGF : ∀ k, G k ⊆ F := fun k => filter_subset_filter _ (filter_subset _ _)
  have hFP : F ⊆ P := filter_subset _ _
  have hunit : ∀ p ∈ F, osAnc 0 n p = (0, 0) := fun p hp => (mem_filter.mp hp).2
  have hGcard : ∀ k ∈ E, δ ^ (2 * ε - t) < (G k).card := fun k hk =>
    card_lt_of_large_mass hδ hpow hF ((hGF k).trans hFP) (hcon k hk)
  obtain ⟨k₀, hk₀⟩ := hEne
  have hFlow : δ ^ (2 * ε - t) < (F.card : ℝ) :=
    (hGcard k₀ hk₀).trans_le (by exact_mod_cast card_le_card (hGF k₀))
  have hFup := unit_cells_card_le hδ hpow hRg hFP hunit
  have hZ2 := unit_cells_corner_nonconcentration hδ ht.le hRg hFP hFlow
  have hFvol := unit_cells_volume_nonconcentration hδ hδh ht.le ht2.le hε hεle hD1 hK hZ2
  have hEint := slope_cells_bounded hδ hδn hE
  have hprob : IsProbabilityMeasure (smoothMeasure δ E) :=
    isProbabilityMeasure_smoothMeasure hδ hEs.1
  have hνI := smoothMeasure_compl_Icc_one hδ hEint
  have hν := smoothed_slopes_frostman hδ hδ1 hs hs1 hε hεle hεR hD1 hK hEs
  have hbad := @hrob F (smoothMeasure δ E) hprob (unit_cells_bounded hδ hδn hunit)
    (unit_cells_area_le hδ hδ1 hε2 ht2 hFup) hFvol hνI hν
  let bad := robustBad δ F (δ ^ εR) (δ ^ (-ηR) * √(δ ^ 2 * F.card))
  have hgap : 2 * ε + η - ηR ≤ -(5 * εR / 8) := by
    dsimp [η]
    linarith only [hεle, hεη]
  have hT := high_projection_threshold hδ hδ1 ht2.le hD1 hK hgap hFlow
  have hM : M = δ ^ (-(t / 2 - η)) := hpow _
  have hsub : ∀ k ∈ E, lineCell δ k ⊆ bad := fun k hk y hy => by
    refine ⟨G k, hGF k, large_fraction_card_lt hδ hδ1 hεle hεR hFup (hGcard k hk), ?_⟩
    have hGk : ∀ p ∈ G k, p ∈ P ∧ osAnc 0 n p = (0, 0) ∧ M ≤ osMult ω n n n (k * δ) P p :=
      fun p hp => by
        change p ∈ (osHigh ω n n n (k * δ) M P).filter
          (fun q => osAnc 0 n q = (0, 0)) at hp
        rw [mem_filter] at hp
        obtain ⟨hp1, hp2⟩ := hp
        rw [osHigh, mem_filter] at hp1
        exact ⟨hp1.1, hp2, hp1.2⟩
    have hyI := (lineCell_eq_Ico hδ k ▸ hy : y ∈ Set.Ico _ _)
    obtain ⟨hk1, hk2⟩ := hEint k hk
    have hl : |y - k * δ| ≤ δ := by
      rw [abs_le]; constructor <;> nlinarith only [hyI.1, hyI.2, hδ]
    have hl' : |y| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hyI.1, hyI.2, hk1, hk2]
    exact (high_cells_projection_le hδ hδn.le hpow hRg hGk hM hl hl').trans hT
  have hone := @smoothMeasure_one_le_of_cells δ E bad hprob hsub
  have hlt : δ ^ εR < 1 := Real.rpow_lt_one hδ.le (by linarith only [hδh]) hεR
  have hle := hone.trans hbad
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact (not_le_of_gt hlt) hle

/-- **OS Proposition 4.17.** For positive s ≤ 1 and 0 < t < 2, some
positive gain η gives the high-multiplicity projection estimate at
exponent t/2 − η for every fixed neighbourhood width. -/
theorem os_prop_417 {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht2 : t < 2) :
    ∃ η > (0 : ℝ), ∀ ω : ℝ, OSProjection ω s (t / 2 - η) t := by
  obtain ⟨εR, ηR, δR, hεR, hεη, -, hδR, -, hrob⟩ :=
    robust_projection (κ := s) (β := t) (a := (2 - t) / 2) hs hs1 ht ht2.le
      (by linarith only [ht2]) (by linarith only [ht])
  refine ⟨εR / 8, by positivity, fun ω => ?_⟩
  let D : ℝ := ((2 * ⌈ω⌉₊ + 1 : ℕ) : ℝ)
  let ε := min (εR / 8) ((2 - t) / 4)
  have hε : 0 < ε := lt_min (by positivity) (by linarith only [ht2])
  have hεle : ε ≤ εR / 8 := min_le_left _ _
  have hε2 : ε ≤ (2 - t) / 4 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, -, hK⟩ := eventually_le_rpow_neg (252 * D)
    (show 0 < 5 * εR / 8 by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_two_rpow_neg_lt
    (show 0 < min (min δR δ₁) (1 / 2) by positivity)
  refine ⟨ε, hε, m₀, fun n hn => ?_⟩
  let δ : ℝ := (2 : ℝ) ^ (-(n : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδm : δ ≤ (2 : ℝ) ^ (-(m₀ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      simp only [neg_le_neg_iff]; exact_mod_cast hn)
  have hδR' : δ < δR := (hδm.trans_lt hm₀).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₁' : δ < δ₁ := (hδm.trans_lt hm₀).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδh : δ ≤ 1 / 2 := (hδm.trans_lt hm₀).le.trans (min_le_right _ _)
  exact projection_at_dyadic_scale hs hs1 ht ht2 hεR hεη hε hεle hε2 rfl hδh
    (hK δ hδ hδ₁') (hrob δ hδ hδR')

end

end Kolmogorov.PointToSet
