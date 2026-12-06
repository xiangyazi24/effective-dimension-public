/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp434Push

/-!
# Orponen–Shmerkin 2301.10199, Proposition 4.34: cell-form reduction

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Proposition 4.34
and its proof (text l. 1470–1660), Notation 4.49.

The uniform slope selection gives a scale h with ζ n / 12 ≤ h and
2 h < n. At level 2 h, Proposition 4.40 and Theorem 4.21 retain at
least half of the uniformly selected slopes with large coarse
multiplicity. The parent image and a further uniform refinement
give the branching configuration with exponent σ - 6 ζ₀ / ζ - κ.

The proof separates the scale arithmetic, the density of the parent
image, the slope refinement, and the push forward of the weights.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Monotonicity of the dyadic exponential, used in the scale
and constant estimates in the proof of OS Proposition 4.34. -/
theorem two_rpow_mono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem branch_grid_power {μ : ℝ} {n T m : ℕ}
    (hμ : 0 < μ) (h4T : (4 * T + 2 : ℝ) ≤ (2 : ℝ) ^ (μ * T))
    (hTm : T * m < n + T) :
    (4 * T + 2 : ℝ) ^ m ≤ (2 : ℝ) ^ (μ * n) * (2 : ℝ) ^ (μ * T) := by
  have hTmR : (T : ℝ) * m ≤ n + T := by exact_mod_cast hTm.le
  calc
    (4 * T + 2 : ℝ) ^ m ≤ ((2 : ℝ) ^ (μ * T)) ^ m :=
      pow_le_pow_left₀ (by positivity) h4T m
    _ = (2 : ℝ) ^ (μ * T * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (μ * n + μ * T) := two_rpow_mono (by
      have hh := mul_le_mul_of_nonneg_left hTmR hμ.le
      linarith only [hh])
    _ = _ := Real.rpow_add (by norm_num) _ _

private theorem branch_grid_logarithm {μ ζ : ℝ} {n T m : ℕ}
    (hμ : 0 < μ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hμζ : μ ≤ ζ / 48)
    (hT : 1 ≤ T) (hTm : n ≤ T * m) (hn : 41 * T / ζ ≤ n)
    (hpowm : (4 * T + 2 : ℝ) ^ m ≤
      (2 : ℝ) ^ (μ * n) * (2 : ℝ) ^ (μ * T)) :
    6 * (Real.logb 2 ((2 : ℝ) ^ (μ * n) * 2 ^ T * (4 * T + 2) ^ m) / T) + 24
      ≤ ζ * m := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTmR : (n : ℝ) ≤ T * m := by exact_mod_cast hTm
  have h1 : (2 : ℝ) ^ (μ * n) * 2 ^ T * (4 * T + 2) ^ m ≤
      (2 : ℝ) ^ (2 * μ * n + T + μ * T) := by
    have e : (2 : ℝ) ^ (2 * μ * n + T + μ * T) =
        (2 : ℝ) ^ (μ * n) * 2 ^ T *
          ((2 : ℝ) ^ (μ * n) * (2 : ℝ) ^ (μ * T)) := by
      rw [show 2 * μ * n + T + μ * T =
          μ * n + (T : ℝ) + (μ * n + μ * T) by ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_natCast]
    rw [e]
    exact mul_le_mul_of_nonneg_left hpowm (by positivity)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hlog' : Real.logb 2 ((2 : ℝ) ^ (μ * n) * 2 ^ T *
      (4 * T + 2) ^ m) / T ≤ 2 * μ * m + 1 + μ := by
    rw [div_le_iff₀ hT0]
    have hh := mul_le_mul_of_nonneg_left hTmR hμ.le
    linarith only [hlog, hh]
  have h41 : (41 : ℝ) ≤ ζ * m := by
    have ha := (div_le_iff₀ hζ).mp hn
    have hb := mul_le_mul_of_nonneg_left hTmR hζ.le
    have hc : (T : ℝ) * 41 ≤ (T : ℝ) * (ζ * m) := by
      linarith only [ha, hb]
    exact le_of_mul_le_mul_left hc hT0
  have hμm := mul_le_mul_of_nonneg_right hμζ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith only [hlog', h41, hμm, hμζ, hζ1]

private theorem branch_fine_loss {μ : ℝ} {n T m : ℕ}
    (hμ : 0 < μ) (hTn : T ≤ n)
    (hpowm : (4 * T + 2 : ℝ) ^ m ≤
      (2 : ℝ) ^ (μ * n) * (2 : ℝ) ^ (μ * T)) :
    (2 : ℝ) ^ (μ * n) * (4 * T + 2) ^ m ≤ (2 : ℝ) ^ (3 * μ * n) := by
  have hTnR : (T : ℝ) ≤ n := by exact_mod_cast hTn
  calc
    (2 : ℝ) ^ (μ * n) * (4 * T + 2) ^ m ≤
        (2 : ℝ) ^ (μ * n) * ((2 : ℝ) ^ (μ * n) * (2 : ℝ) ^ (μ * T)) :=
      mul_le_mul_of_nonneg_left hpowm (by positivity)
    _ = (2 : ℝ) ^ (μ * n + μ * n + μ * T) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      ring
    _ ≤ (2 : ℝ) ^ (3 * μ * n) := two_rpow_mono (by
      have hh := mul_le_mul_of_nonneg_left hTnR hμ.le
      linarith only [hh])

private theorem branch_refinement_loss {μ : ℝ} {n T h : ℕ}
    (hhn : h ≤ n)
    (hN : (192 * 2 ^ T : ℝ) * ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (μ * n)) :
    12 * (2 : ℝ) ^ T * (4 * (h : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ (μ * n) := by
  have hhnR : (h : ℝ) ≤ n := by exact_mod_cast hhn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 4 * (h : ℝ) + 2 ≤ 4 * ((n : ℝ) + 1) := by
    linarith only [hhnR]
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
    pow_le_pow_right₀ (by linarith only [hn0]) (by norm_num)
  have hB : (4 * (h : ℝ) + 2) ^ 2 ≤ 16 * ((n : ℝ) + 1) ^ 4 := by
    calc
      (4 * (h : ℝ) + 2) ^ 2 ≤ (4 * ((n : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      _ = 16 * ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ _ := by linarith only [h2]
  calc
    12 * (2 : ℝ) ^ T * (4 * (h : ℝ) + 2) ^ 2 ≤
        12 * (2 : ℝ) ^ T * (16 * ((n : ℝ) + 1) ^ 4) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (192 * 2 ^ T : ℝ) * ((n : ℝ) + 1) ^ 4 := by ring
    _ ≤ _ := hN

private theorem branch_outer_loss {μ κ : ℝ} {n T m h : ℕ}
    (hpoly : 12 * (2 : ℝ) ^ T * (4 * (h : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ (μ * n))
    (hfine : (2 : ℝ) ^ (μ * n) * (4 * T + 2) ^ m ≤ (2 : ℝ) ^ (3 * μ * n))
    (hκ : 4 * μ * n ≤ κ * ((2 * h : ℕ) : ℝ)) :
    6 * ((2 : ℝ) ^ (μ * n) * 2 ^ T * (4 * T + 2) ^ m *
      (2 * (4 * (h : ℝ) + 2) ^ 2)) ≤ (2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ)) := by
  calc
    6 * ((2 : ℝ) ^ (μ * n) * 2 ^ T * (4 * T + 2) ^ m *
        (2 * (4 * (h : ℝ) + 2) ^ 2)) =
        (12 * (2 : ℝ) ^ T * (4 * (h : ℝ) + 2) ^ 2) *
          ((2 : ℝ) ^ (μ * n) * (4 * T + 2) ^ m) := by ring
    _ ≤ (2 : ℝ) ^ (μ * n) * (2 : ℝ) ^ (3 * μ * n) :=
      mul_le_mul hpoly hfine (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (μ * n + 3 * μ * n) :=
      (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := two_rpow_mono (by linarith only [hκ])

private theorem branch_scale_exponents {μ ζ κ : ℝ} {n h : ℕ}
    (hζ : 0 < ζ) (hκ : 0 < κ) (hμζκ : μ ≤ ζ * κ / 200)
    (hn : 18 / (κ * ζ) ≤ n) (hh : ζ * n / 12 ≤ h) :
    ζ * n / 6 ≤ ((2 * h : ℕ) : ℝ) ∧
    4 * μ * n ≤ κ * ((2 * h : ℕ) : ℝ) ∧
    3 ≤ κ * ((2 * h : ℕ) : ℝ) := by
  have ha : ζ * n / 6 ≤ ((2 * h : ℕ) : ℝ) := by
    push_cast
    linarith only [hh]
  have hb := mul_le_mul_of_nonneg_left ha hκ.le
  have hc := mul_le_mul_of_nonneg_right hμζκ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hd := (div_le_iff₀ (mul_pos hκ hζ)).mp hn
  have he : (0 : ℝ) ≤ κ * ζ * n := by positivity
  refine ⟨ha, ?_, ?_⟩
  · linarith only [hb, hc, he]
  · linarith only [hb, hd]

private theorem branch_multiplicity_threshold {σ ζ ζ₀ κ : ℝ} {n a : ℕ}
    (hζ : 0 < ζ) (hζ₀ : 0 ≤ ζ₀) (han : a ≤ n)
    (ha : ζ * n / 6 ≤ (a : ℝ)) (hκa : 3 ≤ κ * a) :
    2 * (2 : ℝ) ^ ((σ - 6 * ζ₀ / ζ - κ) * a) *
      (4 * (2 : ℝ) ^ (σ * ((n - a : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ ((σ - ζ₀) * n) := by
  have hc : 6 * ζ₀ / ζ * (ζ * n / 6) = ζ₀ * n := by
    field_simp [ne_of_gt hζ]
  have hd := mul_le_mul_of_nonneg_left ha (show 0 ≤ 6 * ζ₀ / ζ by positivity)
  calc
    2 * (2 : ℝ) ^ ((σ - 6 * ζ₀ / ζ - κ) * a) *
        (4 * (2 : ℝ) ^ (σ * ((n - a : ℕ) : ℝ))) =
        (2 : ℝ) ^ (3 + (σ - 6 * ζ₀ / ζ - κ) * a + σ * ((n - a : ℕ) : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      norm_num; ring
    _ ≤ _ := two_rpow_mono (by
      rw [Nat.cast_sub han]
      linarith only [hc, hd, hκa])

private theorem branch_mass_threshold {μ κ : ℝ} {n a : ℕ}
    (hμn : 1 ≤ μ * n) (hκa : 4 * μ * n ≤ κ * a) :
    (2 : ℝ) ^ (-(κ * a)) * 2 ≤ (2 : ℝ) ^ (-(3 * μ * n)) := by
  calc
    (2 : ℝ) ^ (-(κ * a)) * 2 = (2 : ℝ) ^ (-(κ * a) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := two_rpow_mono (by linarith only [hμn, hκa])

private theorem branch_scale_gap {n h T : ℕ} (h3 : 3 * h < n + T)
    (hn : 8 * T ≤ n) :
    1 / 4 * (n : ℝ) ≤ ((n - 2 * h : ℕ) : ℝ) := by
  have hh : n ≤ 4 * (n - 2 * h) := by omega
  have hhR : (n : ℝ) ≤ 4 * ((n - 2 * h : ℕ) : ℝ) := by exact_mod_cast hh
  linarith only [hhR]

/-- A half-dense subset of a uniform family has a half-dense parent
image. This is the counting step in OS Proposition 4.34. -/
private theorem branch_parent_density {U G : Finset ℤ} (q : ℤ → ℤ)
    (hUne : U.Nonempty) (hGU : G ⊆ U) {K : ℕ}
    (hK : ∀ R ∈ U.image q, (U.filter (fun k => q k = R)).card = K)
    (hhalf : (U.card : ℝ) ≤ 2 * G.card) :
    ((U.image q).card : ℝ) ≤ 2 * (G.image q).card := by
  classical
  have hK0 : 0 < K := by
    obtain ⟨k, hk⟩ := hUne
    rw [← hK (q k) (mem_image_of_mem _ hk)]
    exact card_pos.2 ⟨k, mem_filter.2 ⟨hk, rfl⟩⟩
  have hUK : U.card = K * (U.image q).card := by
    rw [← card_filter_mem_of_const_fibre hK subset_rfl]
    congr 1
    exact (filter_true_of_mem fun k hk => mem_image_of_mem _ hk).symm
  have hGK : G.card ≤ K * (G.image q).card := by
    rw [card_eq_sum_card_fiberwise (s := G) (f := q) (t := G.image q)
      (fun x hx => mem_image_of_mem _ hx)]
    calc
      ∑ b ∈ G.image q, (G.filter fun a => q a = b).card ≤ ∑ _b ∈ G.image q, K := by
        refine sum_le_sum fun b hb => ?_
        rw [← hK b (image_subset_image hGU hb)]
        exact card_le_card (filter_subset_filter _ hGU)
      _ = K * (G.image q).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h1 : (U.card : ℝ) = K * (U.image q).card := by exact_mod_cast hUK
  have h2 : (G.card : ℝ) ≤ K * (G.image q).card := by exact_mod_cast hGK
  have hK0R : (0 : ℝ) < K := by exact_mod_cast hK0
  have hh : (K : ℝ) * (U.image q).card ≤ K * (2 * (G.image q).card) := by
    linarith only [h1, h2, hhalf]
  exact le_of_mul_le_mul_left hh hK0R

/-- Refinement of the good parent slopes in the last step of OS
Proposition 4.34, retaining both required slope-set estimates. -/
private theorem branch_refine_good_slopes {s ζ C L : ℝ} {n h T m : ℕ}
    {U G : Finset ℤ} (hUne : U.Nonempty) (hGU : G ⊆ U)
    (hhalf : (U.card : ℝ) ≤ 2 * G.card) {K K' : ℕ}
    (hU2 : ∀ R ∈ U.image (· / 2 ^ (n - 2 * h)),
      (U.filter (· / 2 ^ (n - 2 * h) = R)).card = K)
    (hU3 : ∀ R ∈ (U.image (· / 2 ^ (n - 2 * h))).image (· / 2 ^ h),
      ((U.image (· / 2 ^ (n - 2 * h))).filter (· / 2 ^ h = R)).card = K')
    (hU4 : ∀ E' ⊆ U.image (· / 2 ^ (n - 2 * h)), E'.Nonempty →
      ∀ D : ℝ, 0 ≤ D → ((U.image (· / 2 ^ (n - 2 * h))).card : ℝ) ≤ D * E'.card →
      IsDeltaSetZ ((2 : ℝ) ^ (-((2 * h : ℕ) : ℝ))) s
        (6 * (C * 2 ^ T * (4 * T + 2) ^ m * D)) E')
    (hU5 : ∀ R ∈ (U.image (· / 2 ^ (n - 2 * h))).image (· / 2 ^ h),
      IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) (s - ζ) (6 * 2 ^ T)
        (((U.image (· / 2 ^ (n - 2 * h))).filter (· / 2 ^ h = R)).image
          (· - R * 2 ^ h)))
    (houter : 6 * (C * 2 ^ T * (4 * T + 2) ^ m *
      (2 * (4 * (h : ℝ) + 2) ^ 2)) ≤ L)
    (hinner : 6 * (2 : ℝ) ^ T * (2 * (4 * (h : ℝ) + 2) ^ 2) ≤ L) :
    ∃ E' ⊆ G.image (· / 2 ^ (n - 2 * h)),
      IsDeltaSetZ ((2 : ℝ) ^ (-((2 * h : ℕ) : ℝ))) s L E' ∧
      ∀ R ∈ E'.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) (s - ζ) L
        ((E'.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)) := by
  classical
  let q : ℤ → ℤ := (· / 2 ^ (n - 2 * h))
  let A := G.image q
  have hA : A ⊆ U.image q := image_subset_image hGU
  have hGne : G.Nonempty := by
    rw [← card_pos]
    have hpos : (0 : ℝ) < U.card := by exact_mod_cast card_pos.2 hUne
    have hposG : (0 : ℝ) < G.card := by linarith only [hpos, hhalf]
    exact_mod_cast hposG
  have hdense : ((U.image q).card : ℝ) ≤ 2 * A.card :=
    branch_parent_density q hUne hGU hU2 hhalf
  obtain ⟨E', hsub, hne, hcard, hbr⟩ := os_slope_reuniform (s' := s - ζ)
    (C' := 6 * 2 ^ T) (D := 2) (by positivity) (by norm_num)
    hA (hGne.image q) hU3 hU5 hdense
  let B : ℝ := (4 * (h : ℝ) + 2) ^ 2
  have hd : ((U.image q).card : ℝ) ≤ (2 * B) * E'.card := by
    calc
      ((U.image q).card : ℝ) ≤ 2 * A.card := hdense
      _ ≤ 2 * (B * E'.card) := mul_le_mul_of_nonneg_left hcard (by norm_num)
      _ = (2 * B) * E'.card := by ring
  have hdset := hU4 E' (hsub.trans hA) hne (2 * B) (by positivity) hd
  refine ⟨E', hsub, hdset.mono_const (by positivity) houter, ?_⟩
  intro R hR
  exact (hbr R hR).mono_const (by positivity) hinner

/-- Push the weights and good slopes to level 2h, as in Lemma 4.6
and the last step of OS Proposition 4.34. -/
private theorem branch_counter_push {ω s ζ σ t κ μ : ℝ} {n h : ℕ}
    {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} {G E' : Finset ℤ}
    (han : 2 * h ≤ n)
    (hF : OSFrostW n t ((2 : ℝ) ^ (μ * n)) P w)
    (hR : OSRegW n t ((2 : ℝ) ^ (μ * n)) P)
    (hG : ∀ k ∈ G, 0 ≤ k ∧ k < 2 ^ n)
    (hGm : ∀ k ∈ G, (2 : ℝ) ^ (-(3 * μ * n)) <
      2 * osUnitMass n (osHigh (ω + 2) n (2 * h) (2 * h)
        ((k : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (σ * ((2 * h : ℕ) : ℝ))) P) w)
    (hsub : E' ⊆ G.image (· / 2 ^ (n - 2 * h)))
    (hfin : (2 : ℝ) ^ (μ * n) ≤ (2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ)))
    (hmass : (2 : ℝ) ^ (-(κ * ((2 * h : ℕ) : ℝ))) * 2 ≤ (2 : ℝ) ^ (-(3 * μ * n)))
    (hEd : IsDeltaSetZ ((2 : ℝ) ^ (-((2 * h : ℕ) : ℝ))) s
      ((2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ))) E')
    (hbr : ∀ R ∈ E'.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) (s - ζ)
      ((2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ)))
        ((E'.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h))) :
    OSBranchCounter (ω + 3) s ζ σ t κ h
      (osRenP n (2 * h) (2 * h) 0 P) (osRenW t n (2 * h) (2 * h) 0 P w) E' := by
  classical
  refine ⟨(hF.renorm le_rfl han 0).mono_const hfin,
    (hR.renorm le_rfl han 0).mono_const hfin, ?_, hEd, hbr, ?_⟩
  · intro k hk
    obtain ⟨k₀, hk₀, rfl⟩ := mem_image.mp (hsub hk)
    obtain ⟨h0, h1⟩ := hG k₀ hk₀
    have hp : (0 : ℤ) < 2 ^ (n - 2 * h) := by positivity
    refine ⟨Int.ediv_nonneg h0 hp.le, Int.ediv_lt_of_lt_mul hp ?_⟩
    rwa [← pow_add, Nat.add_sub_cancel' han]
  · intro k hk
    obtain ⟨k₀, hk₀, rfl⟩ := mem_image.mp (hsub hk)
    have hpush := osUnitMass_high_push (ω := ω + 2) (P := P) han t hF.1
      (M := (2 : ℝ) ^ (σ * ((2 * h : ℕ) : ℝ)))
      (l := (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))
      (l' := ((k₀ / 2 ^ (n - 2 * h) : ℤ) : ℝ) * (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ)))
      (abs_slope_sub_parent_le han k₀)
    rw [show ω + 2 + 1 = ω + 3 by ring] at hpush
    have hm := hGm k₀ hk₀
    linarith only [hpush, hm, hmass]

/-- **Cell-form branching-counter reduction from OS Proposition 4.34**
(arXiv:2301.10199, proof of Proposition 4.34 and Notation 4.49).

Under the stated projection and fine-scale counter hypotheses, write
`δ = 2^{-n}` and `δ̄ = 2^{-2h}`. The public conclusion gives
`ζ * n / 12 ≤ h` and `2 * h < n`, equivalently
`δ < δ̄ ≤ δ^{ζ/6}`. The proof also obtains `3 * h < n + T` for its
fixed grid parameter `T`, and, using `8 * T ≤ n`,
`n / 4 ≤ n - 2 * h` (in real arithmetic), hence `δ^{3/4} ≤ δ̄`.
These latter bounds are internal, not part of the public conclusion;
in particular the printed lower bound `δ^{2/3} ≤ δ̄` is not exported.

`OSBranchCounter` supplies regular Frostman cell weights and a
`(δ̄, s, δ̄^{-κ})`-set of coarse slope indices. For every occupied
level-`h` slope cell, its translated and rescaled indices form a
`(2^{-h}, s - ζ, 2^{2 * κ * h})`-set. The inner constant is
`δ̄^{-κ} = (δ̄^{1/2})^{-2κ}`, not `(δ̄^{1/2})^{-κ}`.
At width `ω + 3`, the high-multiplicity threshold is
`δ̄^{-(σ - 6 * ζ₀ / ζ - κ)}` and the corresponding unit mass is
strictly greater than `δ̄^κ`, the cell version of (4.35).

The proof uses `os_slope_branch` to choose uniform fine slopes,
`os_prop_434b` to retain good slopes, and `os_slope_reuniform` to
refine their dyadic parent image. The constructed `E'` consists of
level-`2h` indices drawn from the image of those good slopes under
`k ↦ k / 2^(n - 2*h)` (integer division). Their grid representatives
are `δ̄`-separated, but they are not necessarily members of the
original fine-scale slope set as real numbers. This is not an
assertion of an actual `δ̄`-separated subset of the original slopes.
The proof takes `P'` and `w'` to be `osRenP n (2 * h) (2 * h) 0 P`
and `osRenW t n (2 * h) (2 * h) 0 P w`, respectively.
Neither these provenance identities, the parent-image inclusion,
nor the constant-fibre uniformity of the construction are exported
by the existential public type. Thus this is the branching-counter
reduction in the cell model, not the full printed proposition;
recovering the original-slope separated witnesses and the stronger
printed scale and uniformity conclusions requires additional work.

The loss parameters are generalized: `ζ` is the branching loss,
`ζ₀` the initial multiplicity loss, and `κ` the extra coarse loss.
For the paper's loss parameter `α > 0`, taking `ζ = √α`
(when `√α ≤ s`) and `ζ₀ = α` gives exponent `σ - 6√α - κ`;
taking `κ = √α` gives the paper's exponent `σ - 7√α`.
This is a comparison of the loss exponents, not an identification
of all the conclusions with the printed proposition. -/
theorem os_prop_434 {ω s σ t ζ ζ₀ κ : ℝ} (hω : 1 ≤ ω) (hs0 : 0 < s) (hs1 : s ≤ 1) (hζ : 0 < ζ)
    (hζs : ζ ≤ s) (hζ₀ : 0 ≤ ζ₀) (hκ : 0 < κ) (hP : OSProjection (2 * ω + 1) s σ t) :
    ∃ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
      ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (E : Finset ℤ),
      OSFrostW n t ((2 : ℝ) ^ (ε * n)) P w → OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
      (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) → IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
      (∀ k ∈ E, (2 : ℝ) ^ (-(ε * n)) < osUnitMass n
        (osHigh ω n n n (k * (2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ ((σ - ζ₀) * n)) P) w) →
      ∃ h : ℕ, ζ * n / 12 ≤ h ∧ 2 * h < n ∧
        ∃ (P' : Finset (ℤ × ℤ)) (w' : ℤ × ℤ → ℝ) (E' : Finset ℤ),
          OSBranchCounter (ω + 3) s ζ (σ - 6 * ζ₀ / ζ - κ) t κ h P' w' E' := by
  classical
  obtain ⟨ε₁, hε₁, m₁, h434⟩ := os_prop_434b hω hs0.le hs1 hP (η := 1 / 4) (by norm_num)
  let μ : ℝ := min (ε₁ / 16) (min (ζ / 48) (ζ * κ / 200))
  have hμ0 : 0 < μ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hμ1 : μ ≤ ε₁ / 16 := min_le_left _ _
  have hμ2 : μ ≤ ζ / 48 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ ζ * κ / 200 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨NT, hNT⟩ := exists_poly_le_two_rpow 4 hμ0
  let T : ℕ := NT + 1
  have hT : 1 ≤ T := by dsimp [T]; omega
  have h4T : (4 * T + 2 : ℝ) ≤ (2 : ℝ) ^ (μ * T) := by
    have h1 := hNT T (by dsimp [T]; omega)
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h2 : ((T : ℝ) + 1) ≤ ((T : ℝ) + 1) ^ 4 :=
      le_self_pow₀ (by linarith only [hT0]) (by norm_num)
    linarith only [h1, h2]
  obtain ⟨N2, hN2⟩ := exists_poly_le_two_rpow (192 * 2 ^ T) hμ0
  refine ⟨μ, hμ0, max (max m₁ N2) (max (8 * T) (max ⌈41 * T / ζ⌉₊ (max ⌈1 / μ⌉₊
    ⌈18 / (κ * ζ)⌉₊))), fun n hn P w E hF hR hE hEd hcon => ?_⟩
  have hn1 : m₁ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn2 : N2 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn' := le_of_max_le_right hn
  have hn3 : 8 * T ≤ n := le_of_max_le_left hn'
  have hn4 : 41 * T / ζ ≤ n := Nat.ceil_le.1 (le_of_max_le_left (le_of_max_le_right hn'))
  have hn5 : 1 / μ ≤ n :=
    Nat.ceil_le.1 (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hn')))
  have hn6 : 18 / (κ * ζ) ≤ n :=
    Nat.ceil_le.1 (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn')))
  have hμn : 1 ≤ μ * n := by
    have hh := (div_le_iff₀ hμ0).mp hn5
    linarith only [hh]
  have hζ1 : ζ ≤ 1 := hζs.trans hs1
  set m := (n + T - 1) / T with hmdef
  have hm1 := Nat.lt_div_mul_add (a := n + T - 1) (b := T) (by omega)
  have hm2 := Nat.div_mul_le_self (n + T - 1) T
  rw [← hmdef] at hm1 hm2
  have hTm : n ≤ T * m := by rw [mul_comm]; omega
  have hTm' : T * m < n + T := by rw [mul_comm]; omega
  have hTn : T ≤ n := by omega
  have hnT : 2 * T ≤ n := by omega
  let C : ℝ := (2 : ℝ) ^ (μ * n)
  have hC1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by positivity)
  have hpowm := branch_grid_power (n := n) (T := T) (m := m) hμ0 h4T hTm'
  have hm := branch_grid_logarithm hμ0 hζ hζ1 hμ2 hT hTm hn4 hpowm
  have hfine := branch_fine_loss (m := m) hμ0 hTn hpowm
  obtain ⟨h, hζh, h3, h2n, Eu, hEuE, hEune, hEucard, ⟨K, hU2⟩, ⟨K', hU3⟩, hU4, hU5⟩ :=
    os_slope_branch hs0 hs1 hζ hζs hC1 hT hTm hTm' hnT hE hEd hm
  have han : 2 * h ≤ n := h2n.le
  obtain ⟨ha6, h4μ, hκa⟩ := branch_scale_exponents hζ hκ hμ3 hn6 hζh
  have hη := branch_scale_gap h3 hn3
  have hmono : (2 : ℝ) ^ (μ * n) ≤ (2 : ℝ) ^ (3 * μ * n) :=
    two_rpow_mono (by linarith only [hμn])
  have hF' : OSFrostW n t ((2 : ℝ) ^ (3 * μ * n)) P w := hF.mono_const hmono
  have hR' : OSRegW n t ((2 : ℝ) ^ (3 * μ * n)) P := hR.mono_const hmono
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hEud : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (3 * μ * n)) Eu :=
    (hEd.subset_dense hδ (by positivity) hEuE hEune hEucard).mono_const hδ hfine
  let σ' : ℝ := σ - 6 * ζ₀ / ζ - κ
  let M : ℝ := (2 : ℝ) ^ (σ' * ((2 * h : ℕ) : ℝ))
  have hX : 2 * M * (4 * (2 : ℝ) ^ (σ * ((n - 2 * h : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ ((σ - ζ₀) * n) :=
    branch_multiplicity_threshold hζ hζ₀ han ha6 hκa
  have hneg : (2 : ℝ) ^ (-(3 * μ * n)) ≤ (2 : ℝ) ^ (-(μ * n)) :=
    two_rpow_mono (by linarith only [hμn])
  have hcon' : ∀ k ∈ Eu, (2 : ℝ) ^ (-(3 * μ * n)) < osUnitMass n
      (osHigh ω n n n (k * (2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ ((σ - ζ₀) * n)) P) w :=
    fun k hk => lt_of_le_of_lt hneg (hcon k (hEuE hk))
  have hhalf := h434 n hn1 (3 * μ) (by positivity) (by linarith only [hμ1, hε₁])
    P w Eu hF' hR' (fun k hk => hE k (hEuE hk)) hEud (2 * h) han hη _ M hX hcon'
  let Eg := Eu.filter fun k : ℤ => (2 : ℝ) ^ (-(3 * μ * n)) <
    2 * osUnitMass n (osHigh (ω + 2) n (2 * h) (2 * h) ((k : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) M P) w
  have hEgsub : Eg ⊆ Eu := filter_subset _ _
  have hhalf' : (Eu.card : ℝ) ≤ 2 * Eg.card := hhalf
  have hpoly := branch_refinement_loss (T := T) (show h ≤ n by omega) (hN2 n hn2)
  have hfin : (2 : ℝ) ^ (μ * n) ≤ (2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ)) :=
    two_rpow_mono (by linarith only [hμn, h4μ])
  have houter := branch_outer_loss hpoly hfine h4μ
  have hinner : 6 * (2 : ℝ) ^ T * (2 * (4 * (h : ℝ) + 2) ^ 2) ≤
      (2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ)) := by
    calc
      6 * (2 : ℝ) ^ T * (2 * (4 * (h : ℝ) + 2) ^ 2) =
          12 * (2 : ℝ) ^ T * (4 * (h : ℝ) + 2) ^ 2 := by ring
      _ ≤ _ := hpoly.trans hfin
  obtain ⟨E', hsub, hEd', hbr⟩ := branch_refine_good_slopes (C := C)
    hEune hEgsub hhalf' hU2 hU3 hU4 hU5 houter hinner
  have hmass := branch_mass_threshold (a := 2 * h) hμn h4μ
  have hG : ∀ k ∈ Eg, 0 ≤ k ∧ k < 2 ^ n :=
    fun k hk => hE k (hEuE (hEgsub hk))
  have hGm : ∀ k ∈ Eg, (2 : ℝ) ^ (-(3 * μ * n)) <
      2 * osUnitMass n (osHigh (ω + 2) n (2 * h) (2 * h)
        ((k : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) M P) w :=
    fun k hk => (mem_filter.mp hk).2
  exact ⟨h, hζh, h2n, osRenP n (2 * h) (2 * h) 0 P,
    osRenW t n (2 * h) (2 * h) 0 P w, E',
    branch_counter_push (σ := σ') han hF hR hG hGm hsub hfin hmass hEd' hbr⟩

end

end Kolmogorov.PointToSet
