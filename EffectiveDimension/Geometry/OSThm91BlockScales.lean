/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThm91BlockEstimates

/-!
# Orponen–Shmerkin, Theorem 9.1 (= Theorem 1.3), core case

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §9, proof of Theorem 9.1 (text l. 2088–2200).

`os_thm_91_blockScales`: for `0 < s < 1`, `s < t ≤ 2` there are `ε > 0` and an even block length `ℓ` such
that, at every large scale `δ = 2^{-ℓ m}`, a `(δ, t, δ^{-ε})`-set `P` carrying a nice configuration
`(δ, s, δ^{-ε}, M)` with `M ≥ δ^{-s+ε}` has `|T| ≥ δ^{-2s-ε}`.

Proof, as in the paper:
1. Lemma 7.3 (`os_uniform_subset`) on the scales `ℓ i` gives a uniform `P' ⊆ P` losing `(4ℓ+2)^m`,
   which is `≤ δ^{-ε_b/2}` by the choice of `ℓ`.
2. The branching function `f = osLogf ℓ Nf` has increments in `[0, 2]` and `f(i) ≥ t i - ε_b m`
   (`os_logf_lower`), so `os_branch_decomp` (Proposition 8.1) splits `[0, m]` into normal, good and
   bad blocks.
3. Lemma 8.3 (`os91_normal`, `os91_good`) gives the block hypotheses of Proposition 7.5 on the
   coarse scales `ℓ e_j`, with `t' = (3s+t)/4` as the regularity threshold.
4. Proposition 7.5 (`os_prop_75`) and the bookkeeping `s(N - bad) + c·good ≥ sN - sηN + c(t-s)N/8`.

The paper's split of the structured blocks into "normal" and "good" by the threshold `t - ε_G/2` is
replaced by the records decomposition of `os_branch_decomp`, whose good blocks already have slope
`≥ (3s+t)/4`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem side_neg_rpow_eq (N : ℕ) (ε : ℝ) :
    FrostmanDyadic.side N ^ (-ε) = (2 : ℝ) ^ (ε * N) := by
  rw [side_rpow_eq_two_rpow]; congr 1; ring

theorem osE_mono {a b : ℕ} (h : a ≤ b) : osE a ≤ osE b := by
  unfold osE; exact Nat.pow_le_pow_left (by omega) 3

private theorem os91_branch_lower {ℓ m : ℕ} {t εb ε C : ℝ}
    {P' : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hℓ : 0 < ℓ) (hne' : P'.Nonempty)
    (hcell' : ∀ p ∈ P', OSUnitCell (ℓ * m) p)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P')
    (hP'nc : IsDyadicNonconcentrated (ℓ * m) t ((4 * (ℓ : ℝ) + 2) ^ m * C) P')
    (hCeq : C = (2 : ℝ) ^ (ε * (ℓ * m : ℕ)))
    (hℓlog : 4 * (ℓ : ℝ) + 2 ≤ (2 : ℝ) ^ (εb / 2 * ℓ))
    (hε1 : ε ≤ εb / 2) (hℓR : (0 : ℝ) < ℓ) (hmR : (0 : ℝ) ≤ m) :
    ∀ i ≤ m, t * i - εb * m ≤ osLogf ℓ Nf i := by
  have hCpos : 0 < C := by rw [hCeq]; positivity
  intro i hi
  have h := os_logf_lower hℓ hne' hcell' hU hP'nc hi
  have hlog : Real.logb 2 ((4 * (ℓ : ℝ) + 2) ^ m * C) / ℓ ≤ εb * m := by
    have h4 : (0 : ℝ) < 4 * ℓ + 2 := by positivity
    rw [Real.logb_mul (by positivity) (by rw [hCeq]; positivity), Real.logb_pow, hCeq,
      Real.logb_rpow (by norm_num) (by norm_num), div_le_iff₀ hℓR]
    have h5 : Real.logb 2 (4 * (ℓ : ℝ) + 2) ≤ εb / 2 * ℓ := by
      calc Real.logb 2 (4 * (ℓ : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (εb / 2 * ℓ)) :=
            Real.logb_le_logb_of_le one_lt_two h4 hℓlog
        _ = εb / 2 * ℓ := Real.logb_rpow (by norm_num) (by norm_num)
    have h6 : (m : ℝ) * Real.logb 2 (4 * (ℓ : ℝ) + 2) ≤ m * (εb / 2 * ℓ) :=
      mul_le_mul_of_nonneg_left h5 hmR
    rw [Nat.cast_mul]
    have h7 : ε * (ℓ * m) ≤ εb / 2 * (ℓ * m) :=
      mul_le_mul_of_nonneg_right hε1 (by positivity)
    nlinarith
  linarith

private theorem os91_multiplicity_lower {s ε : ℝ} {N M : ℕ} {C : ℝ}
    (hCeq : C = (2 : ℝ) ^ (ε * N))
    (hM : 1 ≤ C * FrostmanDyadic.side N ^ s * M) :
    (2 : ℝ) ^ ((s - ε) * N) ≤ M := by
  rw [hCeq, side_rpow_eq_two_rpow] at hM
  have : (2 : ℝ) ^ ((s - ε) * N) * ((2 : ℝ) ^ (ε * N) * (2 : ℝ) ^ (-(s * N))) = 1 := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have : (s - ε) * N + (ε * N + -(s * N)) = 0 := by ring
    rw [this, Real.rpow_zero]
  nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) ((s - ε) * N)]

private theorem os91_exponent_balance {s t c η κ ε : ℝ} {N nB : ℕ}
    (hs1 : s < 1) (hη : 0 < η) (hηdef : η = c * (t - s) / 32)
    (hκ2 : κ ≤ c * (t - s) / 32)
    (hε3 : ε * ((nB : ℝ) + 2) ≤ c * (t - s) / 32)
    (hNR0 : (0 : ℝ) ≤ N) :
    (2 * s + ε) * N + (κ * N + ε * N * nB) ≤ (s - ε) * N + (N : ℝ) * (s - s * η + c * (t - s) / 8) := by
  have hsη : s * η ≤ η := by nlinarith
  have h1 : κ * N ≤ c * (t - s) / 32 * N := mul_le_mul_of_nonneg_right hκ2 hNR0
  have h2 : ε * ((nB : ℝ) + 2) * N ≤ c * (t - s) / 32 * N := mul_le_mul_of_nonneg_right hε3 hNR0
  have h3 : s * η * N ≤ η * N := mul_le_mul_of_nonneg_right hsη hNR0
  rw [hηdef] at h3
  nlinarith

private theorem os91_good_allowance {ℓ m N n nB a b : ℕ} {c η κ ε τ σ D C : ℝ}
    (hℓR : (0 : ℝ) < ℓ) (hN : N = ℓ * m)
    (hCeq : C = (2 : ℝ) ^ (ε * N))
    (hc : 0 < c) (hηc : η ≤ c / 4) (hκ1 : κ ≤ c * τ / 4)
    (hε2 : ε ≤ c * τ / 4) (htb2 : σ ≤ 2)
    (hab : a < b) (hlen : τ * m ≤ (b : ℝ) - a)
    (hDn : D ^ osE n ≤ D ^ osE nB) (hD1 : 1 ≤ D)
    (hpoly : D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 2 * ℓ) ≤ (2 : ℝ) ^ (κ * N)) :
    D ^ osE n * C * (2 : ℝ) ^ ((ℓ : ℝ) * (σ + η * ((b : ℝ) - a))) ≤
      (2 : ℝ) ^ (c * (((ℓ * b : ℕ) : ℝ) - ((ℓ * a : ℕ) : ℝ))) := by
  set len := (b : ℝ) - a with hlendef
  have hNR : (N : ℝ) = ℓ * m := by rw [hN, Nat.cast_mul]
  have e1 : (2 : ℝ) ^ ((ℓ : ℝ) * (σ + η * len)) =
      (2 : ℝ) ^ ((ℓ : ℝ) * σ) * (2 : ℝ) ^ ((ℓ : ℝ) * η * len) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have e2 : (2 : ℝ) ^ ((ℓ : ℝ) * σ) ≤ (2 : ℝ) ^ (ℓ * nB + 2 * ℓ) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    have : (ℓ : ℝ) * σ ≤ ℓ * 2 := mul_le_mul_of_nonneg_left htb2 hℓR.le
    have : (0 : ℝ) ≤ ℓ * nB := by positivity
    linarith
  rw [e1, hCeq]
  have hP2 : D ^ osE n * (2 : ℝ) ^ ((ℓ : ℝ) * σ) ≤ (2 : ℝ) ^ (κ * N) :=
    (mul_le_mul hDn e2 (by positivity) (by positivity)).trans hpoly
  have hlen' : τ * m ≤ len := hlen
  have hx1 : κ * N ≤ c / 4 * (ℓ * len) := by
    rw [hNR]
    have : c * τ / 4 * (ℓ * m) ≤ c / 4 * (ℓ * len) := by
      have := mul_le_mul_of_nonneg_left hlen' (show (0 : ℝ) ≤ c / 4 * ℓ by positivity)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hκ1 (show (0 : ℝ) ≤ ℓ * m by positivity)]
  have hx2 : ε * N ≤ c / 4 * (ℓ * len) := by
    rw [hNR]
    have : c * τ / 4 * (ℓ * m) ≤ c / 4 * (ℓ * len) := by
      have := mul_le_mul_of_nonneg_left hlen' (show (0 : ℝ) ≤ c / 4 * ℓ by positivity)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hε2 (show (0 : ℝ) ≤ ℓ * m by positivity)]
  have hlen0 : 0 ≤ len := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have hx3 : (ℓ : ℝ) * η * len ≤ c / 4 * (ℓ * len) := by
    have := mul_le_mul_of_nonneg_right hηc (show (0 : ℝ) ≤ ℓ * len by positivity)
    nlinarith
  calc D ^ osE n * (2 : ℝ) ^ (ε * N) *
        ((2 : ℝ) ^ ((ℓ : ℝ) * σ) * (2 : ℝ) ^ ((ℓ : ℝ) * η * len))
      = (D ^ osE n * (2 : ℝ) ^ ((ℓ : ℝ) * σ)) *
          ((2 : ℝ) ^ (ε * N) * (2 : ℝ) ^ ((ℓ : ℝ) * η * len)) := by ring
    _ ≤ (2 : ℝ) ^ (κ * N) * ((2 : ℝ) ^ (ε * N) * (2 : ℝ) ^ ((ℓ : ℝ) * η * len)) :=
        mul_le_mul_of_nonneg_right hP2 (by positivity)
    _ = (2 : ℝ) ^ (κ * N + ε * N + ℓ * η * len) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    _ ≤ (2 : ℝ) ^ (c * (((ℓ * b : ℕ) : ℝ) - ((ℓ * a : ℕ) : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        have : (ℓ : ℝ) * b - ℓ * a = ℓ * len := by rw [hlendef]; ring
        rw [this]
        have hnonneg : 0 ≤ c * ((ℓ : ℝ) * len) := mul_nonneg hc.le (mul_nonneg hℓR.le hlen0)
        linarith only [hx1, hx2, hx3, hnonneg]

/-- **Theorem 9.1, core case** (scales `δ = 2^{-ℓ m}`, constant multiplicity `M`). -/
theorem os_thm_91_blockScales {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (P T : Finset (ℤ × ℤ)) (M : ℕ),
      P.Nonempty → (∀ p ∈ P, OSUnitCell (ℓ * m) p) →
      IsDyadicNonconcentrated (ℓ * m) t (FrostmanDyadic.side (ℓ * m) ^ (-ε)) P →
      OSNice (ℓ * m) s (FrostmanDyadic.side (ℓ * m) ^ (-ε)) M P T →
      1 ≤ FrostmanDyadic.side (ℓ * m) ^ (-ε) * FrostmanDyadic.side (ℓ * m) ^ s * M →
      FrostmanDyadic.side (ℓ * m) ^ (-(2 * s + ε)) ≤ T.card := by
  have hts : 0 < t - s := sub_pos.mpr hst
  set t' := (3 * s + t) / 4 with ht'
  have hst' : s < t' := by rw [ht']; linarith only [hs1, hst, ht2]
  have ht'2 : t' ≤ 2 := by rw [ht']; linarith only [hs1, hst, ht2]
  obtain ⟨c, hc, h₀, hP75⟩ := os_prop_75 hs0 hs1 hst' ht'2
  set η := c * (t - s) / 32 with hηdef
  have hη : 0 < η := by positivity
  have hηc : η ≤ c / 4 := by
    rw [hηdef]
    have hh := mul_le_mul_of_nonneg_left (show t - s ≤ 8 by linarith only [ht2, hs0]) hc.le
    linarith only [hh]
  obtain ⟨εb, hεb, τ, hτ, nB, mb, hdec⟩ := os_branch_decomp hs0.le hst ht2 hη
  set ε := min (εb / 2) (min (c * τ / 4) (c * (t - s) / (32 * ((nB : ℝ) + 2)))) with hεdef
  have hε : 0 < ε := by
    rw [hεdef]; refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ εb / 2 := min_le_left _ _
  have hε2 : ε ≤ c * τ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε * ((nB : ℝ) + 2) ≤ c * (t - s) / 32 := by
    have h : ε ≤ c * (t - s) / (32 * ((nB : ℝ) + 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  -- the block length `ℓ`
  obtain ⟨n₁, hn₁⟩ := exists_linear_le_two_rpow_pow (show 0 < εb / 2 by positivity)
  set ℓ := 2 * (n₁ + 1) with hℓdef
  have hℓ : 0 < ℓ := by omega
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓlog : 4 * (ℓ : ℝ) + 2 ≤ (2 : ℝ) ^ (εb / 2 * ℓ) := by
    have h := hn₁ ℓ (by omega)
    have eℓ : ((2 : ℝ) ^ (εb / 2)) ^ ℓ = (2 : ℝ) ^ (εb / 2 * ℓ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [eℓ] at h
    have : (0 : ℝ) ≤ ℓ := hℓR.le
    nlinarith only [h, hℓR]
  -- polynomial losses
  set κ := min (c * τ / 4) (c * (t - s) / 32) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := os_poly_le_exp (osE nB) (ℓ * nB + 2 * ℓ) hκ
  refine ⟨ε, hε, ℓ, hℓ, max mb (max ⌈(h₀ : ℝ) / τ⌉₊ N₀), fun m hm P T M hne hcell hPnc hNice hM =>
    ?_⟩
  have hmb : mb ≤ m := le_of_max_le_left hm
  have hmh : (h₀ : ℝ) ≤ τ * m := by
    have h1 : (h₀ : ℝ) / τ ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left (le_of_max_le_right hm))
    rw [div_le_iff₀ hτ] at h1; linarith only [h1]
  set N := ℓ * m with hNdef
  have hNN₀ : N₀ ≤ N := by
    have := le_of_max_le_right (le_of_max_le_right hm)
    calc N₀ ≤ m := this
      _ ≤ ℓ * m := Nat.le_mul_of_pos_left m hℓ
  have hNR : (N : ℝ) = ℓ * m := by rw [hNdef]; push_cast; ring
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set C := FrostmanDyadic.side N ^ (-ε) with hCdef
  have hCeq : C = (2 : ℝ) ^ (ε * N) := side_neg_rpow_eq N ε
  have hC1 : 1 ≤ C := by
    rw [hCeq]; exact Real.one_le_rpow (by norm_num) (by positivity)
  -- Step 1: uniformisation on the scales `ℓ i`
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  obtain ⟨P', hP'P, hne', Nf, hU, hcard⟩ := os_uniform_subset (k := (ℓ * ·)) (n := m) hk rfl hne
  have hprod : (∏ i ∈ range m, (4 * ((ℓ * (i + 1) - ℓ * i : ℕ) : ℝ) + 2)) =
      (4 * (ℓ : ℝ) + 2) ^ m := by
    rw [← card_range m, ← prod_const]
    refine prod_congr (by rw [card_range]) fun i _ => ?_
    congr 2
    rw [Nat.mul_succ]; congr 1; omega
  rw [hprod] at hcard
  have hP'nc := hPnc.of_subset hP'P hne' hcard
  have hcell' : ∀ p ∈ P', OSUnitCell N p := fun p hp => hcell p (hP'P hp)
  -- Step 2: the branching function
  have hlow := os91_branch_lower hℓ hne' hcell' hU hP'nc hCeq hℓlog hε1 hℓR hmR
  have hinc : ∀ i < m, 0 ≤ osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i ∧
      osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i ≤ 2 := fun i hi => osLogf_inc hℓ hne' hU hi
  have hlip : ∀ i < m, |osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i| ≤ 2 := fun i hi => by
    obtain ⟨h1, h2⟩ := hinc i hi; rw [abs_le]; constructor <;> linarith only [h1, h2]
  -- Step 3: the block decomposition (Proposition 8.1)
  obtain ⟨n, e, ty, hn, he0, hen, hstep, hgood, hnormal, hbad, hgoodsum⟩ :=
    hdec m hmb (osLogf ℓ Nf) (osLogf_zero ℓ Nf) hinc hlow
  have hem : ∀ j ≤ n, e j ≤ m := fun j hj => hen ▸ os_seq_mono hstep j n hj le_rfl
  -- Step 4: the coarse data
  set k' : ℕ → ℕ := fun j => ℓ * e (min j n) with hk'def
  set Nf' : ℕ → ℕ := fun j => ∏ r ∈ Ico (e (min j n)) (e (min (j + 1) n)), Nf r with hNf'def
  set tb : ℕ → ℝ := fun j => (osLogf ℓ Nf (e (j + 1)) - osLogf ℓ Nf (e j)) /
    ((e (j + 1) : ℝ) - e j) with htbdef
  set CB : ℕ → ℝ := fun j => if j < n ∧ ty j = .good then
    (2 : ℝ) ^ ((ℓ : ℝ) * (tb j + η * ((e (j + 1) : ℝ) - e j))) else (2 : ℝ) ^ ((ℓ : ℝ) * s)
    with hCBdef
  set K := 2 * N + 4 with hKdef
  set D : ℝ := 2 ^ 25 * ((K : ℝ) + 1) with hDdef
  have hD1 : 1 ≤ D := by rw [hDdef]; have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K; nlinarith only [hK0]
  have hDK : (K : ℝ) + 1 = 2 * (N : ℝ) + 5 := by rw [hKdef]; push_cast; ring
  have hpoly := hN₀ N hNN₀
  rw [← hDK, ← hDdef] at hpoly
  have hκ1 : κ ≤ c * τ / 4 := min_le_left _ _
  have hκ2 : κ ≤ c * (t - s) / 32 := min_le_right _ _
  have hDn : D ^ osE n ≤ D ^ osE nB := pow_le_pow_right₀ hD1 (osE_mono hn)
  have hk'mono : Monotone k' := os_coarse_mono hstep
  have hk'0 : k' 0 = 0 := by simp [hk'def, he0]
  have hk'n : k' n = N := by simp [hk'def, hen, hNdef]
  have hU' : OSUniformOn k' Nf' 0 n N P' := os_uniform_coarse hU hstep hen
  have hCB1 : ∀ j, 1 ≤ CB j := by
    intro j
    simp only [hCBdef]
    split_ifs with hg
    · obtain ⟨hj, hg⟩ := hg
      obtain ⟨-, hslope, -⟩ := hgood j hj hg
      have hpos : (0 : ℝ) < (e (j + 1) : ℝ) - e j := by
        exact sub_pos.mpr (by exact_mod_cast hstep j hj)
      have htb : 0 ≤ tb j := by
        simp only [htbdef]
        rw [le_div_iff₀ hpos, zero_mul]
        exact (mul_nonneg (show 0 ≤ (3 * s + t) / 4 by linarith only [hs0, hst]) hpos.le).trans hslope
      exact Real.one_le_rpow (by norm_num) (by positivity)
    · exact Real.one_le_rpow (by norm_num) (by positivity)
  have hsl : ∀ j < n, (0 : ℝ) < (e (j + 1) : ℝ) - e j := fun j hj => by
    exact sub_pos.mpr (by exact_mod_cast hstep j hj)
  have hNR0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- Step 5: the block hypotheses of Proposition 7.5
  have hblocks : ∀ j < n, OSBlockHyp k' N s t' c h₀ ty tb CB (D ^ osE n * C) P' j := by
    intro j hj
    have h1 : min j n = j := min_eq_left hj.le
    have h2 : min (j + 1) n = j + 1 := min_eq_left hj
    have hk'j : k' j = ℓ * e j := by simp only [hk'def, h1]
    have hk'j1 : k' (j + 1) = ℓ * e (j + 1) := by simp only [hk'def, h2]
    have hbm := hem (j + 1) hj
    have hlenR : (((e (j + 1) - e j : ℕ)) : ℝ) = (e (j + 1) : ℝ) - e j := by
      rw [Nat.cast_sub (hstep j hj).le]
    cases hty : ty j with
    | normal =>
      have hCBj : CB j = (2 : ℝ) ^ ((ℓ : ℝ) * s) := by simp [hCBdef, hty]
      simp only [OSBlockHyp, hty, hk'j, hk'j1, hCBj]
      exact os91_normal hℓ hne' hU (hstep j hj) hbm hs0.le (hnormal j hj hty)
    | bad => simp only [OSBlockHyp, hty]
    | good =>
      obtain ⟨hlen, hslope, hlin⟩ := hgood j hj hty
      have hCBj : CB j = (2 : ℝ) ^ ((ℓ : ℝ) * (tb j + η * ((e (j + 1) : ℝ) - e j))) := by
        simp [hCBdef, hty, hj]
      have htb1 : t' ≤ tb j := by
        simp only [htbdef]; rw [le_div_iff₀ (hsl j hj)]; exact hslope
      have htb2 : tb j ≤ 2 := by
        have h := os_abs_sub_le_of_lip hlip (hstep j hj).le hbm
        simp only [htbdef]; rw [div_le_iff₀ (hsl j hj)]
        exact (le_abs_self _).trans h
      have htb0 : 0 ≤ tb j := le_trans (hs0.le.trans hst'.le) htb1
      simp only [OSBlockHyp, hty, hk'j, hk'j1, hCBj]
      refine ⟨⟨(n₁ + 1) * (e (j + 1) - e j), ?_, ?_⟩, htb1, htb2,
        os91_good hℓ hne' hU (hstep j hj) hbm htb0 hlin, ?_⟩
      · have hh : h₀ ≤ e (j + 1) - e j := by
          have : (h₀ : ℝ) ≤ ((e (j + 1) - e j : ℕ) : ℝ) := by rw [hlenR]; exact hmh.trans hlen
          exact_mod_cast this
        exact hh.trans (Nat.le_mul_of_pos_left _ (by omega))
      · obtain ⟨d, hd⟩ : ∃ d, e (j + 1) = e j + d := ⟨_, (Nat.add_sub_cancel' (hstep j hj).le).symm⟩
        rw [hd, Nat.add_sub_cancel_left, hℓdef]; ring
      · -- `Λ · CB ≤ (2^{-L})^{-c}`
        rw [side_neg_rpow_eq, Nat.cast_sub (Nat.mul_le_mul_left ℓ (hstep j hj).le)]
        exact os91_good_allowance hℓR hNdef hCeq hc hηc hκ1 hε2 htb2 (hstep j hj) hlen hDn hD1 hpoly
  -- Step 6: Proposition 7.5
  have hNice' : OSNice N s C M P' T := fun p hp => hNice p (hP'P hp)
  have H := hP75 n N K k' ty tb CB D C P' T Nf' M hk'mono hk'0 hk'n le_rfl le_rfl hCB1 hne' hcell'
    hU' hblocks hC1 hNice'
  have hG : ∏ i ∈ range n, FrostmanDyadic.side (k' (i + 1) - k' i) ^ (-osGain s c (ty i)) =
      (2 : ℝ) ^ ((ℓ : ℝ) * (s * ((e n : ℝ) - e 0) -
        s * ∑ j ∈ (range n).filter (ty · = .bad), ((e (j + 1) : ℝ) - e j) +
        c * ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j))) :=
    os91_gain_prod hstep
  rw [hG, hen, he0] at H
  set bsum := ∑ j ∈ (range n).filter (ty · = .bad), ((e (j + 1) : ℝ) - e j) with hbsum
  set gsum := ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j) with hgsum
  -- the losses
  have hloss : ∏ i ∈ range n, osLoss (ty i) (CB i) ≤ (2 : ℝ) ^ (ℓ * nB) := by
    calc ∏ i ∈ range n, osLoss (ty i) (CB i) ≤ ∏ _i ∈ range n, (2 : ℝ) ^ ℓ := by
          refine prod_le_prod₀ (fun i _ => zero_le_one.trans (one_le_osLoss (ty := ty i) (hCB1 i)))
            fun i _ => ?_
          have h2ℓ : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
          cases hty : ty i with
          | normal =>
            have hCBi : CB i = (2 : ℝ) ^ ((ℓ : ℝ) * s) := by simp [hCBdef, hty]
            simp only [osLoss, hCBi]
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1.le hℓR.le)
          | good => simp only [osLoss]; exact h2ℓ
          | bad => simp only [osLoss]; exact h2ℓ
      _ = ((2 : ℝ) ^ ℓ) ^ n := by rw [prod_const, card_range]
      _ ≤ ((2 : ℝ) ^ ℓ) ^ nB := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn
      _ = (2 : ℝ) ^ (ℓ * nB) := by rw [← pow_mul]
  have hCn : C ^ n ≤ C ^ nB := pow_le_pow_right₀ hC1 hn
  have hpoly' : D ^ osE nB * (2 : ℝ) ^ (ℓ * nB) ≤ (2 : ℝ) ^ (κ * N) := by
    refine le_trans ?_ hpoly
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hRHS : (D ^ osE n * C ^ n * ∏ i ∈ range n, osLoss (ty i) (CB i)) * (T.card : ℝ) ≤
      ((2 : ℝ) ^ (κ * N) * C ^ nB) * T.card := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc D ^ osE n * C ^ n * ∏ i ∈ range n, osLoss (ty i) (CB i)
        ≤ D ^ osE nB * C ^ nB * (2 : ℝ) ^ (ℓ * nB) := by
          refine mul_le_mul (mul_le_mul hDn hCn (by positivity) (by positivity)) hloss
            (prod_nonneg fun i _ => zero_le_one.trans (one_le_osLoss (ty := ty i) (hCB1 i)))
            (by positivity)
      _ = (D ^ osE nB * (2 : ℝ) ^ (ℓ * nB)) * C ^ nB := by ring
      _ ≤ (2 : ℝ) ^ (κ * N) * C ^ nB := mul_le_mul_of_nonneg_right hpoly' (by positivity)
  -- the multiplicity
  have hMlow := os91_multiplicity_lower hCeq hM
  -- the exponent bookkeeping
  have hgexp : (N : ℝ) * (s - s * η + c * (t - s) / 8) ≤
      (ℓ : ℝ) * (s * ((m : ℝ) - ((0 : ℕ) : ℝ)) - s * bsum + c * gsum) := by
    have h1 : s * bsum ≤ s * (η * m) := mul_le_mul_of_nonneg_left hbad hs0.le
    have h2 : c * ((t - s) / 8 * m) ≤ c * gsum := mul_le_mul_of_nonneg_left hgoodsum hc.le
    rw [hNR]
    have : (0 : ℝ) ≤ ℓ := hℓR.le
    push_cast
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left h1 (s * (m : ℝ))) hℓR.le
    have hh2 := mul_le_mul_of_nonneg_left h2 hℓR.le
    nlinarith only [hh, hh2]
  have hCpow : C ^ nB = (2 : ℝ) ^ (ε * N * nB) := by
    rw [hCeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hexp := os91_exponent_balance hs1 hη hηdef hκ2 hε3 hNR0
  have hX : (0 : ℝ) < (2 : ℝ) ^ (κ * N) * C ^ nB := by positivity
  rw [side_neg_rpow_eq]
  have key : (2 : ℝ) ^ ((2 * s + ε) * N) * ((2 : ℝ) ^ (κ * N) * C ^ nB) ≤
      ((2 : ℝ) ^ (κ * N) * C ^ nB) * T.card := by
    calc (2 : ℝ) ^ ((2 * s + ε) * N) * ((2 : ℝ) ^ (κ * N) * C ^ nB)
        = (2 : ℝ) ^ ((2 * s + ε) * N + (κ * N + ε * N * nB)) := by
          rw [hCpow, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((s - ε) * N + (ℓ : ℝ) * (s * ((m : ℝ) - ((0 : ℕ) : ℝ)) - s * bsum +
            c * gsum)) := Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans hexp (add_le_add le_rfl hgexp))
      _ = (2 : ℝ) ^ ((s - ε) * N) * (2 : ℝ) ^ ((ℓ : ℝ) * (s * ((m : ℝ) - ((0 : ℕ) : ℝ)) -
            s * bsum + c * gsum)) := Real.rpow_add (by norm_num) _ _
      _ ≤ (M : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) * (s * ((m : ℝ) - ((0 : ℕ) : ℝ)) - s * bsum +
            c * gsum)) := mul_le_mul_of_nonneg_right hMlow (by positivity)
      _ ≤ _ := H.trans hRHS
  exact le_of_mul_le_mul_right (key.trans_eq (mul_comm _ _)) hX

end

end Kolmogorov.PointToSet
