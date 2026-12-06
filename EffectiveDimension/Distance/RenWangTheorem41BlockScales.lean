/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangTheorem41BlockPreparation

/-!
# Ren–Wang, Theorem 4.1, middle range `s < t < 2 - s`, core case

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Theorem 4.1 (text l. 1340–1400); see
`RenWangTheorem41BlockPreparation.lean` for the outline. Theorem 6.1 (`RWThm61`) is the only hypothesis.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

private theorem rw41_polynomial_bound {N ℓ nB Bc : ℕ} {Cc D κ : ℝ}
    (hDdef : D = 2 ^ 25 * (((2 * N + 4 : ℕ) : ℝ) + 1) ^ 2 * Cc)
    (hD1 : 1 ≤ D) (hCcB : Cc ≤ (2 : ℝ) ^ Bc)
    (hN₀ : ((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ (2 * osE nB) *
      (2 : ℝ) ^ (Bc * osE nB + ℓ * nB + 4 * ℓ) ≤ (2 : ℝ) ^ (κ * N)) :
    D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) ≤ (2 : ℝ) ^ (κ * N) := by
  let KK := 2 * N + 4
  have hKKdef : KK = 2 * N + 4 := rfl
  have hD0 : 0 ≤ D := by linarith
  have hDK : (KK : ℝ) + 1 = 2 * (N : ℝ) + 5 := by rw [hKKdef]; push_cast; ring
  have hDle : D ≤ ((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ 2 * (2 : ℝ) ^ Bc := by
    rw [hDdef, ← hDK]
    calc (2 : ℝ) ^ 25 * ((KK : ℝ) + 1) ^ 2 * Cc ≤ 2 ^ 25 * ((KK : ℝ) + 1) ^ 2 * 2 ^ Bc :=
          mul_le_mul_of_nonneg_left hCcB (by positivity)
      _ ≤ ((2 : ℝ) ^ 25 * ((KK : ℝ) + 1)) ^ 2 * 2 ^ Bc := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by norm_num))
            (by positivity)
  have hpoly : D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) ≤ (2 : ℝ) ^ (κ * N) := by
    refine le_trans ?_ hN₀
    calc D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) ≤
          (((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ 2 * (2 : ℝ) ^ Bc) ^ osE nB *
            (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hDle _) (by positivity)
      _ = ((2 : ℝ) ^ 25 * (2 * (N : ℝ) + 5)) ^ (2 * osE nB) *
            (2 : ℝ) ^ (Bc * osE nB + ℓ * nB + 4 * ℓ) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  exact hpoly

private theorem rw41_scale_allowance {ℓ m n nB : ℕ} {D C κ η : ℝ}
    (hℓR : (0 : ℝ) < ℓ) (hD1 : 1 ≤ D) (hC0 : 0 ≤ C) (hn : n ≤ nB)
    (hCdef : C = (2 : ℝ) ^ (η * ((ℓ * m : ℕ) : ℝ)))
    (hpoly : D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) ≤
      (2 : ℝ) ^ (κ * ((ℓ * m : ℕ) : ℝ))) :
    D ^ osE n * C * (2 : ℝ) ^ ((ℓ : ℝ) * 4) ≤
      (2 : ℝ) ^ ((κ + η) * ((ℓ : ℝ) * m)) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  let N := ℓ * m
  have hNR : (N : ℝ) = ℓ * m := Nat.cast_mul _ _
  have hDn : D ^ osE n ≤ D ^ osE nB := pow_le_pow_right₀ hD1 (osE_mono hn)
  set Λ := D ^ osE n * C with hΛdef
  have hΛ0 : 0 ≤ Λ := mul_nonneg (pow_nonneg hD0 _) hC0
  have hΛ4 : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * 4) ≤ (2 : ℝ) ^ ((κ + η) * ((ℓ : ℝ) * m)) := by
    have h4 : (2 : ℝ) ^ ((ℓ : ℝ) * 4) ≤ (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      push_cast
      have := mul_nonneg hℓR.le (Nat.cast_nonneg (α := ℝ) nB)
      linarith
    calc Λ * (2 : ℝ) ^ ((ℓ : ℝ) * 4) = (D ^ osE n * (2 : ℝ) ^ ((ℓ : ℝ) * 4)) * C := by
          rw [hΛdef]; ring
      _ ≤ (D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 4 * ℓ)) * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDn h4 (by positivity)
            (pow_nonneg hD0 _)) hC0
      _ ≤ (2 : ℝ) ^ (κ * N) * C := mul_le_mul_of_nonneg_right hpoly hC0
      _ = _ := by rw [hCdef, ← Real.rpow_add (by norm_num), hNR]; ring_nf
  exact hΛ4

private theorem rw41_total_gain {s t ε ε₀ ηp Kst κ η : ℝ} {L0 ℓ m n nB : ℕ}
    {e : ℕ → ℕ} {f tb : ℕ → ℝ} {ty : ℕ → RWBlockType} {Bl : Finset (ℕ × ℕ)}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hηp : 0 < ηp) (hKst : 0 < Kst)
    (hε₀a : ε₀ ≤ ε / 16) (hηpa : ηp ≤ ε / 16) (hηpb : Kst * ηp ≤ ε / 16)
    (hκa : κ ≤ ε / 16) (hηb : η * nB ≤ ε / 16) (hL036 : 36 / (L0 : ℝ) ≤ ε / 8)
    (hℓR : (0 : ℝ) < ℓ) (he0 : e 0 = 0) (hen : e n = m)
    (hf0 : f 0 = 0) (hstep : ∀ j < n, e j < e (j + 1))
    (hem : ∀ j ≤ n, e j ≤ m) (hlip : ∀ i < m, |f (i + 1) - f i| ≤ 2)
    (htbdef : tb = fun j => (f (e (j + 1)) - f (e j)) / ((e (j + 1) : ℝ) - e j))
    (hlow : ∀ i ≤ m, t * i - ηp * m ≤ f i)
    (hGsum : ∑ I ∈ Bl, ((I.2 : ℝ) - I.1) =
      ∑ j ∈ (range n).filter (fun j => (e j, e (j + 1)) ∈ Bl), ((e (j + 1) : ℝ) - e j))
    (hBlsum : (1 - ε₀ - Kst * ηp) * m ≤ ∑ I ∈ Bl, ((I.2 : ℝ) - I.1))
    (hgain : ∀ j, j < n ∧ (e j, e (j + 1)) ∈ Bl → ((e (j + 1) : ℝ) - e j) *
      ((s + tb j) / 2 - (ε₀ / 2 + 36 / L0 + ε / 8)) ≤
      ((e (j + 1) : ℝ) - e j) * rwGain s (ε / 8) L0 (tb j) (ty j))
    (hbad : ∀ j, ¬ (j < n ∧ (e j, e (j + 1)) ∈ Bl) → ty j = .bad) :
    ((s + t) / 2 - ε) * ((ℓ * m : ℕ) : ℝ) +
      (κ * ((ℓ * m : ℕ) : ℝ) + η * ((ℓ * m : ℕ) : ℝ) * nB + 2 * ε₀ * ((ℓ * m : ℕ) : ℝ)) ≤
      (ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) * rwGain s (ε / 8) L0 (tb j) (ty j) := by
  let N := ℓ * m
  have hNR : (N : ℝ) = ℓ * m := Nat.cast_mul _ _
  -- the gain
  have hlipE : ∀ j < n, f (e (j + 1)) - f (e j) ≤ 2 * ((e (j + 1) : ℝ) - e j) := fun j hj =>
    (le_abs_self _).trans (os_abs_sub_le_of_lip hlip (hstep j hj).le (hem (j + 1) hj))
  have hgood : (1 - (ε₀ + Kst * ηp)) * m ≤
      ∑ j ∈ (range n).filter (fun j => (e j, e (j + 1)) ∈ Bl), ((e (j + 1) : ℝ) - e j) := by
    rw [← hGsum]
    calc (1 - (ε₀ + Kst * ηp)) * m = (1 - ε₀ - Kst * ηp) * m := by ring
      _ ≤ _ := hBlsum
  have hsum := rw41_sum_lower hstep he0 hen hf0 hlipE (filter_subset _ _)
    (g := fun j => rwGain s (ε / 8) L0 (tb j) (ty j)) (δ := ε₀ / 2 + 36 / L0 + ε / 8) hs0
    (by positivity)
    (fun j hj => by
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      rw [← congrFun htbdef j]
      exact hgain j ⟨mem_range.mp hj1, hj2⟩)
    (fun j hj hjG => by
      have hb := hbad j fun h => hjG (mem_filter.mpr ⟨mem_range.mpr h.1, h.2⟩)
      simp only [hb, rwGain, mul_zero, le_refl])
    hgood
  beta_reduce at hsum
  have ha0 : 0 ≤ ε₀ + Kst * ηp := add_nonneg hε₀.le (mul_nonneg hKst.le hηp.le)
  have hA : (s + 2) / 2 * (ε₀ + Kst * ηp) ≤ 3 / 2 * (ε / 8) :=
    mul_le_mul (by linarith) (by linarith) ha0 (by norm_num)
  have hcoef : (s + t) / 2 - ε + κ + η * nB + 2 * ε₀ ≤
      (s + t) / 2 - ηp / 2 - (s + 2) / 2 * (ε₀ + Kst * ηp) - (ε₀ / 2 + 36 / L0 + ε / 8) := by
    linarith
  have hcm := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) m)
  have hfm' : t * m - ηp * m ≤ f m := by have := hlow m le_rfl; linarith
  have hm' : ((s + t) / 2 - ε + κ + η * nB + 2 * ε₀) * m ≤ ∑ j ∈ range n,
      ((e (j + 1) : ℝ) - e j) * rwGain s (ε / 8) L0 (tb j) (ty j) := by
    linarith
  have hX : ((s + t) / 2 - ε) * N + (κ * N + η * N * nB + 2 * ε₀ * N) ≤
      (ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) * rwGain s (ε / 8) L0 (tb j) (ty j) := by
    have := mul_le_mul_of_nonneg_left hm' hℓR.le
    rw [hNR]; linarith
  exact hX

private theorem rw41_loss_conclusion {s t ε ε₀ κ η D C : ℝ} {ℓ m n nB M : ℕ}
    {e : ℕ → ℕ} {g ls : ℕ → ℝ} {T : Finset (ℤ × ℤ)}
    (hs1 : s ≤ 1) (hℓR : (0 : ℝ) < ℓ) (hn : n ≤ nB)
    (he0 : e 0 = 0) (hen : e n = m) (hD1 : 1 ≤ D) (hC1 : 1 ≤ C)
    (hCdef : C = (2 : ℝ) ^ (η * ((ℓ * m : ℕ) : ℝ)))
    (hpoly : D ^ osE nB * (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) ≤ (2 : ℝ) ^ (κ * ((ℓ * m : ℕ) : ℝ)))
    (hls : ∀ i, 1 ≤ ls i)
    (hHyp : ∀ i < n, ls i ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((e (i + 1) : ℝ) - e i))))
    (hX : ((s + t) / 2 - ε) * ((ℓ * m : ℕ) : ℝ) +
      (κ * ((ℓ * m : ℕ) : ℝ) + η * ((ℓ * m : ℕ) : ℝ) * nB + 2 * ε₀ * ((ℓ * m : ℕ) : ℝ)) ≤
      (ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) * g j)
    (H : (M : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) * g j) ≤
      D ^ osE n * C ^ n * (∏ i ∈ range n, ls i) * (T.card : ℝ)) :
    (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * ((ℓ * m : ℕ) : ℝ)) ≤ T.card := by
  let N := ℓ * m
  have hNR : (N : ℝ) = ℓ * m := Nat.cast_mul _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hDn : D ^ osE n ≤ D ^ osE nB := pow_le_pow_right₀ hD1 (osE_mono hn)
  -- the losses
  have htot : ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) = m := by
    rw [sum_range_sub (fun j => (e j : ℝ)), hen, he0]; simp
  have hloss : ∏ i ∈ range n, ls i ≤ (2 : ℝ) ^ ((ℓ : ℝ) * nB + 2 * ε₀ * N) := by
    calc ∏ i ∈ range n, ls i ≤
          ∏ i ∈ range n, (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((e (i + 1) : ℝ) - e i))) :=
          prod_le_prod₀ (fun i _ => by linarith [hls i])
            fun i hi => hHyp i (mem_range.mp hi)
      _ = (2 : ℝ) ^ (∑ i ∈ range n, (ℓ : ℝ) * (s + 2 * ε₀ * ((e (i + 1) : ℝ) - e i))) :=
          (Real.rpow_sum_of_pos (by norm_num) _ _).symm
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          rw [← mul_sum, sum_add_distrib, ← mul_sum, htot, sum_const, card_range, nsmul_eq_mul,
            hNR]
          have hsn : s * n ≤ nB := by
            have : (n : ℝ) ≤ nB := by exact_mod_cast hn
            have := mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg (α := ℝ) n)
            linarith
          have := mul_le_mul_of_nonneg_left hsn hℓR.le
          linarith
  have hCn : C ^ n ≤ C ^ nB := pow_le_pow_right₀ hC1 hn
  have hCpow : C ^ nB = (2 : ℝ) ^ (η * N * nB) := by
    rw [hCdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hRHS : D ^ osE n * C ^ n * ∏ i ∈ range n, ls i ≤
      (2 : ℝ) ^ (κ * N + η * N * nB + 2 * ε₀ * N) := by
    have hl2 : (2 : ℝ) ^ ((ℓ : ℝ) * nB + 2 * ε₀ * N) =
        (2 : ℝ) ^ (ℓ * nB) * (2 : ℝ) ^ (2 * ε₀ * N) := by
      rw [Real.rpow_add (by norm_num), ← Real.rpow_natCast]; push_cast; ring_nf
    have hb : (2 : ℝ) ^ (ℓ * nB) ≤ (2 : ℝ) ^ (ℓ * nB + 4 * ℓ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc D ^ osE n * C ^ n * ∏ i ∈ range n, ls i ≤
          D ^ osE nB * C ^ nB * ((2 : ℝ) ^ (ℓ * nB) * (2 : ℝ) ^ (2 * ε₀ * N)) :=
          mul_le_mul (mul_le_mul hDn hCn (pow_nonneg hC0 _) (pow_nonneg hD0 _))
            (hloss.trans_eq hl2)
            (prod_nonneg fun i _ => by linarith [hls i])
            (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg hC0 _))
      _ = (D ^ osE nB * (2 : ℝ) ^ (ℓ * nB)) * C ^ nB * (2 : ℝ) ^ (2 * ε₀ * N) := by ring
      _ ≤ ((2 : ℝ) ^ (κ * N)) * C ^ nB * (2 : ℝ) ^ (2 * ε₀ * N) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hC0 _))
            (by positivity)
          exact le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hD0 _)) hpoly
      _ = _ := by
          rw [hCpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  -- conclusion
  have key : (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * N) *
      (2 : ℝ) ^ (κ * N + η * N * nB + 2 * ε₀ * N) ≤
      (2 : ℝ) ^ (κ * N + η * N * nB + 2 * ε₀ * N) * T.card := by
    calc (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * N) *
          (2 : ℝ) ^ (κ * N + η * N * nB + 2 * ε₀ * N) =
          (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * N + (κ * N + η * N * nB + 2 * ε₀ * N)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      _ ≤ (M : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) *
            g j) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hX)
            (Nat.cast_nonneg _)
      _ ≤ D ^ osE n * C ^ n * (∏ i ∈ range n, ls i) * (T.card : ℝ) := H
      _ ≤ _ := mul_le_mul_of_nonneg_right hRHS (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right (key.trans_eq (mul_comm _ _)) (by positivity)


/-- **Theorem 4.1, middle range, core case** (scales `δ = 2^{-ℓ m}`, constant multiplicity `M`),
assuming Theorem 6.1. -/
theorem renWang_theorem41_middle_blockScales {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hst : s < t) (ht2 : t < 2 - s)
    (H61 : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ m₁ : ℕ, RWThm61 s ε₁ η₁ m₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (P T : Finset (ℤ × ℤ)) (M : ℕ),
      P.Nonempty → (∀ p ∈ P, OSUnitCell (ℓ * m) p) →
      IsDyadicNonconcentrated (ℓ * m) t ((2 : ℝ) ^ (η * ((ℓ * m : ℕ) : ℝ))) P →
      OSNice (ℓ * m) s ((2 : ℝ) ^ (η * ((ℓ * m : ℕ) : ℝ))) M P T →
      (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * ((ℓ * m : ℕ) : ℝ)) ≤ T.card := by
  have hts : 0 < t - s := by linarith
  have hut : 0 < 2 - s - t := by linarith
  -- Theorem 6.1 with `ε₁ = ε / 8`
  obtain ⟨η₁, hη₁, m₁, h61⟩ := H61 (ε / 8) (by positivity)
  -- the constant `L₀` of the semi-well spaced blocks
  set L0 : ℕ := ⌈288 / ε⌉₊ + 2 with hL0def
  have hL0 : 2 ≤ L0 := by omega
  have hL0R : (0 : ℝ) < L0 := by exact_mod_cast (by omega : 0 < L0)
  have hL036 : 36 / (L0 : ℝ) ≤ ε / 8 := by
    rw [div_le_iff₀ hL0R]
    have h1 : 288 / ε ≤ (L0 : ℝ) := by
      have := Nat.le_ceil (288 / ε); rw [hL0def]; push_cast; linarith
    rw [div_le_iff₀ hε] at h1; linarith
  obtain ⟨c, hc, hcS⟩ := exists_rwSemiCoarse hL0
  set q : ℝ := 1 / (2 * (L0 : ℝ) ^ 2) with hqdef
  have hq : 0 < q := by positivity
  -- the linearity constant of Proposition 6.4
  set ε₀ := min (ε / 16) (min (η₁ / 4) (min q 1)) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (lt_min hq one_pos))
  have hε₀a : ε₀ ≤ ε / 16 := min_le_left _ _
  have hε₀b : ε₀ ≤ η₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀c : ε₀ ≤ q := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀d : ε₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨τ, hτ, mp, hdec⟩ := rw_prop_64 hs0 hst ht2 (by linarith) hε₀ hε₀d
  set Kst := 1 / (t - s) + 2 / (2 - s - t) with hKstdef
  have hKst : 0 < Kst := by positivity
  set nB := 2 * ⌈1 / τ⌉₊ + 1 with hnBdef
  have hnB : (1 : ℝ) ≤ nB := by
    rw [hnBdef]; push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈1 / τ⌉₊; linarith
  -- the slack in Proposition 6.4
  set ηp := min (ε / 16) (ε / (16 * Kst)) with hηpdef
  have hηp : 0 < ηp := lt_min (by positivity) (div_pos hε (by linarith))
  have hηpa : ηp ≤ ε / 16 := min_le_left _ _
  have hηpb : Kst * ηp ≤ ε / 16 := by
    have h : ηp ≤ ε / (16 * Kst) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h; linarith
  -- the block length `ℓ`
  obtain ⟨n₁, hn₁⟩ := exists_linear_le_two_rpow_pow (show 0 < ηp / 4 by positivity)
  set ℓ := n₁ + ⌈2 / ηp⌉₊ + 1 with hℓdef
  have hℓ : 0 < ℓ := by omega
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓlog : 4 * (ℓ : ℝ) + 2 ≤ (2 : ℝ) ^ (ηp / 4 * ℓ) := by
    have h := hn₁ ℓ (by omega)
    have eℓ : ((2 : ℝ) ^ (ηp / 4)) ^ ℓ = (2 : ℝ) ^ (ηp / 4 * ℓ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [eℓ] at h
    have : (0 : ℝ) ≤ ℓ := hℓR.le
    linarith
  have hℓ2 : 2 ≤ (ℓ : ℝ) * ηp := by
    have h1 : 2 / ηp ≤ ℓ := by
      have := Nat.le_ceil (2 / ηp); rw [hℓdef]; push_cast
      have : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _; linarith
    rwa [div_le_iff₀ hηp] at h1
  -- the allowances
  set θ := τ * min q (η₁ / 2) with hθdef
  have hθ : 0 < θ := mul_pos hτ (lt_min hq (by positivity))
  have hθa : θ ≤ τ * q := mul_le_mul_of_nonneg_left (min_le_left _ _) hτ.le
  have hθb : θ ≤ τ * (η₁ / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hτ.le
  set η := min (ηp / 4) (min (ε / (16 * nB)) (θ / 2)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min (div_pos hε (by linarith)) (by positivity))
  have hηa : η ≤ ηp / 4 := min_le_left _ _
  have hηb : η * nB ≤ ε / 16 := by
    have h : η ≤ ε / (16 * nB) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h; linarith
  have hηc : η ≤ θ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set κ := min (ε / 16) (θ / 2) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκa : κ ≤ ε / 16 := min_le_left _ _
  have hκb : κ ≤ θ / 2 := min_le_right _ _
  have hκη : κ + η ≤ θ := by linarith
  -- the constant `D`
  set Cc : ℝ := max 1 (1 / c) with hCcdef
  set Bc : ℕ := ⌈Cc⌉₊ with hBcdef
  have hCcB : Cc ≤ (2 : ℝ) ^ Bc := by
    have h1 : Cc ≤ (Bc : ℝ) := Nat.le_ceil _
    have h2 : (Bc : ℝ) < (2 : ℝ) ^ Bc := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  obtain ⟨N₀, hN₀⟩ := os_poly_le_exp (2 * osE nB) (Bc * osE nB + ℓ * nB + 4 * ℓ) hκ
  refine ⟨η, hη, ℓ, hℓ, max (max mp 1) (max ⌈(m₁ : ℝ) / τ⌉₊ N₀),
    fun m hm P T M hne hcell hPnc hNice => ?_⟩
  have hmp : mp ≤ m := le_of_max_le_left (le_of_max_le_left hm)
  have hm1 : 1 ≤ m := le_of_max_le_right (le_of_max_le_left hm)
  have hmm₁ : (m₁ : ℝ) ≤ τ * m := by
    have h1 : (m₁ : ℝ) / τ ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left (le_of_max_le_right hm))
    rw [div_le_iff₀ hτ] at h1; linarith
  set N := ℓ * m with hNdef
  have hNN₀ : N₀ ≤ N :=
    (le_of_max_le_right (le_of_max_le_right hm)).trans (Nat.le_mul_of_pos_left m hℓ)
  have hNR : (N : ℝ) = ℓ * m := by rw [hNdef]; push_cast; ring
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hNR0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set C := (2 : ℝ) ^ (η * (N : ℝ)) with hCdef
  have hC1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by positivity)
  have hC0 : 0 ≤ C := by linarith
  -- Steps 1–2: a small uniform subset and its branching function
  obtain ⟨P', hP'P, hne', Nf, hU, hfm, hlow⟩ :=
    rw41_prep hℓ hm1 hηp hℓlog hℓ2 hηa hcell hPnc
  have hcell' : ∀ p ∈ P', OSUnitCell N p := fun p hp => hcell p (hP'P hp)
  set f := osLogf ℓ Nf with hfdef
  have hf0 : f 0 = 0 := osLogf_zero ℓ Nf
  have hinc : ∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2 :=
    fun i hi => osLogf_inc hℓ hne' hU hi
  have hlip : ∀ i < m, |f (i + 1) - f i| ≤ 2 := fun i hi => by
    obtain ⟨h1, h2⟩ := hinc i hi; rw [abs_le]; constructor <;> linarith
  -- Step 3: the blocks (Proposition 6.4) and the scale sequence
  obtain ⟨Bl, hBl, hdisj, hBlsum⟩ := hdec m hmp f hf0 hinc ηp hηp.le hlow
    (by have := mul_nonneg hηp.le (Nat.cast_nonneg (α := ℝ) m); linarith)
  obtain ⟨n, e, hn, he0, hen, hstep, hGsum⟩ := rw_block_seq (by omega : 0 < m) hτ
    (fun I hI => ⟨(hBl I hI).1, (hBl I hI).2.1⟩) hdisj
  have hem : ∀ j ≤ n, e j ≤ m := fun j hj => hen ▸ os_seq_mono hstep j n hj le_rfl
  have hlenpos : ∀ j < n, (0 : ℝ) < (e (j + 1) : ℝ) - e j := fun j hj => by
    have : (e j : ℝ) < e (j + 1) := by exact_mod_cast hstep j hj
    linarith
  -- Step 4: the coarse data
  set k' : ℕ → ℕ := fun j => ℓ * e (min j n) with hk'def
  set Nf' : ℕ → ℕ := fun j => ∏ r ∈ Ico (e (min j n)) (e (min (j + 1) n)), Nf r with hNf'def
  set tb : ℕ → ℝ := fun j => (f (e (j + 1)) - f (e j)) / ((e (j + 1) : ℝ) - e j) with htbdef
  set KK := 2 * N + 4 with hKKdef
  obtain ⟨hD, hD5, hDc, hD1⟩ := rw41_D hc KK
  set D : ℝ := 2 ^ 25 * ((KK : ℝ) + 1) ^ 2 * Cc with hDdef
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hpoly := rw41_polynomial_bound (ℓ := ℓ) (nB := nB) hDdef hD1 hCcB (hN₀ N hNN₀)
  have hDn : D ^ osE n ≤ D ^ osE nB := pow_le_pow_right₀ hD1 (osE_mono hn)
  set Λ := D ^ osE n * C with hΛdef
  have hΛ0 : 0 ≤ Λ := mul_nonneg (pow_nonneg hD0 _) hC0
  have hΛ4 := rw41_scale_allowance hℓR hD1 hC0 hn hCdef hpoly
  -- Step 5: the type and the hypotheses of each block
  have hex : ∀ j, ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      (j < n → RWBlockHyp' (ℓ * e j) (ℓ * e (j + 1)) N s η₁ L0 m₁ ty (tb j) Λ CB P' ∧
        rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((e (j + 1) : ℝ) - e j)))) ∧
      (j < n ∧ (e j, e (j + 1)) ∈ Bl → ((e (j + 1) : ℝ) - e j) *
          ((s + tb j) / 2 - (ε₀ / 2 + 36 / L0 + ε / 8)) ≤
        ((e (j + 1) : ℝ) - e j) * rwGain s (ε / 8) L0 (tb j) ty) ∧
      (¬ (j < n ∧ (e j, e (j + 1)) ∈ Bl) → ty = .bad) := by
    intro j
    by_cases hj : j < n ∧ (e j, e (j + 1)) ∈ Bl
    · obtain ⟨hjn, hjB⟩ := hj
      obtain ⟨hd, hlenτ, hblk⟩ := hBl _ hjB
      obtain ⟨ty, CB, hCB, hH, hg, hl⟩ := rw41_block_allow (Λ := Λ) (L0 := L0) (m₁ := m₁)
        (η₁ := η₁) (ε₁ := ε / 8) (τ := τ) (q := q) (κη := κ + η) hℓ hne' hU hd hs0 hs1 hε₀.le
        (by positivity) hΛ0 hq.le hη₁.le hblk hlenτ hΛ4 hqdef hε₀c (by linarith)
        (hκη.trans hθa) (hκη.trans hθb) hmm₁
      exact ⟨ty, CB, hCB, fun _ => ⟨hH, hl⟩, fun _ => hg, fun h => absurd ⟨hjn, hjB⟩ h⟩
    · refine ⟨.bad, 1, le_rfl, fun hjn => ⟨by unfold RWBlockHyp'; trivial, ?_⟩,
        fun h => absurd h hj, fun _ => rfl⟩
      simp only [rwLoss]
      have := hlenpos j hjn
      exact Real.one_le_rpow (by norm_num) (by positivity)
  choose ty CB hCB hHyp hgain hbad using hex
  -- Step 6: Proposition 6.7 for the Ren–Wang family
  have hk'mono : Monotone k' := os_coarse_mono hstep
  have hk'0 : k' 0 = 0 := by simp [hk'def, he0]
  have hk'n : k' n = N := by simp [hk'def, hen, hNdef]
  have hU' : OSUniformOn k' Nf' 0 n N P' := os_uniform_coarse hU hstep hen
  set F := rwFamily (N := N) k' ty tb hs0 hs1 hc hcS h61 hD hD5 hDc with hFdef
  have hB : ∀ i < n, F.Hyp i (D ^ osE n * C) (CB i) P' := by
    intro i hi
    show RWBlockHyp k' N s η₁ L0 m₁ ty tb i Λ (CB i) P'
    apply RWBlockHyp.of'
    have h1 : k' i = ℓ * e i := by simp only [hk'def, min_eq_left hi.le]
    have h2 : k' (i + 1) = ℓ * e (i + 1) := by
      simp only [hk'def, min_eq_left (show i + 1 ≤ n from hi)]
    rw [h1, h2]; exact (hHyp i hi).1
  have hNice' : OSNice N s C M P' T := fun p hp => hNice p (hP'P hp)
  have H := rw_prop_67 F hs1 hk'mono hk'0 hk'n le_rfl hD hCB hne' hcell' hU' hB hC1 hNice'
  have hG : ∏ i ∈ range n, FrostmanDyadic.side (k' (i + 1) - k' i) ^ (-F.g i) =
      (2 : ℝ) ^ ((ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) *
        rwGain s (ε / 8) L0 (tb j) (ty j)) :=
    rw41_gain_prod hstep _
  rw [hG] at H
  have hX := rw41_total_gain hs0 hs1 hε hε₀ hηp hKst hε₀a hηpa hηpb hκa hηb hL036
    hℓR he0 hen hf0 hstep hem hlip htbdef hlow hGsum hBlsum hgain hbad
  exact rw41_loss_conclusion hs1 hℓR hn he0 hen hD1 hC1 hCdef hpoly
    (fun i => F.one_le_ls i (CB i) (hCB i)) (fun i hi => (hHyp i hi).2) hX H

end

end Kolmogorov.PointToSet
