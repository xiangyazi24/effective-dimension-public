/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSCor49
import EffectiveDimension.Distance.OSThm52Reg
import EffectiveDimension.Geometry.OSThm52Tubes

/-!
# Orponen–Shmerkin 2301.10199, (5.24): the quasi-product case of Theorem 5.2

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of (5.24) (text l. 2435–2531), with
Corollary 5.29 (= Corollary 4.9 and Remark 4.11, `os_cor_49`).

`os_theorem52_quasiProduct` is the counting statement behind (5.24), at one scale `δ = 2^{-n}` (the scale `Δ` of
the paper). The data: a `(δ, t, δ^{-ε})`-regular set `B` of squares (the blow-up `S_q(Q)`), a
`(δ, s, δ^{-ε})`-set `Θ` of slope indices, and for every `p ∈ B` a family of tubes through `p` inside
`T_Q`, with slopes in `Θ`, whose slope set has at least `|Θ| / R` elements, `R ≤ δ^{-ε}` (this is
(5.26)–(5.27)). Then `|Θ| δ^{-v} ≤ 128 R |T_Q|`.

As in the paper, the slopes `θ` carried by a `1/(2R)`-dense part `Q_θ` of `B` form a dense part
`Θ'` of `Θ` ((5.28)); half of `Θ'` lies on one side of `0`, and the transpose (`θ ≤ 0`), resp. the
transpose followed by a reflection (`θ ≥ 0`), turns the projections along these slopes into
the projections `π_l`, `l ∈ [0, 1)`, of Corollary 4.9. For half of these slopes `Q_θ` has
`≥ δ^{-v}` bins, and the squares of different bins need different tubes of slope `θ`
(`card_bins_le_tubes`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem side_eq_two_rpow_neg (n : ℕ) : FrostmanDyadic.side n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [two_rpow_neg_natCast_eq]; rfl

/-- The squares of `B` that carry the slope `θ`. -/
def os524Fib (B : Finset (ℤ × ℤ)) (Fam : ℤ × ℤ → Finset (ℤ × ℤ)) (θ : ℤ) : Finset (ℤ × ℤ) :=
  B.filter fun p => θ ∈ (Fam p).image Prod.fst

/-- One half of the slopes (`θ < 0` or `θ ≥ 0`), after the change of coordinates `φ`. -/
theorem os_524_half {n : ℕ} {s t v ε : ℝ}
    (h49 : ∀ (P : Finset (ℤ × ℤ)) (E : Finset ℤ),
      (∀ p ∈ P, osAnc 0 n p = (0, 0)) → OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
      (2 : ℝ) ^ (t * n) ≤ (2 : ℝ) ^ (ε * n) * P.card →
      (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
      ∃ E' ⊆ E, E.card ≤ 2 * E'.card ∧ ∀ k ∈ E', ∀ P' ⊆ P,
        (2 : ℝ) ^ (-(ε * n)) * P.card ≤ P'.card →
        (2 : ℝ) ^ (v * n) ≤ (osBins (k * (2 : ℝ) ^ (-(n : ℝ))) P').card)
    {B TQ : Finset (ℤ × ℤ)} {Fam : ℤ × ℤ → Finset (ℤ × ℤ)} {H : Finset ℤ} (κ : ℤ → ℤ)
    (hκ : Set.InjOn κ H) (φ : ℤ × ℤ → ℤ × ℤ) (hφ : Function.Injective φ) (c : ℤ → ℝ)
    (hB : ∀ p ∈ B, OSUnitCell n p) (hφu : ∀ p ∈ B, osAnc 0 n (φ p) = (0, 0))
    (hreg : OSRegW n t ((2 : ℝ) ^ (ε * n)) (B.image φ))
    (hlow : (2 : ℝ) ^ (t * n) ≤ (2 : ℝ) ^ (ε * n) * B.card)
    (hE : ∀ θ ∈ H, 0 ≤ κ θ ∧ κ θ < 2 ^ n)
    (hEd : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) (H.image κ))
    (hpi : ∀ θ ∈ H, ∀ p, osPi (κ θ * (2 : ℝ) ^ (-(n : ℝ))) (φ p) =
      (p.2 : ℝ) - θ * FrostmanDyadic.side n * p.1 + c θ)
    (hdense : ∀ θ ∈ H, (2 : ℝ) ^ (-(ε * n)) * B.card ≤ (os524Fib B Fam θ).card)
    (hFam : ∀ p ∈ B, Fam p ⊆ TQ ∧ ∀ U ∈ Fam p, OSSlopeOK n U ∧ osMeets n p U)
    (hHs : ∀ θ ∈ H, OSSlopeOK n (θ, 0)) :
    (H.card : ℝ) * (2 : ℝ) ^ (v * n) ≤ 16 * TQ.card := by
  classical
  have hcardB : (B.image φ).card = B.card := card_image_of_injective _ hφ
  obtain ⟨E', hE'E, hEcard, hbins⟩ := h49 (B.image φ) (H.image κ)
    (fun x hx => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact hφu p hp) hreg
    (by rw [hcardB]; exact hlow)
    (fun k hk => by obtain ⟨θ, hθ, rfl⟩ := mem_image.mp hk; exact hE θ hθ) hEd
  set H' := H.filter fun θ => κ θ ∈ E'
  have hH'card : H'.card = E'.card := by
    have : H'.image κ = E' := by
      ext k; constructor
      · intro hk; obtain ⟨θ, hθ, rfl⟩ := mem_image.mp hk; exact (mem_filter.mp hθ).2
      · intro hk
        obtain ⟨θ, hθ, rfl⟩ := mem_image.mp (hE'E hk)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hθ, hk⟩)
    rw [← this, card_image_of_injOn (hκ.mono (filter_subset _ _))]
  have hHcard : H.card = (H.image κ).card := (card_image_of_injOn hκ).symm
  -- each slope of `H'` carries `≥ 2^{vn}/8` tubes of `T_Q`
  have hθ : ∀ θ ∈ H', (2 : ℝ) ^ (v * n) ≤ 8 * (TQ.filter fun U => U.1 = θ).card := by
    intro θ hθH'
    obtain ⟨hθH, hθE'⟩ := mem_filter.mp hθH'
    have h1 := hbins (κ θ) hθE' ((os524Fib B Fam θ).image φ)
      (image_subset_image (filter_subset _ _))
      (by rw [hcardB, card_image_of_injective _ hφ]; exact hdense θ hθH)
    have h2 := card_bins_le_tubes (hHs θ hθH) (G := os524Fib B Fam θ) (T := TQ)
      (fun p hp => by
        obtain ⟨hpB, hpθ⟩ := mem_filter.mp hp
        obtain ⟨U, hU, hU1⟩ := mem_image.mp hpθ
        exact ⟨hB p hpB, U, (hFam p hpB).1 hU, hU1, ((hFam p hpB).2 U hU).2⟩)
      φ _ (c θ) (fun p _ => hpi θ hθH p)
    calc (2 : ℝ) ^ (v * n) ≤ _ := h1
      _ ≤ _ := by exact_mod_cast h2
  have hsum : ∑ θ ∈ H', (TQ.filter fun U => U.1 = θ).card ≤ TQ.card := by
    rw [← card_biUnion (fun θ _ θ' _ hne => disjoint_filter.mpr fun U _ h1 h2 => hne (h1.symm.trans h2))]
    exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  have hsum' : (H'.card : ℝ) * (2 : ℝ) ^ (v * n) ≤ 8 * TQ.card := by
    calc (H'.card : ℝ) * (2 : ℝ) ^ (v * n) = ∑ _θ ∈ H', (2 : ℝ) ^ (v * n) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ θ ∈ H', 8 * ((TQ.filter fun U => U.1 = θ).card : ℝ) := sum_le_sum hθ
      _ = 8 * ((∑ θ ∈ H', (TQ.filter fun U => U.1 = θ).card : ℕ) : ℝ) := by
          rw [← mul_sum]; push_cast; rfl
      _ ≤ 8 * TQ.card := by
          have : ((∑ θ ∈ H', (TQ.filter fun U => U.1 = θ).card : ℕ) : ℝ) ≤ TQ.card := by
            exact_mod_cast hsum
          linarith
  have hH2 : (H.card : ℝ) ≤ 2 * H'.card := by
    rw [hHcard, hH'card]; exact_mod_cast hEcard
  have hv0 : (0 : ℝ) ≤ (2 : ℝ) ^ (v * n) := by positivity
  nlinarith

/-- **(5.24)**, the counting core: `|Θ| δ^{-v} ≤ 128 R |T_Q|`. -/
theorem os_theorem52_quasiProduct {s t v : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht2 : t ≤ 2 - s)
    (hv : v < (s + t) / 2) :
    ∃ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n → ∀ (B TQ : Finset (ℤ × ℤ)) (Θ : Finset ℤ)
      (Fam : ℤ × ℤ → Finset (ℤ × ℤ)) (R : ℝ),
      (∀ p ∈ B, OSUnitCell n p) → OSRegW n t ((2 : ℝ) ^ (ε * n)) B →
      (2 : ℝ) ^ (t * n) ≤ (2 : ℝ) ^ (ε * n) * B.card →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) Θ →
      (∀ θ ∈ Θ, OSSlopeOK n (θ, 0)) → 1 ≤ R → R ≤ (2 : ℝ) ^ (ε * n) →
      (∀ p ∈ B, Fam p ⊆ TQ ∧ (∀ U ∈ Fam p, OSSlopeOK n U ∧ osMeets n p U ∧ U.1 ∈ Θ) ∧
        (Θ.card : ℝ) ≤ R * ((Fam p).image Prod.fst).card) →
      (Θ.card : ℝ) * (2 : ℝ) ^ (v * n) ≤ 128 * R * TQ.card := by
  classical
  obtain ⟨ε₀, hε₀, m₁, h49⟩ := os_cor_49 hs0 hst ht2 hv
  set ε := min (ε₀ / 4) (s / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hεε₀ : ε ≤ ε₀ / 4 := min_le_left _ _
  have hεs : ε ≤ s / 4 := min_le_right _ _
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, 8 / ε < m₂ := exists_nat_gt _
  refine ⟨ε, hε0, max m₁ m₂, fun n hn B TQ Θ Fam R hB hreg hlow hΘ hΘok hR1 hR hFam => ?_⟩
  have hn1 : m₁ ≤ n := le_of_max_le_left hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hεn : (8 : ℝ) ≤ ε * n := by
    have h1 : 8 / ε < n := lt_of_lt_of_le hm₂ (by exact_mod_cast le_of_max_le_right hn)
    rw [div_lt_iff₀ hε0] at h1; linarith
  have hX4 : ∀ a : ℝ, 4 * ε ≤ a →
      (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (ε * n) ≤
        (2 : ℝ) ^ (a * n) := by
    intro a ha
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [mul_le_mul_of_nonneg_right ha hn0])
  have hX256 : (256 : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hεn
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    norm_num at h; exact h
  have hXY := hX4 ε₀ (by linarith)
  have hXs := hX4 s (by linarith)
  set X := (2 : ℝ) ^ (ε * n) with hX
  set Y := (2 : ℝ) ^ (ε₀ * n) with hY
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hXX : X ≤ X * X := by nlinarith
  have hXXX : X * X ≤ X * X * X := by nlinarith [mul_pos hXpos hXpos]
  have hX4' : X * X * X ≤ X * X * X * X := by nlinarith [mul_pos (mul_pos hXpos hXpos) hXpos]
  have hXX2 : (65536 : ℝ) ≤ X * X := by nlinarith
  have hXleY : X ≤ Y := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  -- double counting of the incidences `θ ∈ slopes(Fam p)`
  have hBpos : 0 < (B.card : ℝ) := by
    have : 0 < (2 : ℝ) ^ (t * n) := by positivity
    by_contra h; push Not at h
    have h0 : (B.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hlow; linarith
  have hsum : (B.card : ℝ) * Θ.card ≤ R * ∑ θ ∈ Θ, ((os524Fib B Fam θ).card : ℝ) := by
    have e : ∑ θ ∈ Θ, (os524Fib B Fam θ).card =
        ∑ p ∈ B, (Θ.filter fun θ => θ ∈ (Fam p).image Prod.fst).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun θ p => θ ∈ (Fam p).image Prod.fst)
    have hle : ∀ p ∈ B, (Θ.card : ℝ) ≤
        R * ((Θ.filter fun θ => θ ∈ (Fam p).image Prod.fst).card : ℝ) := by
      intro p hp
      refine (hFam p hp).2.2.trans (mul_le_mul_of_nonneg_left ?_ hR0)
      refine Nat.cast_le.mpr (card_le_card fun θ hθ => mem_filter.mpr ⟨?_, hθ⟩)
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hθ
      exact ((hFam p hp).2.1 U hU).2.2
    calc (B.card : ℝ) * Θ.card = ∑ _p ∈ B, (Θ.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, R * ((Θ.filter fun θ => θ ∈ (Fam p).image Prod.fst).card : ℝ) := sum_le_sum hle
      _ = R * ∑ θ ∈ Θ, ((os524Fib B Fam θ).card : ℝ) := by
          rw [← mul_sum]; congr 1; exact_mod_cast e.symm
  -- the dense slopes `Θ₁` ((5.28))
  set Θ1 := Θ.filter fun θ => (B.card : ℝ) ≤ 2 * R * (os524Fib B Fam θ).card with hΘ1
  have hΘ1card : (Θ.card : ℝ) ≤ 2 * R * Θ1.card := by
    have hsplit := sum_filter_add_sum_filter_not Θ
      (fun θ => (B.card : ℝ) ≤ 2 * R * (os524Fib B Fam θ).card)
      (fun θ => ((os524Fib B Fam θ).card : ℝ))
    rw [← hΘ1] at hsplit
    have h1 : ∑ θ ∈ Θ1, ((os524Fib B Fam θ).card : ℝ) ≤ Θ1.card * B.card := by
      calc _ ≤ ∑ _θ ∈ Θ1, (B.card : ℝ) :=
            sum_le_sum fun θ _ => by exact_mod_cast card_le_card (filter_subset _ _)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h2 : R * ∑ θ ∈ Θ.filter (fun θ => ¬ (B.card : ℝ) ≤ 2 * R * (os524Fib B Fam θ).card),
        ((os524Fib B Fam θ).card : ℝ) ≤ Θ.card * B.card / 2 := by
      rw [mul_sum]
      calc _ ≤ ∑ _θ ∈ Θ.filter (fun θ => ¬ (B.card : ℝ) ≤ 2 * R * (os524Fib B Fam θ).card),
              (B.card : ℝ) / 2 :=
            sum_le_sum fun θ hθ => by
              have := (mem_filter.mp hθ).2; push Not at this; linarith
        _ = ((Θ.filter (fun θ => ¬ (B.card : ℝ) ≤ 2 * R * (os524Fib B Fam θ).card)).card : ℝ) *
              (B.card / 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ Θ.card * (B.card / 2) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
        _ = _ := by ring
    have h3 : (B.card : ℝ) * Θ.card ≤ R * (Θ1.card * B.card) + Θ.card * B.card / 2 := by
      have := hsum; rw [← hsplit, mul_add] at this
      linarith [mul_le_mul_of_nonneg_left h1 hR0]
    have h4 : (B.card : ℝ) * Θ.card ≤ B.card * (2 * R * Θ1.card) := by linarith
    exact le_of_mul_le_mul_left h4 hBpos
  -- `|Θ| ≥ δ^{-s}/X`, so `Θ₁` has at least two elements
  have hΘbig : X * X * X ≤ Θ.card := by
    have h1 := hΘ.one_le hδ (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
    have hD : ((2 : ℝ) ^ (-(n : ℝ))) ^ s * (2 : ℝ) ^ (s * n) = 1 := by
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add two_pos,
        show -(n : ℝ) * s + s * n = 0 by ring, Real.rpow_zero]
    have h2 : (2 : ℝ) ^ (s * n) ≤ X * Θ.card := by
      have h0 : 0 ≤ (2 : ℝ) ^ (s * n) := by positivity
      calc (2 : ℝ) ^ (s * n) ≤ (2 : ℝ) ^ (s * n) * (X * ((2 : ℝ) ^ (-(n : ℝ))) ^ s * Θ.card) := by
            exact le_mul_of_one_le_right h0 h1
        _ = X * Θ.card * (((2 : ℝ) ^ (-(n : ℝ))) ^ s * (2 : ℝ) ^ (s * n)) := by ring
        _ = X * Θ.card := by rw [hD, mul_one]
    have h3 : X * (X * X * X) ≤ X * Θ.card := by linarith
    exact le_of_mul_le_mul_left h3 hXpos
  have hΘ14 : (4 : ℝ) ≤ Θ1.card := by
    have h0 : (0 : ℝ) ≤ Θ1.card := Nat.cast_nonneg _
    have h1 : 2 * R * Θ1.card ≤ 2 * X * Θ1.card :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    have h2 : X * (X * X) ≤ X * (2 * Θ1.card) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hXpos
    linarith
  have hΘ12 : 2 ≤ Θ1.card := by exact_mod_cast (show (2 : ℝ) ≤ Θ1.card by linarith)
  -- drop the slope `-2^n`
  set Θ2 := Θ1.erase (-(2 : ℤ) ^ n) with hΘ2
  have hΘ2card : Θ1.card ≤ 2 * Θ2.card := by
    have h1 := pred_card_le_card_erase (s := Θ1) (a := -(2 : ℤ) ^ n)
    rw [← hΘ2] at h1
    have h2 := hΘ12
    omega
  have hΘ2Θ : Θ2 ⊆ Θ := (erase_subset _ _).trans (filter_subset _ _)
  have hΘH : ∀ H ⊆ Θ2, Θ2.card ≤ 2 * H.card → (Θ.card : ℝ) ≤ 8 * R * H.card := by
    intro H _ hH
    have : (Θ1.card : ℝ) ≤ 4 * H.card := by exact_mod_cast (by omega : Θ1.card ≤ 4 * H.card)
    calc (Θ.card : ℝ) ≤ 2 * R * Θ1.card := hΘ1card
      _ ≤ 2 * R * (4 * H.card) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 8 * R * H.card := by ring
  have hEdH : ∀ H ⊆ Θ2, Θ2.card ≤ 2 * H.card →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s Y H := by
    intro H hH hHc
    have h1 := hΘH H hH hHc
    have hne : H.Nonempty := by
      rw [← card_pos]
      by_contra h0; push Not at h0
      have : (H.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
      rw [this, mul_zero] at h1
      have := mul_pos (mul_pos hXpos hXpos) hXpos; linarith
    refine (hΘ.subset_dense hδ hXpos.le (hH.trans hΘ2Θ) hne h1).mono_const hδ ?_
    have h8 : 8 * R ≤ X * X * X := by nlinarith
    calc X * (8 * R) ≤ X * (X * X * X) := mul_le_mul_of_nonneg_left h8 hXpos.le
      _ = X * X * X * X := by ring
      _ ≤ Y := hXY
  have hdenseH : ∀ θ ∈ Θ2, (2 : ℝ) ^ (-(ε₀ * n)) * B.card ≤ (os524Fib B Fam θ).card := by
    intro θ hθ
    have h1 := (mem_filter.mp (mem_of_mem_erase hθ)).2
    rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ hYpos]
    have h0 : (0 : ℝ) ≤ (os524Fib B Fam θ).card := Nat.cast_nonneg _
    have h3 : 2 * X ≤ X * X := by nlinarith
    have h2 : 2 * R ≤ Y := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 h0)
  have hregY : OSRegW n t Y B := fun a ha c j =>
    (hreg a ha c j).trans (mul_le_mul_of_nonneg_right hXleY (by positivity))
  have hlowY : (2 : ℝ) ^ (t * n) ≤ Y * B.card :=
    hlow.trans (mul_le_mul_of_nonneg_right hXleY (Nat.cast_nonneg _))
  have hFam' : ∀ p ∈ B, Fam p ⊆ TQ ∧ ∀ U ∈ Fam p, OSSlopeOK n U ∧ osMeets n p U :=
    fun p hp => ⟨(hFam p hp).1, fun U hU => ⟨((hFam p hp).2.1 U hU).1, ((hFam p hp).2.1 U hU).2.1⟩⟩
  have hok2 : ∀ θ ∈ Θ2, OSSlopeOK n (θ, 0) := fun θ hθ => hΘok θ (hΘ2Θ hθ)
  obtain ⟨H, hHsub, hHcard, hHres⟩ : ∃ H ⊆ Θ2, Θ2.card ≤ 2 * H.card ∧
      (H.card : ℝ) * (2 : ℝ) ^ (v * n) ≤ 16 * TQ.card := by
    have hsp := card_filter_add_card_filter_not (s := Θ2) (p := fun θ : ℤ => θ < 0)
    by_cases hc : Θ2.card ≤ 2 * (Θ2.filter fun θ : ℤ => θ < 0).card
    · refine ⟨_, filter_subset _ _, hc, ?_⟩
      refine os_524_half (h49 n hn1) (H := Θ2.filter fun θ : ℤ => θ < 0) Neg.neg
        (fun a _ b _ h => neg_injective h) osSwap osSwap_injective (fun _ => 0) hB
        (fun p hp => osSwap_unit (hB p hp)) hregY.image_swap hlowY ?_
        (hEdH _ (filter_subset _ _) hc).neg ?_
        (fun θ hθ => hdenseH θ (mem_of_mem_filter θ hθ)) hFam'
        (fun θ hθ => hok2 θ (mem_of_mem_filter θ hθ))
      · intro θ hθ
        obtain ⟨hθ2, hθ0⟩ := mem_filter.mp hθ
        have hne : θ ≠ -(2 : ℤ) ^ n := ne_of_mem_erase hθ2
        have h1 := (hok2 θ hθ2).1
        have h2 : -(2 : ℤ) ^ n < θ := lt_of_le_of_ne h1 (Ne.symm hne)
        constructor <;> linarith
      · intro θ _ p
        simp only [osPi, osSwap, side_eq_two_rpow_neg]; push_cast; ring
    · have hc' : Θ2.card ≤ 2 * (Θ2.filter fun θ : ℤ => ¬ θ < 0).card := by omega
      refine ⟨Θ2.filter fun θ : ℤ => ¬ θ < 0, filter_subset _ _, hc', ?_⟩
      refine os_524_half (h49 n hn1) (H := Θ2.filter fun θ : ℤ => ¬ θ < 0) id
        (fun a _ b _ h => h) (osSwapRefl n) (osSwapRefl_injective n)
        (fun θ => θ * (2 : ℝ) ^ (-(n : ℝ)) * ((2 : ℝ) ^ n - 1)) hB
        (fun p hp => osSwapRefl_unit (hB p hp)) hregY.image_refl hlowY ?_
        (by rw [image_id]; exact hEdH _ (filter_subset _ _) hc') ?_
        (fun θ hθ => hdenseH θ (mem_of_mem_filter θ hθ)) hFam'
        (fun θ hθ => hok2 θ (mem_of_mem_filter θ hθ))
      · intro θ hθ
        obtain ⟨hθ2, hθ0⟩ := mem_filter.mp hθ
        exact ⟨by simpa using hθ0, (hok2 θ hθ2).2⟩
      · intro θ _ p
        simp only [osPi, osSwapRefl, side_eq_two_rpow_neg, id]; push_cast; ring
  calc (Θ.card : ℝ) * (2 : ℝ) ^ (v * n) ≤ (8 * R * H.card) * (2 : ℝ) ^ (v * n) :=
        mul_le_mul_of_nonneg_right (hΘH H hHsub hHcard) (by positivity)
    _ = 8 * R * (H.card * (2 : ℝ) ^ (v * n)) := by ring
    _ ≤ 8 * R * (16 * TQ.card) := mul_le_mul_of_nonneg_left hHres (by linarith)
    _ = 128 * R * TQ.card := by ring

end

end Kolmogorov.PointToSet
