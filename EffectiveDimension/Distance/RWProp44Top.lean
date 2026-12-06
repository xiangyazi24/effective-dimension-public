/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangProp44BlockCounting

/-!
# Ren–Wang, Proposition 4.4: the top scale

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 4.4, the estimate of `r` (text l. 573–597).

Levels: `N = N_c + m` is the fine level (`δ = 2^{-N}`), `N_c` the coarse level (`Δ^{n-1}`), `c = 2^a` the
thickness. `rw44_top_sum` bounds the near-incidences `Σ_{T ∈ 𝒯} |cT ∩ P₂|`:

1. thickness `c = 2^a` at level `N` is thickness `6` at level `N' = N - a` (`osNear_ancestor`), with the
   squares of `P₂` grouped into `2^{-N'}`-squares of multiplicity `w ≤ 4^a` and the tubes into ancestors
   (fibres of size `≤ 4^a`);
2. Proposition 2.6 at level `N'` with `S = 2^{m-a}` (`rw_high_low_count`); the low part has thickness
   `(2^a - 5) 2^{m-a}`, which is thickness `2^a` at the coarse level `N_c` (`osNear_ancestor` again), and its
   Gaussian tail is below `2^{-N}` once `14 N ≤ (2^a - 5)²`;
3. the coarse near-incidences of each tube are bounded by the hypothesis `Y` (in the induction: (11) at
   `k = n - 1` times the uniform block size).

`rw44_case_split` is the two-case argument of the paper: either the low term dominates (`r ≲ α`), or the high
term does and then `r X ≤ Z² ≲ β² τ` with `X` the restricted incidences.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

theorem sum_card_filter_swap {A B : Finset (ℤ × ℤ)} (R : ℤ × ℤ → ℤ × ℤ → Prop)
    [∀ p T, Decidable (R p T)] :
    ∑ T ∈ A, (B.filter fun p => R p T).card = ∑ p ∈ B, (A.filter fun T => R p T).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Grouping by ancestors costs at most the fibre size `4^{n-m}`. -/
theorem card_filter_comp_anc_le {m n : ℕ} (A : Finset (ℤ × ℤ)) (φ : ℤ × ℤ → Prop) [DecidablePred φ] :
    (A.filter fun T => φ (osAnc m n T)).card ≤ 4 ^ (n - m) * ((A.image (osAnc m n)).filter φ).card := by
  rw [card_eq_sum_card_fiberwise (f := osAnc m n) (t := (A.image (osAnc m n)).filter φ)
    (fun T hT => mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩)]
  calc ∑ U ∈ (A.image (osAnc m n)).filter φ, ((A.filter fun T => φ (osAnc m n T)).filter
          fun T => osAnc m n T = U).card
      ≤ ∑ _U ∈ (A.image (osAnc m n)).filter φ, 4 ^ (n - m) := sum_le_sum fun U _ =>
        (card_filter_osAnc_eq_le _ U)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- `e^{-c²/20} ≤ 2^{-N}` once `14 N ≤ c²`. -/
theorem exp_neg_sq_div_twenty_le {N c : ℕ} (h : 14 * N ≤ c ^ 2) :
    Real.exp (-((c : ℝ) ^ 2 / 20)) ≤ 1 / 2 ^ N := by
  have hlog := Real.log_two_lt_d9
  have h2 : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [h2, one_div, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  have h' : (14 : ℝ) * N ≤ (c : ℝ) ^ 2 := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- **The top-scale sum.** -/
theorem rw44_top_sum {Nc m a : ℕ} (ham : a ≤ m) (ha5 : 5 ≤ 2 ^ a)
    (htail : 14 * (Nc + m) ≤ (2 ^ a - 5) ^ 2)
    {P2 Tset : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P2, OSUnitCell (Nc + m) p)
    (hT : ∀ T ∈ Tset, OSSlopeOK (Nc + m) T) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ T ∈ Tset, ((P2.filter fun p =>
      osNear Nc (2 ^ a) (osAnc Nc (Nc + m) p) (osAnc Nc (Nc + m) T)).card : ℝ) ≤ Y) :
    (∑ T ∈ Tset, ((P2.filter fun p => osNear (Nc + m) (2 ^ a) p T).card : ℝ)) ≤
      4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m * (Tset.card * Y + P2.card * Tset.card / 2 ^ (Nc + m)) +
        200 * Real.sqrt (2 ^ m * 2 ^ (Nc + m) * P2.card * Tset.card)) := by
  set N := Nc + m with hN
  set N' := Nc + (m - a) with hN'
  have hN'N : N' ≤ N := by omega
  have hNN' : N - N' = a := by omega
  have hNcN' : Nc ≤ N' := by omega
  have hN'Nc : N' - Nc = m - a := by omega
  set anc' := osAnc N' N with hanc'
  set P2a := P2.image anc' with hP2a
  set Ta := Tset.image anc' with hTa
  set w : ℤ × ℤ → ℝ := fun q => ((P2.filter fun p => anc' p = q).card : ℝ) with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => Nat.cast_nonneg _
  have hw4 : ∀ q, w q ≤ 4 ^ a := by
    intro q
    have := card_filter_osAnc_eq_le (m := N') (n := N) P2 q
    rw [hNN'] at this
    simp only [hw]; exact_mod_cast this
  have hP2a : ∀ q ∈ P2a, OSUnitCell N' q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact OSUnitCell_ancestor hN'N (hP p hp)
  have hTa : ∀ U ∈ Ta, OSSlopeOK N' U := by
    intro U hU
    obtain ⟨T, hT', rfl⟩ := mem_image.mp hU
    exact OSSlopeOK_ancestor hN'N (hT T hT')
  -- Σ_{p ∈ P₂} f (p^{N'}) = Σ_q w q f q
  have hcomp : ∀ f : ℤ × ℤ → ℝ, ∑ p ∈ P2, f (anc' p) = ∑ q ∈ P2a, w q * f q := by
    intro f
    rw [sum_comp]
    exact sum_congr rfl fun q _ => by rw [nsmul_eq_mul]
  -- Step 1: thickness `2^a` at level `N` is thickness `6` at level `N'`.
  have hstep1 : ∀ T ∈ Tset, (P2.filter fun p => osNear N (2 ^ a) p T).card ≤
      (P2.filter fun p => osNear N' 6 (anc' p) (anc' T)).card := by
    intro T hT'
    refine card_le_card fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp1, ?_⟩
    have := osNear_ancestor hN'N (K := 2 ^ a) (c := 1) (by rw [hNN', one_mul]) (hP p hp1) (hT T hT') hp2
    exact this
  have hsum1 : (∑ T ∈ Tset, ((P2.filter fun p => osNear N (2 ^ a) p T).card : ℝ)) ≤
      4 ^ a * ∑ q ∈ P2a, w q * ((Ta.filter (osNear N' 6 q)).card : ℝ) := by
    have h1 : ∑ T ∈ Tset, (P2.filter fun p => osNear N (2 ^ a) p T).card ≤
        ∑ T ∈ Tset, (P2.filter fun p => osNear N' 6 (anc' p) (anc' T)).card := sum_le_sum hstep1
    rw [sum_card_filter_swap (fun p T => osNear N' 6 (anc' p) (anc' T))] at h1
    have h2 : ∀ p ∈ P2, (Tset.filter fun T => osNear N' 6 (anc' p) (anc' T)).card ≤
        4 ^ a * (Ta.filter (osNear N' 6 (anc' p))).card := by
      intro p _
      have := card_filter_comp_anc_le (m := N') (n := N) Tset (osNear N' 6 (anc' p))
      rwa [hNN'] at this
    have h3 := h1.trans (sum_le_sum h2)
    rw [← mul_sum] at h3
    have h4 : (∑ T ∈ Tset, ((P2.filter fun p => osNear N (2 ^ a) p T).card : ℝ)) ≤
        4 ^ a * ∑ p ∈ P2, ((Ta.filter (osNear N' 6 (anc' p))).card : ℝ) := by exact_mod_cast h3
    rw [hcomp (fun q => ((Ta.filter (osNear N' 6 q)).card : ℝ))] at h4
    exact h4
  -- Step 2: Proposition 2.6 at level `N'`.
  have hHL := rw_high_low_count (N' := N') (j := m - a) (c' := 2 ^ a - 5) hP2a hw0 hTa
  -- the low part
  have hlow : ∑ q ∈ P2a, w q * ((Ta.filter (osNear N' ((2 ^ a - 5) * 2 ^ (m - a)) q)).card : ℝ) ≤
      Tset.card * Y := by
    have h1 : ∀ q ∈ P2a, (Ta.filter (osNear N' ((2 ^ a - 5) * 2 ^ (m - a)) q)).card ≤
        (Ta.filter fun U => osNear Nc (2 ^ a) (osAnc Nc N' q) (osAnc Nc N' U)).card := by
      intro q hq
      refine card_le_card fun U hU => ?_
      obtain ⟨hU1, hU2⟩ := mem_filter.mp hU
      refine mem_filter.mpr ⟨hU1, ?_⟩
      have := osNear_ancestor hNcN' (K := (2 ^ a - 5) * 2 ^ (m - a)) (c := 2 ^ a - 5)
        (by rw [hN'Nc]) (hP2a q hq) (hTa U hU1) hU2
      have e : 2 ^ a - 5 + 5 = 2 ^ a := by omega
      rwa [e] at this
    have h2 : ∑ q ∈ P2a, w q * ((Ta.filter (osNear N' ((2 ^ a - 5) * 2 ^ (m - a)) q)).card : ℝ) ≤
        ∑ q ∈ P2a, w q * ((Ta.filter fun U =>
          osNear Nc (2 ^ a) (osAnc Nc N' q) (osAnc Nc N' U)).card : ℝ) :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (by exact_mod_cast h1 q hq) (hw0 q)
    rw [← hcomp (fun q => ((Ta.filter fun U =>
      osNear Nc (2 ^ a) (osAnc Nc N' q) (osAnc Nc N' U)).card : ℝ))] at h2
    have h3 : ∑ p ∈ P2, (Ta.filter fun U => osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U)).card =
        ∑ U ∈ Ta, (P2.filter fun p => osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U)).card :=
      (sum_card_filter_swap (fun p U => osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U))).symm
    have h4 : ∀ U ∈ Ta, ((P2.filter fun p =>
        osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U)).card : ℝ) ≤ Y := by
      intro U hU
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hU
      have e : ∀ x, osAnc Nc N' (anc' x) = osAnc Nc N x := fun x => osAnc_comp hNcN' hN'N x
      simp only [e]
      exact hY T hT'
    have h5 : (∑ p ∈ P2, ((Ta.filter fun U =>
        osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U)).card : ℝ)) ≤ Ta.card * Y := by
      have : (∑ p ∈ P2, ((Ta.filter fun U =>
          osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U)).card : ℝ)) =
          ∑ U ∈ Ta, ((P2.filter fun p =>
            osNear Nc (2 ^ a) (osAnc Nc N' (anc' p)) (osAnc Nc N' U)).card : ℝ) := by
        exact_mod_cast h3
      rw [this]
      calc _ ≤ ∑ _U ∈ Ta, Y := sum_le_sum h4
        _ = Ta.card * Y := by rw [sum_const, nsmul_eq_mul]
    have hTaT : (Ta.card : ℝ) ≤ Tset.card := by exact_mod_cast card_image_le
    exact h2.trans (h5.trans (mul_le_mul_of_nonneg_right hTaT hY0))
  -- the tail and the high part
  have hW : ∑ q ∈ P2a, w q = P2.card := by
    have := hcomp (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [← this]
  have hE : Real.exp (-(((2 ^ a - 5 : ℕ) : ℝ) ^ 2 / 20)) ≤ 1 / 2 ^ N :=
    exp_neg_sq_div_twenty_le htail
  have hTaT : (Ta.card : ℝ) ≤ Tset.card := by exact_mod_cast card_image_le
  have htailT : Real.exp (-(((2 ^ a - 5 : ℕ) : ℝ) ^ 2 / 20)) * (∑ q ∈ P2a, w q) * Ta.card ≤
      P2.card * Tset.card / 2 ^ N := by
    rw [hW]
    calc _ ≤ (1 / 2 ^ N : ℝ) * (P2.card : ℝ) * (Tset.card : ℝ) := by gcongr
      _ = _ := by ring
  have hW2 : ∑ q ∈ P2a, w q ^ 2 ≤ 4 ^ a * P2.card := by
    rw [← hW, mul_sum]
    exact sum_le_sum fun q _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hw4 q) (hw0 q)
  have hhigh : Real.sqrt (2 ^ (m - a) * 2 ^ N' * (∑ q ∈ P2a, w q ^ 2) * Ta.card) ≤
      Real.sqrt (2 ^ m * 2 ^ N * P2.card * Tset.card) := by
    apply Real.sqrt_le_sqrt
    have e : (2 : ℝ) ^ (m - a) * 2 ^ N' * 4 ^ a = 2 ^ m * 2 ^ N := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    calc (2 : ℝ) ^ (m - a) * 2 ^ N' * (∑ q ∈ P2a, w q ^ 2) * Ta.card
        ≤ 2 ^ (m - a) * 2 ^ N' * (4 ^ a * P2.card) * Tset.card := by gcongr
      _ = 2 ^ (m - a) * 2 ^ N' * 4 ^ a * P2.card * Tset.card := by ring
      _ = _ := by rw [e]
  have hj : (2 : ℝ) / 2 ^ (m - a) = 2 * 2 ^ a / 2 ^ m := by
    have e : (2 : ℝ) ^ m = 2 ^ (m - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
    rw [e]; field_simp
  have hHL' : ∑ q ∈ P2a, w q * ((Ta.filter (osNear N' 6 q)).card : ℝ) ≤
      Real.exp 54 * (2 * 2 ^ a / 2 ^ m * (Tset.card * Y + P2.card * Tset.card / 2 ^ N) +
        200 * Real.sqrt (2 ^ m * 2 ^ N * P2.card * Tset.card)) := by
    refine hHL.trans ?_
    rw [hj]
    gcongr
  calc _ ≤ _ := hsum1
    _ ≤ 4 ^ a * (Real.exp 54 * (2 * 2 ^ a / 2 ^ m * (Tset.card * Y + P2.card * Tset.card / 2 ^ N) +
        200 * Real.sqrt (2 ^ m * 2 ^ N * P2.card * Tset.card))) := by gcongr
    _ = _ := by ring

/-- **The two cases** for `r`: `r τ ≤ Z`, `X ≤ Z ≤ α τ + β √τ` give `r ≤ 2α + 4β²/X`. -/
theorem rw44_case_split {r Z X τ α β : ℝ} (hτ : 0 < τ) (hX : 0 < X) (hr : r * τ ≤ Z) (hXZ : X ≤ Z)
    (hZ : Z ≤ α * τ + β * Real.sqrt τ) (hα : 0 ≤ α) (hβ : 0 ≤ β) : r ≤ 2 * α + 4 * β ^ 2 / X := by
  have hq : 0 ≤ 4 * β ^ 2 / X := by positivity
  have hsτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  rcases le_total (β * Real.sqrt τ) (α * τ) with h | h
  · have : r * τ ≤ 2 * α * τ := by linarith
    have := le_of_mul_le_mul_right this hτ
    linarith
  · rcases le_or_gt r 0 with hr0 | hr0
    · linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα]
    · have hZ2 : Z ≤ 2 * (β * Real.sqrt τ) := by linarith
      have hZ0 : 0 ≤ Z := le_trans (by positivity) hr
      have h1 : r * τ * X ≤ Z * Z := mul_le_mul hr hXZ hX.le hZ0
      have h2 : Z * Z ≤ 4 * β ^ 2 * τ := by
        have := mul_le_mul hZ2 hZ2 hZ0 (by positivity)
        nlinarith
      have h3 : r * X * τ ≤ 4 * β ^ 2 * τ := by nlinarith
      have h4 : r * X ≤ 4 * β ^ 2 := le_of_mul_le_mul_right h3 hτ
      have h5 : r ≤ 4 * β ^ 2 / X := by rw [le_div_iff₀ hX]; exact h4
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα]

/-- The constant `Γ` of Proposition 4.4 (one factor per scale `Δ`). -/
def rw44Γ (a K : ℕ) : ℝ := 2 ^ 30 * Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8

theorem rw44Γ_ge (a K : ℕ) :
    1 ≤ rw44Γ a K ∧ 3 * 2 ^ a ≤ rw44Γ a K ∧ 64 * ((K : ℝ) + 1) ^ 8 ≤ rw44Γ a K ∧
      128 * ((K : ℝ) + 1) ^ 7 ≤ rw44Γ a K ∧
      3072 * 8 ^ a * Real.exp 54 * ((K : ℝ) + 1) ^ 8 ≤ rw44Γ a K ∧
      960000 * 16 ^ a * Real.exp 108 ≤ rw44Γ a K := by
  have hL : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hL7 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 7 := one_le_pow₀ hL
  have hL8 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 8 := one_le_pow₀ hL
  have h78 : ((K : ℝ) + 1) ^ 7 ≤ ((K : ℝ) + 1) ^ 8 := pow_le_pow_right₀ hL (by norm_num)
  have he1 : (1 : ℝ) ≤ Real.exp 108 := Real.one_le_exp (by norm_num)
  have he54 : Real.exp 54 ≤ Real.exp 108 := Real.exp_le_exp.mpr (by norm_num)
  have h16 : (1 : ℝ) ≤ 16 ^ a := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ a ≤ 16 ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have h8 : (8 : ℝ) ^ a ≤ 16 ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have h80 : (0 : ℝ) ≤ 8 ^ a := by positivity
  have he0 : 0 < Real.exp 54 := Real.exp_pos 54
  unfold rw44Γ
  have hA : (1 : ℝ) ≤ Real.exp 108 * 16 ^ a := one_le_mul_of_one_le_of_one_le he1 h16
  have hB : (1 : ℝ) ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 :=
    one_le_mul_of_one_le_of_one_le hA hL8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have : (2 : ℝ) ^ a ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 := by
      calc (2 : ℝ) ^ a ≤ 16 ^ a := h2
        _ = 1 * 16 ^ a * 1 := by ring
        _ ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 := by gcongr
    nlinarith
  · have : ((K : ℝ) + 1) ^ 8 ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 := by nlinarith
    nlinarith
  · have : ((K : ℝ) + 1) ^ 7 ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 := by nlinarith
    nlinarith
  · have : 8 ^ a * Real.exp 54 * ((K : ℝ) + 1) ^ 8 ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 := by
      have : (8 : ℝ) ^ a * Real.exp 54 ≤ Real.exp 108 * 16 ^ a := by
        calc (8 : ℝ) ^ a * Real.exp 54 ≤ 16 ^ a * Real.exp 108 := by gcongr
          _ = _ := by ring
      gcongr
    nlinarith
  · have : 16 ^ a * Real.exp 108 ≤ Real.exp 108 * 16 ^ a * ((K : ℝ) + 1) ^ 8 := by
      have h0 : (0 : ℝ) ≤ Real.exp 108 * 16 ^ a := by positivity
      nlinarith
    nlinarith

private theorem rw44_mass_product {N : ℕ} {s t C0 P M : ℝ}
    (hst : 2 ≤ s + t)
    (hP : (2 : ℝ) ^ (t * (N : ℝ)) ≤ C0 * P)
    (hM : (2 : ℝ) ^ (s * (N : ℝ)) ≤ C0 * M) :
    (2 : ℝ) ^ N * 2 ^ N ≤ C0 ^ 2 * (P * M) := by
  have e : (2 : ℝ) ^ (t * (N : ℝ)) * 2 ^ (s * (N : ℝ)) = 2 ^ ((s + t) * N) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h1 : (2 : ℝ) ^ (2 * (N : ℝ)) ≤ 2 ^ ((s + t) * N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg N))
  have h2 : (2 : ℝ) ^ (2 * (N : ℝ)) = 2 ^ N * 2 ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have h3 := mul_le_mul hP hM (by positivity)
    (le_trans (by positivity : 0 ≤ (2 : ℝ) ^ (t * (N : ℝ))) hP)
  rw [e] at h3
  rw [← h2]
  calc _ ≤ _ := h1
    _ ≤ C0 * P * (C0 * M) := h3
    _ = _ := by ring

private theorem rw44_three_terms {a n : ℕ} {L Γ A Bq u v w : ℝ}
    (hL1 : 1 ≤ L) (hΓ1 : 1 ≤ Γ) (hA0 : 0 ≤ A) (hBq0 : 0 ≤ Bq)
    (hΓ4 : A ≤ Γ ^ n)
    (hΓ5 : 3072 * 8 ^ a * Real.exp 54 * L ^ 8 ≤ Γ)
    (hΓ6 : 960000 * 16 ^ a * Real.exp 108 ≤ Γ)
    (hu : u = 1024 * 8 ^ a * Real.exp 54 * L ^ 8 * Γ ^ n * Bq)
    (hv : v ≤ 8 * 8 ^ a * Real.exp 54 * Bq)
    (hw : w ≤ 320000 * 16 ^ a * Real.exp 108 * A * Bq) :
    u + v + w ≤ Γ ^ (n + 1) * Bq := by
  have hΓ0 : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ1
  have hΓn : 1 ≤ Γ ^ n := one_le_pow₀ hΓ1
  have i1 : 1024 * 8 ^ a * Real.exp 54 * L ^ 8 * Γ ^ n * Bq ≤ Γ ^ (n + 1) * Bq / 3 := by
    rw [pow_succ]
    have : 1024 * 8 ^ a * Real.exp 54 * L ^ 8 ≤ Γ / 3 := by linarith only [hΓ5]
    calc 1024 * 8 ^ a * Real.exp 54 * L ^ 8 * Γ ^ n * Bq ≤ Γ / 3 * Γ ^ n * Bq := by gcongr
      _ = Γ ^ n * Γ * Bq / 3 := by ring
  have i2 : 8 * 8 ^ a * Real.exp 54 * Bq ≤ Γ ^ (n + 1) * Bq / 3 := by
    rw [pow_succ]
    have hL8 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ hL1
    have h0 : (0 : ℝ) ≤ 8 ^ a * Real.exp 54 := by positivity
    have a1 : 8 ^ a * Real.exp 54 ≤ 8 ^ a * Real.exp 54 * L ^ 8 := le_mul_of_one_le_right h0 hL8
    have a2 : Γ ≤ Γ ^ n * Γ := le_mul_of_one_le_left hΓ0.le hΓn
    have : 8 * 8 ^ a * Real.exp 54 ≤ Γ ^ n * Γ / 3 := by linarith only [a1, a2, hΓ5, h0]
    calc 8 * 8 ^ a * Real.exp 54 * Bq ≤ Γ ^ n * Γ / 3 * Bq := by gcongr
      _ = Γ ^ n * Γ * Bq / 3 := by ring
  have i3 : 320000 * 16 ^ a * Real.exp 108 * A * Bq ≤ Γ ^ (n + 1) * Bq / 3 := by
    rw [pow_succ]
    have : 320000 * 16 ^ a * Real.exp 108 ≤ Γ / 3 := by linarith only [hΓ6]
    have h1 : 320000 * 16 ^ a * Real.exp 108 * A ≤ Γ / 3 * Γ ^ n :=
      mul_le_mul this hΓ4 hA0 (by positivity)
    calc 320000 * 16 ^ a * Real.exp 108 * A * Bq ≤ Γ / 3 * Γ ^ n * Bq := by gcongr
      _ = Γ ^ n * Γ * Bq / 3 := by ring
  linarith only [hu, hv, hw, i1, i2, i3]

private theorem rw44_scalar_bound {Nc m a n : ℕ} {L Γ C0 π2 P M : ℝ}
    (hL1 : 1 ≤ L) (hΓ1 : 1 ≤ Γ) (hC0 : 1 ≤ C0) (hπ20 : 0 ≤ π2)
    (hP0pos : 0 < P) (hM0pos : 0 < M)
    (hΓ4 : 128 * L ^ 7 ≤ Γ)
    (hΓ5 : 3072 * 8 ^ a * Real.exp 54 * L ^ 8 ≤ Γ)
    (hΓ6 : 960000 * 16 ^ a * Real.exp 108 ≤ Γ)
    (hPM : (2 : ℝ) ^ (Nc + m) * 2 ^ (Nc + m) ≤ C0 ^ 2 * (P * M)) :
    2 * (2 * (4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) *
      (128 * L ^ 8 * Γ ^ n * C0 ^ 2 * 2 ^ m * π2 / 2 ^ Nc + π2 / 2 ^ (Nc + m))) +
      4 * (4 ^ a * Real.exp 54 * 200 * Real.sqrt (2 ^ m * 2 ^ (Nc + m) * π2)) ^ 2 /
        (P * M / (128 * L ^ 7) ^ n)) ≤
      Γ ^ (n + 1) * (C0 ^ 2 * 2 ^ m * π2 / 2 ^ (Nc + m)) := by
  set N := Nc + m with hN
  set A := (128 * L ^ 7) ^ n with hA
  have hA0 : 0 < A := by positivity
  set X := P * M / A with hXdef
  set Y : ℝ := 128 * L ^ 8 * Γ ^ n * C0 ^ 2 * 2 ^ m * π2 / 2 ^ Nc with hYdef
  set α := 4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * (Y + π2 / 2 ^ N) with hα
  set β := 4 ^ a * Real.exp 54 * 200 * Real.sqrt (2 ^ m * 2 ^ N * π2) with hβ
  -- the three terms
  set Bq := C0 ^ 2 * 2 ^ m * π2 / 2 ^ N with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  have h2N : (2 : ℝ) ^ N = 2 ^ Nc * 2 ^ m := by rw [hN, pow_add]
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hC02 : (1 : ℝ) ≤ C0 ^ 2 := one_le_pow₀ hC0
  have h84 : (8 : ℝ) ^ a = 4 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  have hT1 : 4 * (4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * Y) =
      1024 * 8 ^ a * Real.exp 54 * L ^ 8 * Γ ^ n * Bq := by
    rw [hYdef, hBq, h84, h2N]; field_simp; ring
  have hT2 : 4 * (4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * (π2 / 2 ^ N)) ≤
      8 * 8 ^ a * Real.exp 54 * Bq := by
    rw [hBq, h84]
    have e : 4 * (4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * (π2 / 2 ^ N)) =
        8 * (4 ^ a * 2 ^ a) * Real.exp 54 * (π2 / 2 ^ N) * (1 / 2 ^ m) := by ring
    rw [e]
    have e2 : 8 * (4 ^ a * 2 ^ a) * Real.exp 54 * (C0 ^ 2 * 2 ^ m * π2 / 2 ^ N) =
        8 * (4 ^ a * 2 ^ a) * Real.exp 54 * (π2 / 2 ^ N) * (C0 ^ 2 * 2 ^ m) := by ring
    rw [e2]
    have h1 : 1 / (2 : ℝ) ^ m ≤ C0 ^ 2 * 2 ^ m := by
      have a1 : 1 / (2 : ℝ) ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact h2m
      exact a1.trans (one_le_mul_of_one_le_of_one_le hC02 h2m)
    have h0 : (0 : ℝ) ≤ 8 * (4 ^ a * 2 ^ a) * Real.exp 54 * (π2 / 2 ^ N) := by positivity
    exact mul_le_mul_of_nonneg_left h1 h0
  have hβ2 : β ^ 2 = 16 ^ a * Real.exp 108 * 40000 * (2 ^ m * 2 ^ N * π2) := by
    have he : Real.exp 54 ^ 2 = Real.exp 108 := by rw [← Real.exp_nat_mul]; norm_num
    have h16 : ((4 : ℝ) ^ a) ^ 2 = 16 ^ a := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hβ, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, he, h16]
    ring
  have hT3 : 8 * β ^ 2 / X ≤ 320000 * 16 ^ a * Real.exp 108 * A * Bq := by
    rw [hβ2, hXdef, hBq]
    have hPM0 : 0 < P * M := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e : 320000 * 16 ^ a * Real.exp 108 * A * (C0 ^ 2 * 2 ^ m * π2 / 2 ^ N) *
        (P * M / A) = 320000 * 16 ^ a * Real.exp 108 * (2 ^ m * π2) *
          (C0 ^ 2 * (P * M)) / 2 ^ N := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have hK : (0 : ℝ) ≤ 320000 * 16 ^ a * Real.exp 108 * (2 ^ m * π2) := by positivity
    calc 8 * (16 ^ a * Real.exp 108 * 40000 * (2 ^ m * 2 ^ N * π2)) * 2 ^ N
        = 320000 * 16 ^ a * Real.exp 108 * (2 ^ m * π2) * (2 ^ N * 2 ^ N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPM hK
  have e : 2 * (2 * α + 4 * β ^ 2 / X) =
        4 * (4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * Y) +
          4 * (4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * (π2 / 2 ^ N)) + 8 * β ^ 2 / X := by
    rw [hα]; ring
  rw [e]
  exact rw44_three_terms hL1 hΓ1 hA0.le hBq0
    (pow_le_pow_left₀ (by positivity) hΓ4 n) hΓ5 hΓ6 hT1 hT2 hT3

/-- **The top-scale estimate of `r`** ((10) at `k = n`), from `rw44_top_sum` and `rw44_case_split`. -/
theorem rw44_top_bound {Nc m a K n : ℕ} (ham : a ≤ m) (ha5 : 5 ≤ 2 ^ a)
    (htail : 14 * (Nc + m) ≤ (2 ^ a - 5) ^ 2) {s t C0 : ℝ} (hst : 2 ≤ s + t) (hC0 : 1 ≤ C0)
    {P0 P2 Tset : Finset (ℤ × ℤ)} {M0 : ℕ}
    (hP0 : (2 : ℝ) ^ (t * ((Nc + m : ℕ) : ℝ)) ≤ C0 * P0.card)
    (hM0 : (2 : ℝ) ^ (s * ((Nc + m : ℕ) : ℝ)) ≤ C0 * M0)
    (hP : ∀ p ∈ P2, OSUnitCell (Nc + m) p) (hT : ∀ T ∈ Tset, OSSlopeOK (Nc + m) T)
    (hTne : Tset.Nonempty)
    (hY : ∀ T ∈ Tset, ((P2.filter fun p =>
      osNear Nc (2 ^ a) (osAnc Nc (Nc + m) p) (osAnc Nc (Nc + m) T)).card : ℝ) ≤
        128 * ((K : ℝ) + 1) ^ 8 * rw44Γ a K ^ n * C0 ^ 2 * 2 ^ m * P2.card / 2 ^ Nc)
    {r : ℕ} (hr : ∀ T ∈ Tset, r ≤ (P2.filter fun p => osNear (Nc + m) (2 ^ a) p T).card)
    (hX : (P0.card : ℝ) * M0 ≤ (128 * ((K : ℝ) + 1) ^ 7) ^ n *
      ∑ T ∈ Tset, ((P2.filter fun p => osNear (Nc + m) (2 ^ a) p T).card : ℝ)) :
    2 * (r : ℝ) ≤ rw44Γ a K ^ (n + 1) * C0 ^ 2 * 2 ^ m * P2.card / 2 ^ (Nc + m) := by
  obtain ⟨hΓ1, -, -, hΓ4, hΓ5, hΓ6⟩ := rw44Γ_ge a K
  set N := Nc + m with hN
  set Γ := rw44Γ a K with hΓ
  set L : ℝ := (K : ℝ) + 1 with hL
  have hL1 : (1 : ℝ) ≤ L := by rw [hL]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hΓ0 : 0 < Γ := by linarith
  set Y : ℝ := 128 * L ^ 8 * Γ ^ n * C0 ^ 2 * 2 ^ m * P2.card / 2 ^ Nc with hYdef
  have hY0 : 0 ≤ Y := by positivity
  set Z := ∑ T ∈ Tset, ((P2.filter fun p => osNear N (2 ^ a) p T).card : ℝ) with hZ
  set τ : ℝ := (Tset.card : ℝ) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; exact_mod_cast hTne.card_pos
  have hZs := rw44_top_sum ham ha5 htail hP hT hY0 hY
  set π2 : ℝ := (P2.card : ℝ) with hπ2
  have hπ20 : 0 ≤ π2 := Nat.cast_nonneg _
  set α := 4 ^ a * Real.exp 54 * (2 * 2 ^ a / 2 ^ m) * (Y + π2 / 2 ^ N) with hα
  set β := 4 ^ a * Real.exp 54 * 200 * Real.sqrt (2 ^ m * 2 ^ N * π2) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hZ' : Z ≤ α * τ + β * Real.sqrt τ := by
    refine hZs.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity) τ, hα, hβ]
    ring
  -- the restricted incidences
  have hP0pos : (0 : ℝ) < P0.card := by
    have : (0 : ℝ) < C0 * P0.card := lt_of_lt_of_le (by positivity) hP0
    by_contra h; push Not at h
    have : C0 * P0.card ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hM0pos : (0 : ℝ) < M0 := by
    have : (0 : ℝ) < C0 * M0 := lt_of_lt_of_le (by positivity) hM0
    by_contra h; push Not at h
    have : C0 * M0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  set A := (128 * L ^ 7) ^ n with hA
  have hA0 : 0 < A := by positivity
  set X := (P0.card : ℝ) * M0 / A with hXdef
  have hX0 : 0 < X := by positivity
  have hXZ : X ≤ Z := by
    rw [hXdef, div_le_iff₀ hA0]
    calc (P0.card : ℝ) * M0 ≤ A * Z := hX
      _ = Z * A := mul_comm _ _
  have hrZ : (r : ℝ) * τ ≤ Z := by
    have : ∑ _T ∈ Tset, (r : ℝ) ≤ Z := sum_le_sum fun T hT' => by exact_mod_cast hr T hT'
    rwa [sum_const, nsmul_eq_mul, mul_comm] at this
  have hcase := rw44_case_split hτ0 hX0 hrZ hXZ hZ' hα0 hβ0
  have hPM := rw44_mass_product hst hP0 hM0
  have hfin : 2 * (2 * α + 4 * β ^ 2 / X) ≤
      Γ ^ (n + 1) * (C0 ^ 2 * 2 ^ m * π2 / 2 ^ N) :=
    rw44_scalar_bound (n := n) hL1 hΓ1 hC0 hπ20 hP0pos hM0pos hΓ4 hΓ5 hΓ6 hPM
  calc
    2 * (r : ℝ) ≤ 2 * (2 * α + 4 * β ^ 2 / X) :=
      mul_le_mul_of_nonneg_left hcase (by norm_num)
    _ ≤ _ := hfin
    _ = _ := by ring

end

end Kolmogorov.PointToSet
