/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWProp44Top

/-!
# Ren–Wang, Proposition 4.4: the case `s + t ≥ 2`

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Proposition 4.4 with its proof (text l. 522–600).

Encoding: `Δ = 2^{-m}`, `δ = Δ^n = 2^{-mn}`; squares and tubes as in `RWTwoScale`; `|P₀|, |T₀| ≤ 2^K`,
`L = K + 1`; the thickness `6` of the paper is replaced by `c = 2^a` (a larger thickness, so a stronger
conclusion), where `14 m n ≤ (2^a - 5)²` makes the Gaussian tail of Proposition 2.6 negligible, i.e.
`c ≈ (log δ^{-1})^{1/2}`. The `⪅_{δ,ε}` losses of the paper become the explicit constants
`Γ = 2^{30} e^{108} 16^a L^8` per scale (`rw44Γ`) and `(128 L^7)^{n-1}` for the refinement.

`rw_prop_44`: for a `(δ, s, C₀, M₀)`-nice configuration `(P₀, T₀)` with `P₀` a `(δ, t, C₀)`-set, `s ≤ 1`,
`s + t ≥ 2`, there is a refinement `(P, T)` (`P ⊆ P₀`, `T(p) ⊆ T₀(p)`,
`|P₀| M₀ ≤ (128 L^7)^{n-1} Σ_{p ∈ P} |T(p)|`) such that for every `1 ≤ k ≤ n`, `w = Δ^k` and every tube `T`
of the refinement,
  `|c(T^w) ∩ D_w(P)| ≤ Γ^n C₀² Δ^{-1} |P|_w w`                                                  ((10))
(the paper's `w^{1-ε}` is `w` here: the `ε` only absorbs the per-scale constants).

The proof is the paper's induction on `n`: Proposition 4.3 (`rw_prop_43`) at `Δ^{n-1}`, the induction
hypothesis on the coarse configuration (a `(Δ^{n-1}, t, 8L⁴C₀)`-set by `nonconc_coarse_of_blocks`), the
covering (12) (`rw_prop_43_cover`), the pigeonhole on `r`, and the top-scale estimate `rw44_top_bound`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- Counting fine squares of uniform blocks through their coarse squares. -/
theorem rw44_block_count {Nc N k0 : ℕ} {Qc : Finset (ℤ × ℤ)} {Pb : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hPb : ∀ Q ∈ Qc, ∀ p ∈ Pb Q, osAnc Nc N p = Q) (hk : ∀ Q ∈ Qc, (Pb Q).card < 2 * 2 ^ k0)
    (φ : ℤ × ℤ → Prop) [DecidablePred φ] :
    ((Qc.biUnion Pb).filter fun p => φ (osAnc Nc N p)).card ≤ 2 * 2 ^ k0 * (Qc.filter φ).card := by
  have hsub : (Qc.biUnion Pb).filter (fun p => φ (osAnc Nc N p)) ⊆ (Qc.filter φ).biUnion Pb := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp hp1
    refine mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨hQ, ?_⟩, hpQ⟩
    rwa [hPb Q hQ p hpQ] at hp2
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ Q ∈ Qc.filter φ, (Pb Q).card ≤ ∑ _Q ∈ Qc.filter φ, 2 * 2 ^ k0 :=
        sum_le_sum fun Q hQ => (hk Q (mem_filter.mp hQ).1).le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Uniform blocks: `2^k |Q_c| ≤ |⋃ P̄_Q|`. -/
theorem rw44_block_mass {Nc N k0 : ℕ} {Qc : Finset (ℤ × ℤ)} {Pb : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hPb : ∀ Q ∈ Qc, ∀ p ∈ Pb Q, osAnc Nc N p = Q) (hk : ∀ Q ∈ Qc, 2 ^ k0 ≤ (Pb Q).card) :
    2 ^ k0 * Qc.card ≤ (Qc.biUnion Pb).card := by
  have hdisj : (Qc : Set (ℤ × ℤ)).PairwiseDisjoint Pb := by
    intro Q hQ Q' hQ' hne
    refine disjoint_left.mpr fun p hp hp' => hne ?_
    rw [← hPb Q hQ p hp, ← hPb Q' hQ' p hp']
  rw [card_biUnion hdisj]
  calc 2 ^ k0 * Qc.card = ∑ _Q ∈ Qc, 2 ^ k0 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum hk

private theorem rw44_base_bound {m a K : ℕ} {t C0 : ℝ} {P0 : Finset (ℤ × ℤ)}
    (ht1 : 1 ≤ t) (hΓ2 : 3 * 2 ^ a ≤ rw44Γ a K) (hC0 : 1 ≤ C0)
    (hPu : ∀ p ∈ P0, OSUnitCell m p) (hPnc : IsDyadicNonconcentrated m t C0 P0)
    (T : ℤ × ℤ) :
    ((P0.filter fun q => osNear m (2 ^ a) q T).card : ℝ) ≤
      rw44Γ a K ^ 1 * C0 ^ 2 * 2 ^ m * P0.card / 2 ^ m := by
  have h1 := card_filter_osNear_le (c := 2 ^ a) hPu T
  have h2 := hPnc.two_rpow_le
  have h3 : (2 : ℝ) ^ m ≤ 2 ^ (t * (m : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_left (Nat.cast_nonneg m) ht1)
  have h4 : ((2 * 2 ^ a + 1 : ℕ) : ℝ) ≤ rw44Γ a K := by
    push_cast
    have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    linarith
  have hP0 : (0 : ℝ) ≤ P0.card := Nat.cast_nonneg _
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc (((P0.filter fun q => osNear m (2 ^ a) q T).card : ℕ) : ℝ)
      ≤ (((2 * 2 ^ a + 1) * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((2 * 2 ^ a + 1 : ℕ) : ℝ) * 2 ^ m := by push_cast; ring
    _ ≤ rw44Γ a K * (C0 * P0.card) :=
        mul_le_mul h4 (h3.trans h2) h2m.le
          (le_trans (Nat.cast_nonneg _) h4)
    _ ≤ rw44Γ a K * (C0 ^ 2 * P0.card) := by
        have hC : C0 ≤ C0 ^ 2 := by
          rw [pow_two]
          exact le_mul_of_one_le_left (le_trans zero_le_one hC0) hC0
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hP0)
          (le_trans (Nat.cast_nonneg _) h4)
    _ = rw44Γ a K ^ 1 * C0 ^ 2 * 2 ^ m * P0.card / 2 ^ m := by
        field_simp

private theorem rw44_mass_product {L P M Q B H D S R : ℝ} {n : ℕ}
    {k0 : ℕ} (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hmass : P ≤ 2 * L ^ 4 * B)
    (hB : B ≤ Q * (2 * 2 ^ k0))
    (hM2k : M * 2 ^ k0 ≤ 32 * L ^ 2 * H * D)
    (hc : Q * D ≤ (128 * L ^ 7) ^ (n - 1) * S)
    (hcov : H * S ≤ R) :
    P * M ≤ 128 * L ^ 6 * (128 * L ^ 7) ^ (n - 1) * R := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  calc P * M ≤ 2 * L ^ 4 * (Q * (2 * 2 ^ k0)) * M := by
        exact mul_le_mul_of_nonneg_right
          (hmass.trans (mul_le_mul_of_nonneg_left hB (by positivity))) hM
    _ = 4 * L ^ 4 * Q * (M * 2 ^ k0) := by ring
    _ ≤ 4 * L ^ 4 * Q * (32 * L ^ 2 * H * D) :=
        mul_le_mul_of_nonneg_left hM2k (by positivity)
    _ = 128 * L ^ 6 * H * (Q * D) := by ring
    _ ≤ 128 * L ^ 6 * H * ((128 * L ^ 7) ^ (n - 1) * S) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 128 * L ^ 6 * (128 * L ^ 7) ^ (n - 1) * (H * S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcov (by positivity)

private theorem rw44_lift_block_bound {Γ L C X Q P : ℝ} {n m Nc k0 : ℕ}
    (hΓ : 1 ≤ Γ) (hL : 1 ≤ L)
    (h : X ≤ Γ ^ n * (8 * L ^ 4 * C) ^ 2 * 2 ^ m * Q / 2 ^ Nc)
    (hblk : (2 : ℝ) ^ k0 * Q ≤ P) :
    2 * 2 ^ k0 * X ≤ 128 * L ^ 8 * Γ ^ n * C ^ 2 * 2 ^ m * P / 2 ^ Nc := by
  have hΓ0 : 0 ≤ Γ := le_trans zero_le_one hΓ
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  calc 2 * 2 ^ k0 * X
      ≤ 2 * 2 ^ k0 * (Γ ^ n * (8 * L ^ 4 * C) ^ 2 * 2 ^ m * Q / 2 ^ Nc) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 128 * L ^ 8 * Γ ^ n * C ^ 2 * 2 ^ m * (2 ^ k0 * Q) / 2 ^ Nc := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hblk (by positivity)) (by positivity)

private theorem rw44_coarse_constant {Γ L C X : ℝ} {n m d : ℕ}
    (hΓ : 1 ≤ Γ) (hbig : 64 * L ^ 8 ≤ Γ) (hX : 0 ≤ X) :
    Γ ^ n * (8 * L ^ 4 * C) ^ 2 * 2 ^ m * X / 2 ^ d ≤
      Γ ^ (n + 1) * C ^ 2 * 2 ^ m * X / 2 ^ d := by
  have hΓ0 : 0 ≤ Γ := le_trans zero_le_one hΓ
  have e1 : Γ ^ n * (8 * L ^ 4 * C) ^ 2 * 2 ^ m * X / 2 ^ d =
      Γ ^ n * (64 * L ^ 8) * C ^ 2 * (2 ^ m * X / 2 ^ d) := by ring
  have e2 : Γ ^ (n + 1) * C ^ 2 * 2 ^ m * X / 2 ^ d =
      Γ ^ n * Γ * C ^ 2 * (2 ^ m * X / 2 ^ d) := by rw [pow_succ]; ring
  rw [e1, e2]
  gcongr

private theorem rw44_block_image {d Nc N : ℕ} {Qc : Finset (ℤ × ℤ)}
    {Pb : ℤ × ℤ → Finset (ℤ × ℤ)} (hd : d ≤ Nc) (hNcN : Nc ≤ N)
    (hPb : ∀ Q ∈ Qc, ∀ p ∈ Pb Q, osAnc Nc N p = Q)
    (hne : ∀ Q ∈ Qc, (Pb Q).Nonempty) :
    (Qc.biUnion Pb).image (osAnc d N) = Qc.image (osAnc d Nc) := by
  ext q
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp hp
    refine ⟨Q, hQ, ?_⟩
    rw [← hPb Q hQ p hpQ, osAnc_comp hd hNcN]
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, hp⟩ := hne Q hQ
    refine ⟨p, mem_biUnion.mpr ⟨Q, hQ, hp⟩, ?_⟩
    rw [← osAnc_comp hd hNcN p, hPb Q hQ p hp]

private theorem rw44_richness_class {N a K : ℕ} {P : Finset (ℤ × ℤ)}
    (T2 : ℤ × ℤ → Finset (ℤ × ℤ)) (hPK : P.card ≤ 2 ^ K)
    (hgeom : ∀ p ∈ P, ∀ T ∈ T2 p, osNear N (2 ^ a) p T) :
    ∃ i : ℕ, ∃ U : Finset (ℤ × ℤ), U ⊆ P.biUnion T2 ∧
      (∑ p ∈ P, (T2 p).card) ≤ (K + 1) * ∑ p ∈ P, ((T2 p).filter (· ∈ U)).card ∧
      (∀ T ∈ U, 2 ^ i ≤ (P.filter fun p => osNear N (2 ^ a) p T).card ∧
        (P.filter fun p => osNear N (2 ^ a) p T).card ≤ 2 * 2 ^ i) ∧
      (∑ p ∈ P, ((T2 p).filter (· ∈ U)).card) ≤
        ∑ T ∈ U, (P.filter fun p => osNear N (2 ^ a) p T).card := by
  set 𝒯2 := P.biUnion T2
  set rT : ℤ × ℤ → ℕ := fun T => (P.filter fun p => osNear N (2 ^ a) p T).card
  set wt : ℤ × ℤ → ℕ := fun T => (P.filter fun p => T ∈ T2 p).card with hwt
  have hwr : ∀ T, wt T ≤ rT T := fun T => card_le_card fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp1, (hgeom p hp1 T hp2)⟩
  have hrT1 : ∀ T ∈ 𝒯2, 1 ≤ rT T := by
    intro T hT
    obtain ⟨p, hp, hpT⟩ := mem_biUnion.mp hT
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, (hgeom p hp T hpT)⟩⟩
  have hrTK : ∀ T ∈ 𝒯2, Nat.log 2 (rT T) ≤ K := fun T _ => log_two_le_of_le_two_pow
    ((card_le_card (filter_subset _ _)).trans hPK)
  obtain ⟨i, -, hi⟩ := exists_large_weighted_class 𝒯2 wt (fun T => Nat.log 2 (rT T)) K hrTK
  set 𝒯 := 𝒯2.filter (fun T => Nat.log 2 (rT T) = i) with h𝒯
  set Tf : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (T2 p).filter (· ∈ 𝒯) with hTf
  have hwt2 : ∑ T ∈ 𝒯2, wt T = ∑ p ∈ P, (T2 p).card := by
    rw [hwt, sum_card_filter_swap (fun p T => T ∈ T2 p)]
    refine sum_congr rfl fun p hp => ?_
    rw [filter_mem_eq_inter, inter_eq_right.mpr (subset_biUnion_of_mem T2 hp)]
  have hwtT : ∑ T ∈ 𝒯, wt T = ∑ p ∈ P, (Tf p).card := by
    rw [hwt, sum_card_filter_swap (fun p T => T ∈ T2 p)]
    refine sum_congr rfl fun p _ => ?_
    congr 1
    ext T
    simp only [hTf, mem_filter]
    tauto
  refine ⟨i, 𝒯, filter_subset _ _, ?_, ?_, ?_⟩
  · rw [← hwt2, ← hwtT]
    exact hi
  · intro T hT
    have hT' := mem_filter.mp hT
    have hb := pow_log_bounds (Nat.one_le_iff_ne_zero.mp (hrT1 T hT'.1))
    rw [hT'.2] at hb
    exact ⟨hb.1, hb.2.le⟩
  · rw [← hwtT]
    exact sum_le_sum fun T _ => hwr T

private theorem rw44_pigeonhole_mass {L A B C : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hA : A ≤ 128 * L ^ 6 * (128 * L ^ 7) ^ (n - 1) * B)
    (hB : B ≤ L * C) : A ≤ (128 * L ^ 7) ^ n * C := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have e : (128 * L ^ 7) ^ n = 128 * L ^ 6 * (128 * L ^ 7) ^ (n - 1) * L := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [e]
  exact hA.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring))

private theorem rw44_top_coarse_count {Nc N a K n m k0 : ℕ} {C L : ℝ}
    {Qc : Finset (ℤ × ℤ)} {Pb : ℤ × ℤ → Finset (ℤ × ℤ)} {T : ℤ × ℤ}
    (hΓ : 1 ≤ rw44Γ a K) (hL : 1 ≤ L)
    (hPb : ∀ Q ∈ Qc, ∀ p ∈ Pb Q, osAnc Nc N p = Q)
    (hlo : ∀ Q ∈ Qc, 2 ^ k0 ≤ (Pb Q).card)
    (hhi : ∀ Q ∈ Qc, (Pb Q).card < 2 * 2 ^ k0)
    (h : ((Qc.filter fun Q => osNear Nc (2 ^ a) Q (osAnc Nc N T)).card : ℝ) ≤
        rw44Γ a K ^ n * (8 * L ^ 4 * C) ^ 2 * 2 ^ m * Qc.card / 2 ^ Nc) :
    (((Qc.biUnion Pb).filter fun q => osNear Nc (2 ^ a) (osAnc Nc N q)
        (osAnc Nc N T)).card : ℝ) ≤
        128 * L ^ 8 * rw44Γ a K ^ n * C ^ 2 * 2 ^ m * (Qc.biUnion Pb).card / 2 ^ Nc := by
  have hcnt := rw44_block_count hPb hhi (fun Q => osNear Nc (2 ^ a) Q (osAnc Nc N T))
  have hblk := rw44_block_mass hPb hlo
  have hcnt' : (((Qc.biUnion Pb).filter fun q => osNear Nc (2 ^ a) (osAnc Nc N q)
      (osAnc Nc N T)).card : ℝ) ≤
      2 * 2 ^ k0 * ((Qc.filter fun Q => osNear Nc (2 ^ a) Q (osAnc Nc N T)).card : ℝ) := by
    exact_mod_cast hcnt
  have hblk' : (2 : ℝ) ^ k0 * Qc.card ≤ (Qc.biUnion Pb).card := by exact_mod_cast hblk
  exact hcnt'.trans (rw44_lift_block_bound hΓ hL h hblk')

/-- **Ren–Wang, Proposition 4.4** (with explicit losses). -/
theorem rw_prop_44 {m a K : ℕ} (ham : a ≤ m) (ha5 : 5 ≤ 2 ^ a) {s t : ℝ} (hs1 : s ≤ 1)
    (hst : 2 ≤ s + t) :
    ∀ n : ℕ, 1 ≤ n → 14 * (m * n) ≤ (2 ^ a - 5) ^ 2 →
    ∀ (C0 : ℝ) (M0 : ℕ) (P0 T0 : Finset (ℤ × ℤ)) (T0f : ℤ × ℤ → Finset (ℤ × ℤ)),
    (∀ p ∈ P0, OSUnitCell (m * n) p) → IsDyadicNonconcentrated (m * n) t C0 P0 →
    (∀ p ∈ P0, T0f p ⊆ T0 ∧ IsDyadicNonconcentrated (m * n) s C0 (T0f p) ∧ (T0f p).card = M0 ∧
      ∀ T ∈ T0f p, OSSlopeOK (m * n) T ∧ osMeets (m * n) p T) →
    P0.card ≤ 2 ^ K → T0.card ≤ 2 ^ K →
    ∃ P ⊆ P0, ∃ Tf : ℤ × ℤ → Finset (ℤ × ℤ), (∀ p ∈ P, Tf p ⊆ T0f p) ∧
      (P0.card : ℝ) * M0 ≤ (128 * ((K : ℝ) + 1) ^ 7) ^ (n - 1) * ∑ p ∈ P, ((Tf p).card : ℝ) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ P, ∀ T ∈ Tf p,
        (((P.image (osAnc (m * k) (m * n))).filter
            (fun q => osNear (m * k) (2 ^ a) q (osAnc (m * k) (m * n) T))).card : ℝ) ≤
          rw44Γ a K ^ n * C0 ^ 2 * 2 ^ m * (P.image (osAnc (m * k) (m * n))).card /
            2 ^ (m * k) := by
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨hΓ1, hΓ2, hΓ3, hΓ4, -, -⟩ := rw44Γ_ge a K
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _ C0 M0 P0 T0 T0f hPu hPnc hT0f _ _
    rw [mul_one] at hPu hPnc hT0f
    have hC0 : 1 ≤ C0 := hPnc.one_le hPu
    refine ⟨P0, subset_refl _, T0f, fun p _ => subset_refl _, ?_, ?_⟩
    · rw [Nat.sub_self, pow_zero, one_mul]
      have : ∑ p ∈ P0, ((T0f p).card : ℝ) = ∑ _p ∈ P0, (M0 : ℝ) :=
        sum_congr rfl fun p hp => by rw [(hT0f p hp).2.2.1]
      rw [this, sum_const, nsmul_eq_mul]
    · intro k hk1 hk1' p _ T _
      have hk : k = 1 := by omega
      subst hk
      rw [mul_one]
      have e : P0.image (osAnc m m) = P0 := by
        rw [show osAnc m m = id from funext (osAnc_self m), image_id]
      rw [e, osAnc_self]
      exact rw44_base_bound ht1 hΓ2 hC0 hPu hPnc T
  | succ n hn ih =>
    intro htail C0 M0 P0 T0 T0f hPu hPnc hT0f hP0K hT0K
    have hNe : m * (n + 1) = m * n + m := by ring
    rw [hNe] at hPu hPnc hT0f htail
    rw [hNe, Nat.add_sub_cancel]
    set Nc := m * n with hNc
    set N := Nc + m with hN
    have hNcN : Nc ≤ N := Nat.le_add_right _ _
    have hP0ne : P0.Nonempty := hPnc.1
    have hC0 : 1 ≤ C0 := hPnc.one_le hPu
    obtain ⟨Q1, Pb, TΔf, MΔ, H, k0, hQ1sub, hQ1ne, hMΔ, hH, hmass, hQ⟩ :=
      rw_prop_43 (m := Nc) (n := N) (K := K) hNcN P0 T0 hP0ne T0f hT0f hP0K hT0K
    set L : ℝ := (K : ℝ) + 1 with hL
    have hL1 : 1 ≤ L := by rw [hL]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    -- the coarse configuration
    have hQu : ∀ Q ∈ Q1, OSUnitCell Nc Q := fun Q hQ' => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hQ1sub hQ')
      exact OSUnitCell_ancestor hNcN (hPu p hp)
    have hQnc : IsDyadicNonconcentrated Nc t (8 * L ^ 4 * C0) Q1 := by
      have h := nonconc_coarse_of_blocks hNcN hPnc hQ1ne (A := 2 * L ^ 4) (by positivity) hmass
        (fun Q hQ' => ⟨(hQ Q hQ').1, (hQ Q hQ').2.1, (hQ Q hQ').2.2.1⟩)
      refine h.mono_const ?_
      have : 0 ≤ L ^ 4 * C0 := by positivity
      linarith
    have hTc : ∀ Q ∈ Q1, TΔf Q ⊆ T0.image (osAnc Nc N) ∧
        IsDyadicNonconcentrated Nc s (8 * L ^ 4 * C0) (TΔf Q) ∧ (TΔf Q).card = MΔ ∧
        ∀ U ∈ TΔf Q, OSSlopeOK Nc U ∧ osMeets Nc Q U := by
      intro Q hQ'
      obtain ⟨-, -, -, h1, h2, h3, h4, -, -⟩ := hQ Q hQ'
      refine ⟨h1, h3.mono_const ?_, h2, fun U hU => ⟨(h4 U hU).1, (h4 U hU).2.1⟩⟩
      have : 0 ≤ C0 := by linarith
      nlinarith
    have hQ1K : Q1.card ≤ 2 ^ K := (card_le_card hQ1sub).trans (card_image_le.trans hP0K)
    have hT0cK : (T0.image (osAnc Nc N)).card ≤ 2 ^ K := card_image_le.trans hT0K
    have htail' : 14 * Nc ≤ (2 ^ a - 5) ^ 2 := le_trans (by omega) htail
    obtain ⟨Qc, hQcsub, TΔ', hTΔ'sub, hmassc, h10c⟩ :=
      ih htail' (8 * L ^ 4 * C0) MΔ Q1 (T0.image (osAnc Nc N)) TΔf hQu hQnc hTc hQ1K hT0cK
    -- the configuration `(P₂, T₂)`
    set anc := osAnc Nc N with hanc
    set P2 := Qc.biUnion Pb with hP2
    set T2 : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (T0f p).filter (fun T => anc T ∈ TΔ' (anc p))
      with hT2
    have hPbQ : ∀ Q ∈ Qc, ∀ p ∈ Pb Q, p ∈ P0 ∧ anc p = Q := fun Q hQ' p hp =>
      mem_filter.mp ((hQ Q (hQcsub hQ')).1 hp)
    have hPbA : ∀ Q ∈ Qc, ∀ p ∈ Pb Q, anc p = Q := fun Q hQ' p hp => (hPbQ Q hQ' p hp).2
    have hmemP2 : ∀ p ∈ P2, p ∈ P0 ∧ anc p ∈ Qc ∧ p ∈ Pb (anc p) := by
      intro p hp
      obtain ⟨Q, hQ', hpQ⟩ := mem_biUnion.mp hp
      obtain ⟨h1, h2⟩ := hPbQ Q hQ' p hpQ
      exact ⟨h1, h2 ▸ hQ', h2 ▸ hpQ⟩
    have hdisj : (Qc : Set (ℤ × ℤ)).PairwiseDisjoint Pb := by
      intro Q hQ' Q' hQ'' hne
      refine disjoint_left.mpr fun p hp hp' => hne ?_
      rw [← hPbA Q hQ' p hp, ← hPbA Q' hQ'' p hp']
    have hP2P0 : P2 ⊆ P0 := fun p hp => (hmemP2 p hp).1
    have hP2u : ∀ p ∈ P2, OSUnitCell N p := fun p hp => hPu p (hP2P0 hp)
    -- (12): the covering
    have hsumT2 : ∑ p ∈ P2, (T2 p).card =
        ∑ Q ∈ Qc, ∑ p ∈ Pb Q, ((T0f p).filter (fun T => anc T ∈ TΔ' Q)).card := by
      rw [sum_biUnion hdisj]
      refine sum_congr rfl fun Q hQ' => sum_congr rfl fun p hp => ?_
      simp only [hT2, hPbA Q hQ' p hp]
    have hcover := rw_prop_43_cover T0f Pb TΔf (H := H) (Q1 := Q1)
      (fun Q hQ' U hU => ((hQ Q hQ').2.2.2.2.2.2.1 U hU).2.2) Qc hQcsub TΔ' hTΔ'sub
    rw [← hsumT2] at hcover
    -- the mass of `(P₂, T₂)`
    have hmass2 : (P0.card : ℝ) * M0 ≤
        128 * L ^ 6 * (128 * L ^ 7) ^ (n - 1) * ∑ p ∈ P2, ((T2 p).card : ℝ) := by
      obtain ⟨Q0, hQ0⟩ := hQ1ne
      obtain ⟨-, hk1, -, -, -, -, -, hMH, -⟩ := hQ Q0 hQ0
      have hk1' : (2 : ℝ) ^ k0 ≤ (Pb Q0).card := by exact_mod_cast hk1
      have hM2k : (M0 : ℝ) * 2 ^ k0 ≤ 32 * L ^ 2 * H * MΔ :=
        (mul_le_mul_of_nonneg_left hk1' (Nat.cast_nonneg _)).trans hMH
      have hsumPb : ∑ Q ∈ Q1, ((Pb Q).card : ℝ) ≤ Q1.card * (2 * 2 ^ k0) := by
        have : ∑ Q ∈ Q1, (Pb Q).card ≤ ∑ _Q ∈ Q1, 2 * 2 ^ k0 :=
          sum_le_sum fun Q hQ' => (hQ Q hQ').2.2.1.le
        rw [sum_const, smul_eq_mul] at this
        exact_mod_cast this
      have hcov' : (H : ℝ) * ∑ Q ∈ Qc, ((TΔ' Q).card : ℝ) ≤ ∑ p ∈ P2, ((T2 p).card : ℝ) := by
        exact_mod_cast hcover
      have hM0 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
      exact rw44_mass_product hL1 (Nat.cast_nonneg _) hM0 (Nat.cast_nonneg _)
        hmass hsumPb hM2k hmassc hcov'
    -- pigeonholing `r`
    have hgeom : ∀ p ∈ P2, ∀ T ∈ T2 p, OSSlopeOK N T ∧ osNear N (2 ^ a) p T := by
      intro p hp T hT
      have hT0 := (hT0f p (hP2P0 hp)).2.2.2 T (mem_filter.mp hT).1
      refine ⟨hT0.1, osNear_mono (by omega) (osNear_of_osMeets (hP2u p hp) hT0.1 hT0.2)⟩
    obtain ⟨i, 𝒯, h𝒯sub, hmass_class, hrich, hmass_rich⟩ :=
      rw44_richness_class T2 ((card_le_card hP2P0).trans hP0K)
        (fun p hp T hT => (hgeom p hp T hT).2)
    set Tf : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (T2 p).filter (· ∈ 𝒯) with hTf
    have hmassT : (P0.card : ℝ) * M0 ≤ (128 * L ^ 7) ^ n * ∑ p ∈ P2, ((Tf p).card : ℝ) := by
      have h1 : (∑ p ∈ P2, (T2 p).card : ℝ) ≤ L * ∑ p ∈ P2, ((Tf p).card : ℝ) := by
        have : ∑ p ∈ P2, (T2 p).card ≤ (K + 1) * ∑ p ∈ P2, (Tf p).card := by
          exact hmass_class
        rw [hL]; exact_mod_cast this
      exact rw44_pigeonhole_mass hn hL1 hmass2 h1
    -- the refinement
    refine ⟨P2, hP2P0, Tf, fun p _ => (filter_subset _ _).trans (filter_subset _ _), hmassT, ?_⟩
    intro k hk1 hkn p hp T hT
    obtain ⟨hT2p, hT𝒯⟩ := mem_filter.mp hT
    have hTU : anc T ∈ TΔ' (anc p) := (mem_filter.mp hT2p).2
    have hpQ : anc p ∈ Qc := (hmemP2 p hp).2.1
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · -- `k ≤ n`: the induction hypothesis on the coarse configuration
      have hkn' : k ≤ n := by omega
      have hmk : m * k ≤ Nc := Nat.mul_le_mul_left m hkn'
      have h := h10c k hk1 hkn' (anc p) hpQ (anc T) hTU
      have himg := rw44_block_image hmk hNcN hPbA
        (fun Q hQ' => card_pos.mp (lt_of_lt_of_le (by positivity) (hQ Q (hQcsub hQ')).2.1))
      have hTc' : osAnc (m * k) Nc (anc T) = osAnc (m * k) N T := osAnc_comp hmk hNcN T
      rw [himg, ← hTc']
      refine h.trans ?_
      exact rw44_coarse_constant hΓ1 hΓ3 (Nat.cast_nonneg _)
    · -- `k = n + 1`: the top scale
      have hk' : k = n + 1 := by omega
      subst hk'
      rw [hNe]
      have e : P2.image (osAnc N N) = P2 := by
        rw [show osAnc N N = id from funext (osAnc_self N), image_id]
      rw [e, osAnc_self]
      have hlt : ((P2.filter fun q => osNear N (2 ^ a) q T).card : ℝ) ≤ 2 * (2 ^ i : ℕ) := by
        exact_mod_cast (hrich T hT𝒯).2
      refine hlt.trans ?_
      -- the hypotheses of `rw44_top_bound`
      obtain ⟨p0, hp0⟩ := hP0ne
      have hM0 : (2 : ℝ) ^ (s * ((Nc + m : ℕ) : ℝ)) ≤ C0 * M0 := by
        have := (hT0f p0 hp0).2.1.two_rpow_le
        rwa [(hT0f p0 hp0).2.2.1] at this
      have h𝒯slope : ∀ T' ∈ 𝒯, OSSlopeOK N T' := by
        intro T' hT'
        obtain ⟨p', hp', hT'p⟩ := mem_biUnion.mp (h𝒯sub hT')
        exact (hgeom p' hp' T' hT'p).1
      have hY : ∀ T' ∈ 𝒯, ((P2.filter fun q =>
          osNear Nc (2 ^ a) (osAnc Nc (Nc + m) q) (osAnc Nc (Nc + m) T')).card : ℝ) ≤
          128 * ((K : ℝ) + 1) ^ 8 * rw44Γ a K ^ n * C0 ^ 2 * 2 ^ m * P2.card / 2 ^ Nc := by
        intro T' hT'
        obtain ⟨p', hp', hT'p⟩ := mem_biUnion.mp (h𝒯sub hT')
        have hU' : anc T' ∈ TΔ' (anc p') := (mem_filter.mp hT'p).2
        have h := h10c n hn le_rfl (anc p') (hmemP2 p' hp').2.1 (anc T') hU'
        have e' : Qc.image (osAnc (m * n) Nc) = Qc := by
          rw [← hNc, show osAnc Nc Nc = id from funext (osAnc_self Nc), image_id]
        rw [e', ← hNc, osAnc_self] at h
        exact rw44_top_coarse_count hΓ1 hL1 hPbA
          (fun Q hQ' => (hQ Q (hQcsub hQ')).2.1)
          (fun Q hQ' => (hQ Q (hQcsub hQ')).2.2.1) h
      have hr : ∀ T' ∈ 𝒯, 2 ^ i ≤ (P2.filter fun q => osNear (Nc + m) (2 ^ a) q T').card := by
        exact fun T' hT' => (hrich T' hT').1
      have hX : (P0.card : ℝ) * M0 ≤ (128 * ((K : ℝ) + 1) ^ 7) ^ n *
          ∑ T' ∈ 𝒯, ((P2.filter fun q => osNear (Nc + m) (2 ^ a) q T').card : ℝ) := by
        refine hmassT.trans ?_
        have h1 : (∑ p ∈ P2, ((Tf p).card : ℝ)) ≤
            ∑ T' ∈ 𝒯, ((P2.filter fun q => osNear N (2 ^ a) q T').card : ℝ) := by
          exact_mod_cast hmass_rich
        gcongr
      have hfin := rw44_top_bound (n := n) (K := K) ham ha5 htail hst hC0 hPnc.two_rpow_le hM0
        hP2u h𝒯slope ⟨T, hT𝒯⟩ hY hr hX
      push_cast at hfin ⊢
      exact hfin

end

end Kolmogorov.PointToSet
