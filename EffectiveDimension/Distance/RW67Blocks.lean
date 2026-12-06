/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW67Reg

/-!
# Ren–Wang, §6: the block family of Proposition 6.7

The instance of `RWBlockFamily` (`Distance/RW67`) used in the proof of RW Theorem 4.1. A block `k i ≤ k (i+1)` has one of four types:

* `normal` (a linear block of slope `< s`): `P` is an `(s, C)`-set between the levels, gain `s`,
  loss `C` (OS 2106.03338 (7.12), `os_one_scale_normal`);
* `semi` (a tent, or a linear block of slope `> 2 - s`): `P` is semi-well spaced
  (`OSSemiSpaced`) with `|P ∩ Q| ≥ 2^{t_b m} / C`, gain `(s + min t_b (2 - s))/2 - 36/L₀`
  (RW Corollary 4.7, `rw67_coarse_semi`);
* `reg` (a linear block of slope `t_b ∈ [s, 2 - s]`): `P` is regular between the levels
  (`OSRegBlock`), gain `(s + t_b)/2 - ε` (RW Theorem 6.1, the predicate `RWThm61`);
* `bad`: no hypothesis, gain `0`.

The semi and regular blocks carry an allowance `Λ C ≤ 2^{m/L₀²}`, resp. `Λ C ≤ 2^{ηm}`, as the good
blocks of OS Proposition 7.5 do.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The four kinds of blocks. -/
inductive RWBlockType
  | normal
  | semi
  | reg
  | bad
  deriving DecidableEq

/-- The conclusion of `rw67_coarse_semi` with the constant `c`. -/
def RWSemiCoarse (L0 : ℕ) (c : ℝ) : Prop :=
  ∀ {K a b N : ℕ} {s tb CT C : ℝ} {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} {PΔ : Finset (ℤ × ℤ)}
    {TΔf : ℤ × ℤ → Finset (ℤ × ℤ)} {MΔ : ℕ},
    0 ≤ s → s ≤ 1 → s ≤ tb → 1 ≤ CT → 1 ≤ C → a ≤ b → P.Nonempty →
    (∀ p ∈ P, osAnc a N p = R) → OSSemiSpaced a b N s C P → OSSizeLower a b N tb C P →
    256 * ((K : ℝ) + 1) ^ 5 * CT * C ≤ (2 : ℝ) ^ (((b - a : ℕ) : ℝ) / L0 ^ 2) →
    PΔ ⊆ (P.image (osAnc b N)).image (osResc a b R) →
    ((((P.image (osAnc b N)).image (osResc a b R)).card : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 2 * PΔ.card) →
    PΔ.Nonempty → (∀ p ∈ PΔ, OSUnitCell (b - a) p) →
    (∀ p ∈ PΔ, (TΔf p).card = MΔ ∧
      IsDyadicNonconcentrated (b - a) s (16 * ((K : ℝ) + 1) ^ 3 * CT) (TΔf p) ∧
      ∀ U ∈ TΔf p, OSSlopeOK (b - a) U ∧ osMeets (b - a) p U) →
    c * (2 : ℝ) ^ (-(36 * ((b - a : ℕ) : ℝ)) / L0) *
        (2 : ℝ) ^ ((s + min tb (2 - s)) * ((b - a : ℕ) : ℝ) / 2) * MΔ ≤
      ((PΔ.biUnion TΔf).card : ℝ)

theorem exists_rwSemiCoarse {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ c : ℝ, 0 < c ∧ RWSemiCoarse L0 c :=
  rw67_coarse_semi hL0

/-- The exponent gained on a block of slope `tb`. -/
def rwGain (s ε : ℝ) (L0 : ℕ) (tb : ℝ) : RWBlockType → ℝ
  | .normal => s
  | .semi => (s + min tb (2 - s)) / 2 - 36 / L0
  | .reg => (s + tb) / 2 - ε
  | .bad => 0

/-- The loss paid on a block with constant `C`. -/
def rwLoss : RWBlockType → ℝ → ℝ
  | .normal, C => C
  | .semi, _ => 1
  | .reg, _ => 1
  | .bad, _ => 1

/-- The hypothesis on the block `k i ≤ k (i+1)`, with allowance `Λ` and constant `C`. -/
def RWBlockHyp (k : ℕ → ℕ) (N : ℕ) (s η : ℝ) (L0 m₀ : ℕ) (ty : ℕ → RWBlockType) (tb : ℕ → ℝ)
    (i : ℕ) (Λ C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  match ty i with
  | .normal => 1 ≤ k (i + 1) - k i ∧ OSBetween (k i) (k (i + 1)) N s C P
  | .semi => s ≤ tb i ∧ OSSemiSpaced (k i) (k (i + 1)) N s C P ∧
      OSSizeLower (k i) (k (i + 1)) N (tb i) C P ∧
      Λ * C ≤ (2 : ℝ) ^ (((k (i + 1) - k i : ℕ) : ℝ) / L0 ^ 2)
  | .reg => s ≤ tb i ∧ tb i ≤ 2 - s ∧ m₀ ≤ k (i + 1) - k i ∧
      OSRegBlock (k i) (k (i + 1)) N (tb i) C P ∧
      Λ * C ≤ (2 : ℝ) ^ (η * ((k (i + 1) - k i : ℕ) : ℝ))
  | .bad => True

theorem RWBlockHyp.filter {k : ℕ → ℕ} {N : ℕ} {s η : ℝ} {L0 m₀ : ℕ} {ty : ℕ → RWBlockType}
    {tb : ℕ → ℝ} {i : ℕ} {Λ C : ℝ} {P : Finset (ℤ × ℤ)} {m : ℕ} (R : ℤ × ℤ) (hm : m ≤ k i)
    (hkN : k i ≤ N) (h : RWBlockHyp k N s η L0 m₀ ty tb i Λ C P) :
    RWBlockHyp k N s η L0 m₀ ty tb i Λ C (P.filter fun p => osAnc m N p = R) := by
  unfold RWBlockHyp at h ⊢
  cases hty : ty i <;> rw [hty] at h <;> simp only
  · exact ⟨h.1, h.2.filter hm hkN R⟩
  · exact ⟨h.1, h.2.1.filter hm hkN R, h.2.2.1.filter hm hkN R, h.2.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.filter hm hkN R, h.2.2.2.2⟩

theorem RWBlockHyp.sub {k : ℕ → ℕ} {N : ℕ} {s η : ℝ} {L0 m₀ : ℕ} {ty : ℕ → RWBlockType}
    {tb : ℕ → ℝ} {i r n' : ℕ} {Nf Nf'' : ℕ → ℕ} {P P'' : Finset (ℤ × ℤ)} {Λ Λ' C X : ℝ}
    (hU : OSUniformOn k Nf r n' N P) (hU'' : OSUniformOn k Nf'' r n' N P'') (hsub : P'' ⊆ P)
    (hri : r ≤ i) (hin : i < n') (hX : 1 ≤ X) (hNf : (Nf i : ℝ) ≤ X * Nf'' i) (hC : 1 ≤ C)
    (hΛ : Λ' * X ≤ Λ) (h : RWBlockHyp k N s η L0 m₀ ty tb i Λ C P) :
    RWBlockHyp k N s η L0 m₀ ty tb i Λ' (X * C) P'' := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hall : Λ' * (X * C) ≤ Λ * C := by
    calc Λ' * (X * C) = Λ' * X * C := by ring
      _ ≤ Λ * C := mul_le_mul_of_nonneg_right hΛ hC0
  unfold RWBlockHyp at h ⊢
  cases hty : ty i <;> rw [hty] at h <;> simp only
  · exact ⟨h.1, h.2.of_uniform_subset hU hU'' hsub hri hin hC0 hNf⟩
  · exact ⟨h.1, h.2.1.of_uniform_subset hU hU'' hsub hri hin hC0 hX hNf,
      h.2.2.1.of_uniform_subset hU hU'' hsub hri hin hC0 hNf, hall.trans h.2.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.of_uniform_subset hU hU'' hsub hri hin hC0 hX hNf,
      hall.trans h.2.2.2.2⟩

private theorem normal_block_constant {m K1 D : ℝ} (hK1 : 1 ≤ K1)
    (hm : m ≤ K1) (hD : 2 ^ 25 * K1 ≤ D) : 21600 * m * (4 * K1 ^ 2) * (16 * K1 ^ 3) ≤ D ^ 6 := by
  have hD1 : K1 ≤ D := by nlinarith only [hD, hK1]
  have hD0 : 0 ≤ D := zero_le_one.trans (hK1.trans hD1)
  have h1 : m * K1 ^ 5 ≤ K1 ^ 6 := by
    calc m * K1 ^ 5 ≤ K1 * K1 ^ 5 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = K1 ^ 6 := by ring
  have h2 : K1 ^ 5 ≤ D ^ 5 := pow_le_pow_left₀ (by positivity) hD1 5
  have h3 : 1382400 * K1 ≤ D := by nlinarith only [hD, hK1]
  calc 21600 * m * (4 * K1 ^ 2) * (16 * K1 ^ 3) = 1382400 * (m * K1 ^ 5) := by
        ring
    _ ≤ 1382400 * K1 ^ 6 := by exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (1382400 * K1) * K1 ^ 5 := by ring
    _ ≤ D * D ^ 5 := mul_le_mul h3 h2 (pow_nonneg (zero_le_one.trans hK1) 5) hD0
    _ = D ^ 6 := by ring

private theorem normal_block_gain {m : ℕ} {s K1 C CT U M D : ℝ}
    (hconst : 21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3) ≤ D ^ 6)
    (hCT : 0 ≤ CT) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (h1 : M ≤ 21600 * m * (4 * K1 ^ 2 * C) * (16 * K1 ^ 3 * CT) *
      FrostmanDyadic.side m ^ s * U) :
    M * FrostmanDyadic.side m ^ (-s) ≤ D ^ 6 * CT * C * U := by
  have hside : FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (-s) = 1 := by
    rw [← Real.rpow_add (FrostmanDyadic.side_pos m), add_neg_cancel, Real.rpow_zero]
  have hsn : 0 ≤ FrostmanDyadic.side m ^ (-s) := side_rpow_nonneg m _
  calc M * FrostmanDyadic.side m ^ (-s)
      ≤ (21600 * m * (4 * K1 ^ 2 * C) * (16 * K1 ^ 3 * CT) *
          FrostmanDyadic.side m ^ s * U) * FrostmanDyadic.side m ^ (-s) :=
        mul_le_mul_of_nonneg_right h1 hsn
    _ = (21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3)) * (CT * C * U) *
          (FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (-s)) := by ring
    _ = (21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3)) * (CT * C * U) := by
        rw [hside, mul_one]
    _ ≤ D ^ 6 * (CT * C * U) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = D ^ 6 * CT * C * U := by ring

/-- **The coarse estimate on one block** (the `coarse` field of `RWBlockFamily`). -/
theorem RWBlockHyp.coarse {k : ℕ → ℕ} {N K : ℕ} {s ε η c D : ℝ} {L0 m₀ : ℕ}
    {ty : ℕ → RWBlockType} {tb : ℕ → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 < c)
    (hc : RWSemiCoarse L0 c) (h61 : RWThm61 s ε η m₀) (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D)
    (hD5 : 256 * ((K : ℝ) + 1) ^ 5 ≤ D ^ 3) (hDc : 1 ≤ c * D ^ 6)
    {i : ℕ} {Λ CT C : ℝ} {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} {PΔ : Finset (ℤ × ℤ)}
    {TΔf : ℤ × ℤ → Finset (ℤ × ℤ)} {MΔ : ℕ} (hCT : 1 ≤ CT) (hC : 1 ≤ C) (hΛ : D ^ 3 * CT ≤ Λ)
    (hne : P.Nonempty) (hR : ∀ p ∈ P, osAnc (k i) N p = R) (hab : k i ≤ k (i + 1))
    (_hbN : k (i + 1) ≤ N) (hmK : k (i + 1) - k i ≤ K + 1)
    (h : RWBlockHyp k N s η L0 m₀ ty tb i Λ C P)
    (hsub : PΔ ⊆ (P.image (osAnc (k (i + 1)) N)).image (osResc (k i) (k (i + 1)) R))
    (hPb : ((((P.image (osAnc (k (i + 1)) N)).image (osResc (k i) (k (i + 1)) R)).card : ℝ) ≤
      4 * ((K : ℝ) + 1) ^ 2 * PΔ.card)) (hΔne : PΔ.Nonempty)
    (hcell : ∀ p ∈ PΔ, OSUnitCell (k (i + 1) - k i) p)
    (hT : ∀ p ∈ PΔ, (TΔf p).card = MΔ ∧
      IsDyadicNonconcentrated (k (i + 1) - k i) s (16 * ((K : ℝ) + 1) ^ 3 * CT) (TΔf p) ∧
      ∀ U ∈ TΔf p, OSSlopeOK (k (i + 1) - k i) U ∧ osMeets (k (i + 1) - k i) p U)
    (hMΔ : 0 < MΔ) :
    (MΔ : ℝ) * FrostmanDyadic.side (k (i + 1) - k i) ^ (-rwGain s ε L0 (tb i) (ty i)) ≤
      D ^ 6 * CT * rwLoss (ty i) C * ((PΔ.biUnion TΔf).card : ℝ) := by
  classical
  set m := k (i + 1) - k i with hmdef
  set U : ℝ := ((PΔ.biUnion TΔf).card : ℝ) with hU
  set K1 : ℝ := (K : ℝ) + 1 with hK1def
  have hK1 : 1 ≤ K1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hD1 : K1 ≤ D := by nlinarith only [hD, hK1]
  have hD0 : 1 ≤ D := hK1.trans hD1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  have hMU : (MΔ : ℝ) ≤ U := by
    obtain ⟨p, hp⟩ := hΔne
    rw [hU, ← (hT p hp).1]
    exact_mod_cast card_le_card (subset_biUnion_of_mem _ hp)
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hD6 : 1 ≤ D ^ 6 * CT := by
    have : 1 ≤ D ^ 6 := one_le_pow₀ hD0
    exact one_le_mul_of_one_le_of_one_le this hCT
  have hUD : U ≤ D ^ 6 * CT * U := le_mul_of_one_le_left hU0 hD6
  -- the allowance: `256 K1^5 CT C ≤ Λ C`
  have hΛC : 256 * K1 ^ 5 * CT * C ≤ Λ * C := by
    apply mul_le_mul_of_nonneg_right _ hC0
    calc 256 * K1 ^ 5 * CT ≤ D ^ 3 * CT := mul_le_mul_of_nonneg_right hD5 hCT0
      _ ≤ Λ := hΛ
  unfold RWBlockHyp at h
  cases hty : ty i with
  | bad =>
    simp only [rwGain, rwLoss, neg_zero, Real.rpow_zero, mul_one]
    exact hMU.trans hUD
  | normal =>
    rw [hty] at h
    obtain ⟨hm1, hbet⟩ := h
    have hPbnc := hbet.nonconc_resc hab hs0 hC0 hR hne
    have hPnc := hPbnc.of_subset hsub hΔne hPb
    have hTnc : ∀ p ∈ PΔ, IsDyadicNonconcentrated m s (16 * K1 ^ 3 * CT) (TΔf p) :=
      fun p hp => (hT p hp).2.1
    have hCT' : 1 ≤ 16 * K1 ^ 3 * CT := by
      have : 1 ≤ K1 ^ 3 := one_le_pow₀ hK1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) this) hCT
    have h1 := os_one_scale_normal hcell (fun p hp T hT' => (hT p hp).2.2 T hT') hs0 hs1 hCT'
      hPnc hTnc hMΔ (fun p hp => (hT p hp).1) hm1
    simp only [rwGain, rwLoss]
    have hm : (m : ℝ) ≤ K1 := by rw [hK1def]; exact_mod_cast hmK
    exact normal_block_gain (normal_block_constant hK1 hm hD) hCT0 hC0 hU0 h1
  | semi =>
    rw [hty] at h
    obtain ⟨hstb, hsp, hsz, hall⟩ := h
    have h1 := hc hs0 hs1 hstb hCT hC hab hne hR hsp hsz (hΛC.trans hall) hsub hPb hΔne hcell hT
    simp only [rwGain, rwLoss, mul_one]
    rw [side_neg_rpow_eq]
    have hsplit : (2 : ℝ) ^ (((s + min (tb i) (2 - s)) / 2 - 36 / L0) * (m : ℝ)) =
        (2 : ℝ) ^ (-(36 * (m : ℝ)) / L0) * (2 : ℝ) ^ ((s + min (tb i) (2 - s)) * (m : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hsplit]
    have key : c * ((MΔ : ℝ) * ((2 : ℝ) ^ (-(36 * (m : ℝ)) / L0) *
        (2 : ℝ) ^ ((s + min (tb i) (2 - s)) * (m : ℝ) / 2))) ≤ c * (D ^ 6 * CT * U) := by
      calc _ = c * (2 : ℝ) ^ (-(36 * (m : ℝ)) / L0) *
            (2 : ℝ) ^ ((s + min (tb i) (2 - s)) * (m : ℝ) / 2) * MΔ := by ring
        _ ≤ U := h1
        _ = 1 * U := (one_mul U).symm
        _ ≤ (c * D ^ 6) * CT * U := by
            apply mul_le_mul_of_nonneg_right _ hU0
            exact one_le_mul_of_one_le_of_one_le hDc hCT
        _ = _ := by ring
    exact le_of_mul_le_mul_left key hc0
  | reg =>
    rw [hty] at h
    obtain ⟨hstb, htb, hm₀, hreg, hall⟩ := h
    have hall' : 64 * K1 ^ 5 * CT * C ≤ (2 : ℝ) ^ (η * (m : ℝ)) := by
      have : 64 * K1 ^ 5 * CT * C ≤ 256 * K1 ^ 5 * CT * C := by
        have : 0 ≤ K1 ^ 5 * CT * C := by positivity
        nlinarith only [this]
      exact this.trans (hΛC.trans hall)
    have h1 := rw67_coarse_reg h61 hs0 hstb htb hCT hC hab hm₀ hne hR hreg hall' hsub hPb hΔne
      hcell hT hMΔ
    simp only [rwGain, rwLoss, mul_one]
    rw [side_neg_rpow_eq]
    exact h1.trans hUD

/-- **The Ren–Wang block family.** -/
def rwFamily {s ε η c D : ℝ} {L0 m₀ N K : ℕ} (k : ℕ → ℕ) (ty : ℕ → RWBlockType) (tb : ℕ → ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 < c) (hc : RWSemiCoarse L0 c) (h61 : RWThm61 s ε η m₀)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) (hD5 : 256 * ((K : ℝ) + 1) ^ 5 ≤ D ^ 3)
    (hDc : 1 ≤ c * D ^ 6) : RWBlockFamily s N K k D where
  Hyp i Λ C P := RWBlockHyp k N s η L0 m₀ ty tb i Λ C P
  g i := rwGain s ε L0 (tb i) (ty i)
  ls i C := rwLoss (ty i) C
  one_le_ls i C hC := by cases ty i <;> simp [rwLoss, hC]
  ls_mul i X C hX _ := by cases ty i <;> simp [rwLoss, hX]
  filter R hm hkN h := h.filter R hm hkN
  sub hU hU'' hsub hri hin hX hNf hC hΛ h := h.sub hU hU'' hsub hri hin hX hNf hC hΛ
  coarse hCT hC hΛ hne hR hab hbN hmK h hsub hPb hΔne hcell hT hMΔ :=
    RWBlockHyp.coarse hs0 hs1 hc0 hc h61 hD hD5 hDc hCT hC hΛ hne hR hab hbN hmK h hsub hPb hΔne
      hcell hT hMΔ

end

end Kolmogorov.PointToSet
