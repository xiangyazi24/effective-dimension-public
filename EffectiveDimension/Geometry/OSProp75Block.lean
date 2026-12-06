/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBetweenScaleRegularity

/-!
# Orponen–Shmerkin, Proposition 7.5: block types and the coarse estimate

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Proposition 7.5 (text l. 1585–1625) and
(7.11)–(7.13) (l. 1700–1716).

The blocks `k i ≤ k (i+1)` of a scale sequence are *normal*, *good* or *bad*. A block of length
`L = k (i+1) - k i` contributes the factor `2^{g L}` to the lower bound for `|T|`, with gain `g = s`
(normal), `s + c` (good) or `0` (bad); a normal block with constant `C` costs a factor `C`
(`osLoss`). In the paper the normal blocks gain `s - ϵ_N` with constants `[log(1/δ)]^{C_P}
(Δ_{j-1}/Δ_j)^{ϵ_N}`; here the block constants `CB i` are kept explicit.

* `OSGoodScale s t c h₀`: the conclusion of `os_one_scale_good`.
* `OSBlockHyp`: the hypotheses of Proposition 7.5 on one block, with the allowance `Λ`
  (`Λ CB_i ≤ (Δ_{j-1}/Δ_j)^{c}` on good blocks, the paper's (7.2) and (7.5)).
* `OSBlockHyp.transfer`: the hypotheses pass to subsets, as in Lemma 7.4.
* `os75_coarse`: the estimates (7.11)–(7.13) for the coarse configuration `(P_Δ, T_Δ)`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The three kinds of blocks in Proposition 7.5. -/
inductive OSBlockType
  | normal
  | good
  | bad
  deriving DecidableEq

/-- The exponent gained on a block. -/
def osGain (s c : ℝ) : OSBlockType → ℝ
  | .normal => s
  | .good => s + c
  | .bad => 0

/-- The loss paid on a block with constant `C`. -/
def osLoss : OSBlockType → ℝ → ℝ
  | .normal, C => C
  | .good, _ => 1
  | .bad, _ => 1

theorem one_le_osLoss {ty : OSBlockType} {C : ℝ} (hC : 1 ≤ C) : 1 ≤ osLoss ty C := by
  cases ty <;> simp [osLoss, hC]

theorem osLoss_mul_le {ty : OSBlockType} {X C : ℝ} (hX : 1 ≤ X) :
    osLoss ty (X * C) ≤ X * osLoss ty C := by
  cases ty <;> simp [osLoss, hX]

/-- The conclusion of `os_one_scale_good`. -/
def OSGoodScale (s t c : ℝ) (h₀ : ℕ) : Prop :=
  ∀ tb : ℝ, t ≤ tb → tb ≤ 2 → ∀ h ≥ h₀,
    ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)) (M : ℕ),
    (∀ p ∈ P, OSUnitCell (2 * h) p) →
    IsDyadicNonconcentrated (2 * h) tb (FrostmanDyadic.side (2 * h) ^ (-c)) P →
    ((P.image (osAnc h (2 * h))).card : ℝ) ≤ FrostmanDyadic.side (2 * h) ^ (-(tb / 2 + c)) →
    (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * h) T ∧ osMeets (2 * h) p T) →
    (∀ p ∈ P, IsDyadicNonconcentrated (2 * h) s (FrostmanDyadic.side (2 * h) ^ (-c)) (Tf p)) →
    0 < M → (∀ p ∈ P, (Tf p).card = M) →
    (M : ℝ) * FrostmanDyadic.side (2 * h) ^ (-(s + c)) ≤ ((P.biUnion Tf).card : ℝ)

theorem exists_osGoodScale {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, OSGoodScale s t c h₀ :=
  os_one_scale_good hs0 hs1 hst ht2

/-- The hypotheses of Proposition 7.5 on the block `k i ≤ k (i+1)`. -/
def OSBlockHyp (k : ℕ → ℕ) (N : ℕ) (s t c : ℝ) (h₀ : ℕ) (ty : ℕ → OSBlockType)
    (tb CB : ℕ → ℝ) (Λ : ℝ) (P : Finset (ℤ × ℤ)) (i : ℕ) : Prop :=
  match ty i with
  | .normal => 1 ≤ k (i + 1) - k i ∧ OSBetween (k i) (k (i + 1)) N s (CB i) P
  | .good => (∃ h, h₀ ≤ h ∧ k (i + 1) = k i + 2 * h) ∧ t ≤ tb i ∧ tb i ≤ 2 ∧
      OSRegBetween (k i) (k (i + 1)) N (tb i) (CB i) P ∧
      Λ * CB i ≤ FrostmanDyadic.side (k (i + 1) - k i) ^ (-c)
  | .bad => True

/-- The block hypotheses pass to a set `P''` whose between-scale constants are at most `X` times
larger, at the cost of the allowance. -/
theorem OSBlockHyp.transfer {k : ℕ → ℕ} {N : ℕ} {s t c : ℝ} {h₀ : ℕ} {ty : ℕ → OSBlockType}
    {tb CB : ℕ → ℝ} {Λ Λ' X : ℝ} {P P'' : Finset (ℤ × ℤ)} {i : ℕ}
    (h : OSBlockHyp k N s t c h₀ ty tb CB Λ P i)
    (hbet : ∀ (u C : ℝ), 0 ≤ C → OSBetween (k i) (k (i + 1)) N u C P →
      OSBetween (k i) (k (i + 1)) N u (X * C) P'')
    (hreg : ∀ (u C : ℝ), 0 ≤ C → OSRegBetween (k i) (k (i + 1)) N u C P →
      OSRegBetween (k i) (k (i + 1)) N u (X * C) P'')
    (hCB : 0 ≤ CB i) (hΛ : Λ' * X ≤ Λ) :
    OSBlockHyp k N s t c h₀ ty tb (fun j => X * CB j) Λ' P'' i := by
  unfold OSBlockHyp at h ⊢
  cases hty : ty i <;> rw [hty] at h <;> simp only
  · exact ⟨h.1, hbet _ _ hCB h.2⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, h2, h3, hreg _ _ hCB h4, ?_⟩
    calc Λ' * (X * CB i) = Λ' * X * CB i := by ring
      _ ≤ Λ * CB i := mul_le_mul_of_nonneg_right hΛ hCB
      _ ≤ _ := h5

theorem side_rpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ FrostmanDyadic.side n ^ x :=
  Real.rpow_nonneg (FrostmanDyadic.side_pos n).le _

/-- **(7.11)–(7.13).** The coarse estimate on one block, for the configuration `(P_Δ, T_Δ)` of
Proposition 5.2(iii): `M_Δ (Δ_{j-1}/Δ_j)^{g} ≤ D^6 C_T loss |T_Δ|`. Here `P_Δ ⊆ P_b` with
`|P_b| ≤ 4 (K+1)² |P_Δ|`, and `P_b` carries the block hypothesis. -/
theorem os75_coarse {s t c : ℝ} {h₀ : ℕ} (hs0 : 0 < s) (hs1 : s < 1) (hG : OSGoodScale s t c h₀)
    {K m : ℕ} {D CT CBr tbr : ℝ} (ty : OSBlockType)
    (hKD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) (hmK : m ≤ K + 1) (hCT : 1 ≤ CT) (hCB : 1 ≤ CBr)
    {PΔ Pb : Finset (ℤ × ℤ)} {TΔf : ℤ × ℤ → Finset (ℤ × ℤ)} {MΔ : ℕ}
    (hsub : PΔ ⊆ Pb) (hPb : (Pb.card : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 2 * PΔ.card) (hne : PΔ.Nonempty)
    (hcell : ∀ p ∈ PΔ, OSUnitCell m p)
    (hT : ∀ p ∈ PΔ, (TΔf p).card = MΔ ∧
      IsDyadicNonconcentrated m s (16 * ((K : ℝ) + 1) ^ 3 * CT) (TΔf p) ∧
      ∀ U ∈ TΔf p, OSSlopeOK m U ∧ osMeets m p U)
    (hMΔ : 0 < MΔ)
    (hN : ty = .normal → 1 ≤ m ∧ IsDyadicNonconcentrated m s CBr Pb)
    (hGd : ty = .good → ∃ h, h₀ ≤ h ∧ m = 2 * h ∧ t ≤ tbr ∧ tbr ≤ 2 ∧
      IsDyadicNonconcentrated m tbr CBr Pb ∧
      ((Pb.image (osAnc h m)).card : ℝ) ≤ CBr * FrostmanDyadic.side m ^ (-(tbr / 2)) ∧
      D ^ 3 * CT * CBr ≤ FrostmanDyadic.side m ^ (-c)) :
    (MΔ : ℝ) * FrostmanDyadic.side m ^ (-osGain s c ty) ≤
      D ^ 6 * CT * osLoss ty CBr * ((PΔ.biUnion TΔf).card : ℝ) := by
  classical
  set U : ℝ := ((PΔ.biUnion TΔf).card : ℝ) with hU
  set K1 : ℝ := (K : ℝ) + 1 with hK1def
  have hK1 : 1 ≤ K1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hD1 : K1 ≤ D := by nlinarith
  have hD0 : 1 ≤ D := hK1.trans hD1
  have hMU : (MΔ : ℝ) ≤ U := by
    obtain ⟨p, hp⟩ := hne
    rw [hU, ← (hT p hp).1]
    exact_mod_cast card_le_card (subset_biUnion_of_mem _ hp)
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hD6 : 1 ≤ D ^ 6 * CT := by
    have : 1 ≤ D ^ 6 := one_le_pow₀ hD0
    nlinarith
  have hD3 : 64 * K1 ^ 3 ≤ D ^ 3 := by
    have h1 : 4 * K1 ≤ D := by nlinarith
    calc 64 * K1 ^ 3 = (4 * K1) ^ 3 := by ring
      _ ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have hK1sq : 4 * K1 ^ 2 ≤ D ^ 3 := by
    have : K1 ^ 2 ≤ K1 ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
    nlinarith
  cases ty with
  | bad =>
    simp only [osGain, osLoss, neg_zero, Real.rpow_zero, mul_one]
    calc (MΔ : ℝ) ≤ U := hMU
      _ = 1 * U := (one_mul U).symm
      _ ≤ D ^ 6 * CT * U := mul_le_mul_of_nonneg_right hD6 hU0
  | normal =>
    obtain ⟨hm1, hPbnc⟩ := hN rfl
    have hPnc := hPbnc.of_subset hsub hne hPb
    have hTnc : ∀ p ∈ PΔ, IsDyadicNonconcentrated m s (16 * K1 ^ 3 * CT) (TΔf p) :=
      fun p hp => (hT p hp).2.1
    have hCT' : 1 ≤ 16 * K1 ^ 3 * CT := by
      have : 1 ≤ K1 ^ 3 := one_le_pow₀ hK1
      nlinarith
    have h := os_one_scale_normal hcell (fun p hp T hT' => (hT p hp).2.2 T hT') hs0.le hs1.le hCT'
      hPnc hTnc hMΔ (fun p hp => (hT p hp).1) hm1
    simp only [osGain, osLoss]
    have hside : FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (-s) = 1 := by
      rw [← Real.rpow_add (FrostmanDyadic.side_pos m), add_neg_cancel, Real.rpow_zero]
    have hsn : 0 ≤ FrostmanDyadic.side m ^ (-s) := side_rpow_nonneg m _
    have hm : (m : ℝ) ≤ K1 := by rw [hK1def]; exact_mod_cast hmK
    have hconst : 21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3) ≤ D ^ 6 := by
      have h1 : (m : ℝ) * K1 ^ 5 ≤ K1 ^ 6 := by
        calc (m : ℝ) * K1 ^ 5 ≤ K1 * K1 ^ 5 :=
              mul_le_mul_of_nonneg_right hm (by positivity)
          _ = K1 ^ 6 := by ring
      have h2 : K1 ^ 5 ≤ D ^ 5 := pow_le_pow_left₀ (by positivity) hD1 5
      have h3 : 1382400 * K1 ≤ D := by nlinarith
      calc 21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3) = 1382400 * ((m : ℝ) * K1 ^ 5) := by ring
        _ ≤ 1382400 * K1 ^ 6 := by linarith
        _ = (1382400 * K1) * K1 ^ 5 := by ring
        _ ≤ D * D ^ 5 := mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = D ^ 6 := by ring
    calc (MΔ : ℝ) * FrostmanDyadic.side m ^ (-s)
        ≤ (21600 * m * (4 * K1 ^ 2 * CBr) * (16 * K1 ^ 3 * CT) *
            FrostmanDyadic.side m ^ s * U) * FrostmanDyadic.side m ^ (-s) :=
          mul_le_mul_of_nonneg_right h hsn
      _ = (21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3)) * (CT * CBr * U) *
            (FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (-s)) := by ring
      _ = (21600 * (m : ℝ) * (4 * K1 ^ 2) * (16 * K1 ^ 3)) * (CT * CBr * U) := by
          rw [hside, mul_one]
      _ ≤ D ^ 6 * (CT * CBr * U) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = D ^ 6 * CT * CBr * U := by ring
  | good =>
    obtain ⟨h, hh, rfl, ht1, ht2, hPbnc, hmid, hcond⟩ := hGd rfl
    have hc' : D ^ 3 * CT * CBr ≤ FrostmanDyadic.side (2 * h) ^ (-c) := hcond
    have hsc := side_rpow_nonneg (2 * h) (-c)
    have hCBc : CBr ≤ FrostmanDyadic.side (2 * h) ^ (-c) := by
      have : CBr ≤ D ^ 3 * CT * CBr := by
        have : 1 ≤ D ^ 3 * CT := by
          have : 1 ≤ D ^ 3 := one_le_pow₀ hD0
          nlinarith
        nlinarith
      linarith
    have hPnc := (hPbnc.of_subset hsub hne hPb).mono_const (C' := FrostmanDyadic.side (2 * h) ^ (-c))
      (by
        calc 4 * K1 ^ 2 * CBr ≤ D ^ 3 * CBr := mul_le_mul_of_nonneg_right hK1sq (by linarith)
          _ ≤ D ^ 3 * CT * CBr := by
            have : 0 ≤ D ^ 3 * CBr := by positivity
            nlinarith
          _ ≤ _ := hc')
    have hTnc : ∀ p ∈ PΔ, IsDyadicNonconcentrated (2 * h) s
        (FrostmanDyadic.side (2 * h) ^ (-c)) (TΔf p) := fun p hp =>
      (hT p hp).2.1.mono_const (by
        calc 16 * K1 ^ 3 * CT ≤ D ^ 3 * CT :=
              mul_le_mul_of_nonneg_right
                (by have := pow_nonneg (show (0 : ℝ) ≤ K1 by linarith) 3; linarith) (by linarith)
          _ ≤ D ^ 3 * CT * CBr := le_mul_of_one_le_right (by positivity) hCB
          _ ≤ _ := hc')
    have hmid' : ((PΔ.image (osAnc h (2 * h))).card : ℝ) ≤
        FrostmanDyadic.side (2 * h) ^ (-(tbr / 2 + c)) := by
      have e : FrostmanDyadic.side (2 * h) ^ (-(tbr / 2 + c)) =
          FrostmanDyadic.side (2 * h) ^ (-c) * FrostmanDyadic.side (2 * h) ^ (-(tbr / 2)) := by
        rw [← Real.rpow_add (FrostmanDyadic.side_pos _)]; ring_nf
      rw [e]
      calc ((PΔ.image (osAnc h (2 * h))).card : ℝ) ≤ (Pb.image (osAnc h (2 * h))).card := by
            exact_mod_cast card_le_card (image_subset_image hsub)
        _ ≤ CBr * FrostmanDyadic.side (2 * h) ^ (-(tbr / 2)) := hmid
        _ ≤ _ := mul_le_mul_of_nonneg_right hCBc (side_rpow_nonneg _ _)
    have := hG tbr ht1 ht2 h hh PΔ TΔf MΔ hcell hPnc hmid'
      (fun p hp T hT' => (hT p hp).2.2 T hT') hTnc hMΔ (fun p hp => (hT p hp).1)
    simp only [osGain, osLoss, mul_one]
    calc (MΔ : ℝ) * FrostmanDyadic.side (2 * h) ^ (-(s + c)) ≤ U := this
      _ = 1 * U := (one_mul U).symm
      _ ≤ D ^ 6 * CT * U := mul_le_mul_of_nonneg_right hD6 hU0

end

end Kolmogorov.PointToSet
