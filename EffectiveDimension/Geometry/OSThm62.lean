/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThm62IncidenceCases

/-!
# Orponen–Shmerkin, Theorem 6.2: an improved incidence estimate for regular sets

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Theorem 6.2 (text l. 1412–1510).

Let `0 < s < 1`, `s < t ≤ 2`. There is `ε > 0` such that for small `δ`: if `P` is a
`(δ, t, δ^{-ε}, δ^{-ε})`-regular set (a `(δ, t, δ^{-ε})`-set with `|P|_{δ^{1/2}} ≤ δ^{-t/2-ε}`) and each
`T(p)` is a `(δ, s, δ^{-ε})`-set of dyadic `δ`-tubes meeting `p`, then `|⋃_p T(p)| > δ^{-2s-ε}`.

Proof as printed: equal sizes `|T(p)| = M` by Lemma 2.7 (`os_equalize_tubes`); discard light
`δ^{1/2}`-squares (`os_heavy_squares`); Proposition 5.2 at `Δ = δ^{1/2}` (`os_induction_scales`);
Theorem A.1 (`os_thm_A1_Lambda`) for the refined configuration. In its second alternative,
Corollary 2.14 at scale `Δ` (twice: (6.3) for `T_Δ`, (6.4) for `T_Q`) and (5.3) give the bound.

In (6.3) the paper applies Corollary 2.14, stated for `t ≤ 1`, with exponent `t ∈ (s, 2]`; we apply it
with `min t 1` (a `(Δ, t)`-set is a `(Δ, min t 1)`-set), which is all the argument needs.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

private theorem os62_refined_cardinality {m n : ℕ} {P P1 Qh : Finset (ℤ × ℤ)}
    {Λ Kr c : ℝ} (hΛ0 : 0 < Λ) (hc0 : 0 < c) (hKr1 : 1 ≤ Kr)
    (hfib1 : ∀ Q ∈ P1.image (osAnc m n), (P.card : ℝ) * c ≤
      128 * Λ * Kr ^ 5 * (P1.filter fun p => osAnc m n p = Q).card)
    (hP1sum : (P1.card : ℝ) = ∑ Q ∈ P1.image (osAnc m n),
      ((P1.filter fun p => osAnc m n p = Q).card : ℝ))
    (hi1' : (Qh.card : ℝ) ≤ 4 * Kr ^ 2 * (P1.image (osAnc m n)).card)
    (hQhlow : 1 ≤ 4 * Λ ^ 3 * c * Qh.card) :
    (P.card : ℝ) ≤ 2048 * Λ ^ 4 * Kr ^ 7 * P1.card := by
  classical
  have hsum : (P.card : ℝ) * c * (P1.image (osAnc m n)).card ≤ 128 * Λ * Kr ^ 5 * P1.card := by
    calc (P.card : ℝ) * c * (P1.image (osAnc m n)).card
        = ∑ _Q ∈ P1.image (osAnc m n), (P.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ Q ∈ P1.image (osAnc m n), 128 * Λ * Kr ^ 5 *
          ((P1.filter fun p => osAnc m n p = Q).card : ℝ) := sum_le_sum hfib1
      _ = 128 * Λ * Kr ^ 5 * P1.card := by rw [← mul_sum, hP1sum]
  calc (P.card : ℝ) = P.card * 1 := by ring
    _ ≤ P.card * (4 * Λ ^ 3 * c * Qh.card) := mul_le_mul_of_nonneg_left hQhlow (Nat.cast_nonneg _)
    _ ≤ P.card * (4 * Λ ^ 3 * c * (4 * Kr ^ 2 * (P1.image (osAnc m n)).card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi1' (by positivity)) (Nat.cast_nonneg _)
    _ = 16 * Λ ^ 3 * Kr ^ 2 * ((P.card : ℝ) * c * (P1.image (osAnc m n)).card) := by ring
    _ ≤ 16 * Λ ^ 3 * Kr ^ 2 * (128 * Λ * Kr ^ 5 * P1.card) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2048 * Λ ^ 4 * Kr ^ 7 * P1.card := by ring

private theorem os62_coarse_mass {Λ Kr a c Q R : ℝ}
    (hΛ0 : 0 < Λ) (hc0 : 0 < c) (hR0 : 0 ≤ R)
    (hQhlow : 1 ≤ 4 * Λ ^ 3 * c * Q)
    (hP2card : Q ≤ 4 * Kr ^ 2 * R)
    (hK2 : 16 * Kr ^ 2 * Λ ^ 3 ≤ Λ * Λ ^ 2 * Λ ^ 3)
    (hΛac : Λ ^ 40 * c ≤ a) : Λ ^ 34 ≤ R * a := by
  have h1 : 1 ≤ Λ ^ 6 * c * R := by
    calc (1 : ℝ) ≤ 4 * Λ ^ 3 * c * Q := hQhlow
      _ ≤ 4 * Λ ^ 3 * c * (4 * Kr ^ 2 * R) :=
          mul_le_mul_of_nonneg_left hP2card
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ0.le 3)) hc0.le)
      _ = 16 * Kr ^ 2 * Λ ^ 3 * (c * R) := by ring
      _ ≤ Λ * Λ ^ 2 * Λ ^ 3 * (c * R) :=
          mul_le_mul_of_nonneg_right hK2 (mul_nonneg hc0.le hR0)
      _ = Λ ^ 6 * c * R := by ring
  have h2 : Λ ^ 40 ≤ Λ ^ 6 * (R * a) := by
    calc Λ ^ 40 = Λ ^ 40 * 1 := by ring
      _ ≤ Λ ^ 40 * (Λ ^ 6 * c * R) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hΛ0.le 40)
      _ = Λ ^ 6 * R * (Λ ^ 40 * c) := by ring
      _ ≤ Λ ^ 6 * R * a :=
          mul_le_mul_of_nonneg_left hΛac (mul_nonneg (pow_nonneg hΛ0.le 6) hR0)
      _ = Λ ^ 6 * (R * a) := by ring
  have h3 : Λ ^ 6 * Λ ^ 34 ≤ Λ ^ 6 * (R * a) := by
    calc Λ ^ 6 * Λ ^ 34 = Λ ^ 40 := by ring
      _ ≤ _ := h2
  exact le_of_mul_le_mul_left h3 (by positivity)

private theorem os62_fibre_mass {Λ Kr a c P F : ℝ}
    (hΛ20 : 2 ^ 20 ≤ Λ) (hΛ1 : 1 ≤ Λ)
    (ha0 : 0 < a) (hc0 : 0 < c) (hca : c ≤ a) (hF0 : 0 ≤ F)
    (hPlow : 1 ≤ Λ * c ^ 2 * P)
    (hfibQ0 : P * c ≤ 128 * Λ * Kr ^ 5 * F)
    (hK5 : 128 * Kr ^ 5 * Λ ^ 2 ≤ Λ * Λ ^ 5 * Λ ^ 2) :
    2 ≤ Λ ^ 20 * a * F := by
  have hpow : ∀ {i j : ℕ}, i ≤ j → Λ ^ i ≤ Λ ^ j := fun h => pow_le_pow_right₀ hΛ1 h
  have h1 : 1 ≤ Λ ^ 9 * a * F := by
    calc (1 : ℝ) ≤ Λ * c ^ 2 * P := hPlow
      _ = Λ * c * (P * c) := by ring
      _ ≤ Λ * c * (128 * Λ * Kr ^ 5 * F) := by gcongr
      _ = 128 * Kr ^ 5 * Λ ^ 2 * c * F := by ring
      _ ≤ Λ * Λ ^ 5 * Λ ^ 2 * a * F :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK5 hca hc0.le (by positivity))
            hF0
      _ ≤ Λ ^ 9 * a * F := by
          have : Λ * Λ ^ 5 * Λ ^ 2 = Λ ^ 8 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hpow (by norm_num)) ha0.le) hF0
  calc (2 : ℝ) ≤ Λ ^ 11 * 1 := by
        have : (2 : ℝ) ≤ Λ ^ 11 := (by linarith : (2 : ℝ) ≤ Λ).trans (le_self_pow₀ hΛ1 (by norm_num))
        linarith
    _ ≤ Λ ^ 11 * (Λ ^ 9 * a * F) := by gcongr
    _ = Λ ^ 20 * a * F := by ring

private theorem os62_local_union_bound {Λ a CQ m M F Y : ℝ}
    (hΛ20 : 2 ^ 20 ≤ Λ) (hΛ1 : 1 ≤ Λ) (hΛ0 : 0 < Λ)
    (hmΛ : m ≤ Λ) (hm1r : 1 ≤ m) (ha0 : 0 < a) (hCQ1 : 1 ≤ CQ)
    (hCQΛ : CQ ≤ Λ ^ 9) (hMQr : 0 < M) (hY0 : 0 ≤ Y)
    (hFa : 2 ≤ Λ ^ 20 * a * F)
    (h : min (M * F / 2) (M ^ 2 / (21600 * m * Λ ^ 8 * (CQ * M * a))) ≤ Y) :
    M ≤ Λ ^ 20 * a * Y := by
  have hpow : ∀ {i j : ℕ}, i ≤ j → Λ ^ i ≤ Λ ^ j := fun h => pow_le_pow_right₀ hΛ1 h
  rcases min_cases (M * F / 2)
    (M ^ 2 / (21600 * m * Λ ^ 8 * (CQ * M * a))) with hmin | hmin
  · rw [hmin.1] at h
    calc M = M * 2 / 2 := by ring
      _ ≤ M * (Λ ^ 20 * a * F) / 2 := by gcongr
      _ = Λ ^ 20 * a * (M * F / 2) := by ring
      _ ≤ Λ ^ 20 * a * Y := mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg hΛ0.le 20) ha0.le)
  · rw [hmin.1] at h
    have hden : 0 < 21600 * m * Λ ^ 8 * (CQ * M * a) := by
      have : (0 : ℝ) < m := by linarith
      positivity
    have h' := h
    rw [div_le_iff₀ hden] at h'
    have hc19 : 21600 * m * Λ ^ 8 * CQ ≤ Λ ^ 20 := by
      calc 21600 * m * Λ ^ 8 * CQ ≤ Λ * Λ * Λ ^ 8 * Λ ^ 9 := by
            gcongr
            · linarith
        _ = Λ ^ 19 := by ring
        _ ≤ Λ ^ 20 := hpow (by norm_num)
    have : M * M ≤ M * (Λ ^ 20 * a * Y) := by
      calc M * M = M ^ 2 := by ring
        _ ≤ Y * (21600 * m * Λ ^ 8 * (CQ * M * a)) := h'
        _ = M * ((21600 * m * Λ ^ 8 * CQ) * a * Y) := by ring
        _ ≤ M * (Λ ^ 20 * a * Y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc19 ha0.le) hY0) hMQr.le
    exact le_of_mul_le_mul_left this hMQr

private theorem os62_combine_incidence_bounds {Λ Kr a X Y Z M MΔ MQ : ℝ}
    (hΛ20 : 2 ^ 20 ≤ Λ) (hΛ0 : 0 < Λ) (hKr1 : 1 ≤ Kr)
    (hKp : ∀ k : ℕ, Kr ^ k ≤ Λ ^ k)
    (ha0 : 0 < a) (hX0 : 0 ≤ X) (hZ0 : 0 ≤ Z)
    (hMr : 0 < M) (hMΔr : 0 < MΔ) (hMQr : 0 < MQ)
    (hMlow : 1 ≤ 2 * Λ * a ^ 2 * M)
    (h63 : Λ ^ 28 * MΔ ≤ X * a)
    (h64 : MQ ≤ Λ ^ 20 * a * Y)
    (h53r : X * Y * M ≤ 46592 * Kr ^ 4 * Z * MΔ * MQ) :
    Λ ^ 2 ≤ Z * a ^ 4 := by
  have hprod : Λ ^ 28 * MΔ * MQ ≤ X * a * (Λ ^ 20 * a * Y) :=
    mul_le_mul h63 h64 hMQr.le (mul_nonneg hX0 ha0.le)
  have hkey : Λ ^ 28 * M ≤ 46592 * Λ ^ 20 * Kr ^ 4 * a ^ 2 * Z := by
    have : (MΔ * MQ : ℝ) * (Λ ^ 28 * M) ≤ (MΔ * MQ) * (46592 * Λ ^ 20 * Kr ^ 4 * a ^ 2 * Z) := by
      calc (MΔ * MQ : ℝ) * (Λ ^ 28 * M) = (Λ ^ 28 * MΔ * MQ) * M := by ring
        _ ≤ (X * a * (Λ ^ 20 * a * Y)) * M := by gcongr
        _ = Λ ^ 20 * a ^ 2 * (X * Y * M) := by ring
        _ ≤ Λ ^ 20 * a ^ 2 * (46592 * Kr ^ 4 * Z * MΔ * MQ) := by gcongr
        _ = (MΔ * MQ) * (46592 * Λ ^ 20 * Kr ^ 4 * a ^ 2 * Z) := by ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hfin : Λ ^ 28 ≤ Λ ^ 26 * (Z * a ^ 4) := by
    calc Λ ^ 28 = Λ ^ 28 * 1 := by ring
      _ ≤ Λ ^ 28 * (2 * Λ * a ^ 2 * M) := by gcongr
      _ = 2 * Λ * a ^ 2 * (Λ ^ 28 * M) := by ring
      _ ≤ 2 * Λ * a ^ 2 * (46592 * Λ ^ 20 * Kr ^ 4 * a ^ 2 * Z) := by gcongr
      _ = 93184 * Kr ^ 4 * Λ ^ 21 * (Z * a ^ 4) := by ring
      _ ≤ Λ * Λ ^ 4 * Λ ^ 21 * (Z * a ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) (hKp 4) (pow_nonneg (by linarith) 4) (by linarith))
            (pow_nonneg hΛ0.le 21)) (mul_nonneg hZ0 (pow_nonneg ha0.le 4))
      _ = Λ ^ 26 * (Z * a ^ 4) := by ring
  have : Λ ^ 26 * Λ ^ 2 ≤ Λ ^ 26 * (Z * a ^ 4) := by
    calc Λ ^ 26 * Λ ^ 2 = Λ ^ 28 := by ring
      _ ≤ _ := hfin
  exact le_of_mul_le_mul_left this (by positivity)

private theorem os62_rescaled_union {m n K : ℕ} {s t Λ Kr a c Δ : ℝ}
    {P P1 : Finset (ℤ × ℤ)} {Q0 : ℤ × ℤ} {MQ : ℕ} {TQ : Finset (ℤ × ℤ)}
    (hmn : m ≤ n) (hnm : n - m = m) (hm1 : 1 ≤ m) (hm1r : (1 : ℝ) ≤ m)
    (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (hΛ20 : 2 ^ 20 ≤ Λ) (hΛ1 : 1 ≤ Λ) (hΛ0 : 0 < Λ) (hmΛ : (m : ℝ) ≤ Λ)
    (hKr : Kr = (K : ℝ) + 1) (hKr1 : 1 ≤ Kr) (hKrΛ : Kr ≤ Λ)
    (hΔ : Δ = FrostmanDyadic.side m) (ha : a = Δ ^ s) (hc : c = Δ ^ t)
    (ha0 : 0 < a) (hc0 : 0 < c) (hca : c ≤ a)
    (hPnc : IsDyadicNonconcentrated n t Λ P) (hP1P : P1 ⊆ P)
    (hQ0 : Q0 ∈ P1.image (osAnc m n)) (hMQ0 : 0 < MQ)
    (hfibQ0 : (P.card : ℝ) * c ≤ 128 * Λ * Kr ^ 5 * (P1.filter fun p => osAnc m n p = Q0).card)
    (hK5 : 128 * Kr ^ 5 * Λ ^ 2 ≤ Λ * Λ ^ 5 * Λ ^ 2)
    (hPlow : 1 ≤ Λ * c ^ 2 * P.card)
    (hnice : OSNice m s (98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * Λ ^ 3)) MQ
      ((P1.filter fun p => osAnc m n p = Q0).image (osResc m n Q0)) TQ) :
    (MQ : ℝ) ≤ Λ ^ 20 * a * TQ.card := by
  classical
  set F := P1.filter fun p => osAnc m n p = Q0 with hFdef
  set P' := F.image (osResc m n Q0) with hP'def
  have hFP : F ⊆ P := (filter_subset _ _).trans hP1P
  have hFne : F.Nonempty := by
    obtain ⟨p, hp, hpQ⟩ := mem_image.mp hQ0
    exact ⟨p, mem_filter.mpr ⟨hp, hpQ⟩⟩
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  have hP'card : P'.card = F.card := card_image_of_injective _ (osResc_injective m n Q0)
  have hP'u : ∀ q ∈ P', OSUnitCell m q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have h := osResc_unitCell (mem_filter.mp hp).2
    rwa [hnm] at h
  have hP'nc : IsDyadicNonconcentrated m s (Λ ^ 8) P' := by
    have h := nonconc_resc hmn hPnc hFP Q0 hFne
    rw [hnm] at h
    refine (h.of_le_exp hs0.le hst.le).mono_const ?_
    rw [← hΔ, ← hc, div_le_iff₀ hFpos]
    calc Λ * c * P.card = Λ * ((P.card : ℝ) * c) := by ring
      _ ≤ Λ * (128 * Λ * Kr ^ 5 * F.card) := by gcongr
      _ = 128 * Kr ^ 5 * Λ ^ 2 * F.card := by ring
      _ ≤ Λ * Λ ^ 5 * Λ ^ 2 * F.card := mul_le_mul_of_nonneg_right hK5 (Nat.cast_nonneg _)
      _ = Λ ^ 8 * F.card := by ring
  unfold OSNice at hnice
  choose! Tf' hTf'sub hTf'nc hTf'card hTf'meet using hnice
  set CQ : ℝ := 98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * Λ ^ 3) with hCQ
  have hCQeq : CQ = 29503488 * Kr ^ 4 * Λ ^ 3 := by rw [hCQ]; try rw [← hKr]
                                                    ring
  have hCQ1 : 1 ≤ CQ := by
    rw [hCQeq]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hKr1)) (one_le_pow₀ hΛ1)
  have hCQΛ : CQ ≤ Λ ^ 9 := by
    rw [hCQ, ← hKr]
    calc 98 * (4704 * (64 * Kr ^ 3) * Kr * Λ ^ 3) = 29503488 * Kr ^ 4 * Λ ^ 3 := by ring
      _ ≤ (Λ * Λ) * Λ ^ 4 * Λ ^ 3 := by
          gcongr
          · nlinarith
      _ = Λ ^ 9 := by ring
  have hMQr : (0 : ℝ) < MQ := by exact_mod_cast hMQ0
  have h := os_card_union_ge (n := m) (P := P') (Tf := Tf') hP'u
    (fun q hq T hT' => hTf'meet q hq T hT') (s := s) (t := s) (θ := 1) (CP := Λ ^ 8) (CT := CQ)
    (m := MQ) (M := MQ) hs0.le hs1.le zero_le_one le_rfl (by ring) hCQ1 hP'nc hTf'nc
    hMQr (fun q hq => by rw [hTf'card q hq]) (fun q hq => by rw [hTf'card q hq]) hm1
  rw [← hΔ, ← ha, Real.rpow_one] at h
  have hU : ((P'.biUnion Tf').card : ℝ) ≤ (TQ).card := by
    exact_mod_cast card_le_card (biUnion_subset.mpr fun q hq => hTf'sub q hq)
  have hFa : 2 ≤ Λ ^ 20 * a * F.card :=
    os62_fibre_mass hΛ20 hΛ1 ha0 hc0 hca (Nat.cast_nonneg _) hPlow hfibQ0 hK5
  rw [hP'card] at h
  exact os62_local_union_bound hΛ20 hΛ1 hΛ0 hmΛ hm1r ha0 hCQ1 hCQΛ hMQr
    (Nat.cast_nonneg _) hFa (h.trans hU)

private theorem os62_finish_refinement {m n K b NA : ℕ} {s t t' θ Λ Kr a c Δ : ℝ}
    {P P0 P1 Qh T0 : Finset (ℤ × ℤ)} {Tf Tp' Tp TΔf TQ : ℤ × ℤ → Finset (ℤ × ℤ)}
    {M MΔ : ℕ} {MQ : ℤ × ℤ → ℕ}
    (hNA : NA = b + 28) (hmn : m ≤ n) (hnm : n - m = m)
    (hm1 : 1 ≤ m) (hm1r : (1 : ℝ) ≤ m)
    (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht't : t' ≤ t) (hst' : s < t')
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (ht'eq : t' = s * θ + (1 - θ))
    (hb : 60 ≤ (b : ℝ) * (1 - θ))
    (hΛ20 : 2 ^ 20 ≤ Λ) (hΛ1 : 1 ≤ Λ) (hΛ0 : 0 < Λ) (hmΛ : (m : ℝ) ≤ Λ)
    (hKr : Kr = (K : ℝ) + 1) (hKr1 : 1 ≤ Kr) (hKrΛ : Kr ≤ Λ)
    (hΔ : Δ = FrostmanDyadic.side m) (hΔ0 : 0 < Δ)
    (ha : a = Δ ^ s) (hc : c = Δ ^ t) (ha0 : 0 < a) (hc0 : 0 < c) (hca : c ≤ a)
    (hΛac : Λ ^ 40 * c ≤ a)
    (hP : ∀ p ∈ P, OSUnitCell n p) (hPnc : IsDyadicNonconcentrated n t Λ P)
    (hPΔ : ((P.image (osAnc m n)).card : ℝ) ≤ Λ * Δ ^ (-t))
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hM0 : 0 < M) (hMlow : 1 ≤ 2 * Λ * a ^ 2 * M)
    (hTp' : ∀ p ∈ P, Tp' p ⊆ Tf p ∧ (Tp' p).card = M ∧
      IsDyadicNonconcentrated n s (40 * Λ ^ 2) (Tp' p))
    (hTp'nc : ∀ p ∈ P, IsDyadicNonconcentrated n s (Λ ^ 3) (Tp' p))
    (hP0P : P0 ⊆ P) (hT0 : T0 = P0.biUnion Tp')
    (hQhnc4 : IsDyadicNonconcentrated m t (4 * Λ ^ 3) Qh)
    (himg : P0.image (osAnc m n) = Qh)
    (hfibeq : ∀ Q ∈ Qh, (P0.filter fun p => osAnc m n p = Q) = P.filter fun p => osAnc m n p = Q)
    (hheavy' : ∀ Q ∈ Qh, (P.card : ℝ) * c ≤ 2 * Λ * (P.filter fun p => osAnc m n p = Q).card)
    (hPlow : 1 ≤ Λ * c ^ 2 * P.card) (hQhlow : 1 ≤ 4 * Λ ^ 3 * c * Qh.card)
    (hP1sub : P1 ⊆ P0) (hP1ne : P1.Nonempty)
    (hi1 : Qh.card ≤ 4 * (K + 1) ^ 2 * (P1.image (osAnc m n)).card)
    (hi2 : ∀ Q ∈ P1.image (osAnc m n), (P0.filter fun p => osAnc m n p = Q).card ≤
      64 * (K + 1) ^ 5 * (P1.filter fun p => osAnc m n p = Q).card)
    (hii : ∀ p ∈ P1, Tp p ⊆ Tp' p ∧ (M : ℝ) ≤ 64 * (K + 1) ^ 4 * (Tp p).card)
    (hMΔ : 0 < MΔ)
    (hiii : ∀ Q ∈ P1.image (osAnc m n), (TΔf Q).card = MΔ ∧
      IsDyadicNonconcentrated m s (16 * (K + 1) ^ 3 * Λ ^ 3) (TΔf Q) ∧
      ∀ U ∈ TΔf Q, OSSlopeOK m U ∧ osMeets m Q U)
    (hanc : ∀ p ∈ P1, ∀ T ∈ Tp p, osAnc m n T ∈ TΔf (osAnc m n p))
    (hiv : ∀ Q ∈ P1.image (osAnc m n), 0 < MQ Q ∧
      OSNice m s (98 * (4704 * (64 * (K + 1) ^ 3) * (K + 1) * Λ ^ 3)) (MQ Q)
        ((P1.filter fun p => osAnc m n p = Q).image (osResc m n Q)) (TQ Q))
    (h53 : ∀ Q ∈ P1.image (osAnc m n), (((P1.image (osAnc m n)).biUnion TΔf).card : ℝ) *
      (TQ Q).card * M ≤ 46592 * (K + 1) ^ 4 * T0.card * MΔ * MQ Q)
    (hA : ∀ (R : Finset (ℤ × ℤ)) (Uf : ℤ × ℤ → Finset (ℤ × ℤ)),
        (∀ p ∈ R, OSUnitCell n p) → IsDyadicNonconcentrated n t (Λ ^ NA) R →
        ((R.image (osAnc m n)).card : ℝ) ≤ Λ ^ NA * Δ ^ (-t) →
        (∀ p ∈ R, ∀ T ∈ Uf p, OSSlopeOK n T ∧ osMeets n p T) →
        (∀ p ∈ R, IsDyadicNonconcentrated n s (Λ ^ NA) (Uf p)) →
        Λ ^ NA * Δ ^ (-(4 * s)) < ((R.biUnion Uf).card : ℝ) ∨
          Λ ^ NA * Δ ^ (-(2 * s)) < (((R.biUnion Uf).image (osAnc m n)).card : ℝ)) :
    Λ * Δ ^ (-(4 * s)) < ((P.biUnion Tf).card : ℝ) := by
  classical
  have hpow : ∀ {i j : ℕ}, i ≤ j → Λ ^ i ≤ Λ ^ j := fun h => pow_le_pow_right₀ hΛ1 h
  have hP1P : P1 ⊆ P := hP1sub.trans hP0P
  have hP1img : P1.image (osAnc m n) ⊆ Qh := by
    rw [← himg]; exact image_subset_image hP1sub
  -- `|P| ≤ 2048 Λ⁴ Kr⁷ |P₁|`
  have hfib1 : ∀ Q ∈ P1.image (osAnc m n), (P.card : ℝ) * c ≤
      128 * Λ * Kr ^ 5 * (P1.filter fun p => osAnc m n p = Q).card := by
    intro Q hQ
    have h2 := hi2 Q hQ
    rw [hfibeq Q (hP1img hQ)] at h2
    have h2' : ((P.filter fun p => osAnc m n p = Q).card : ℝ) ≤
        64 * Kr ^ 5 * (P1.filter fun p => osAnc m n p = Q).card := by
      rw [hKr]; exact_mod_cast h2
    calc (P.card : ℝ) * c ≤ 2 * Λ * (P.filter fun p => osAnc m n p = Q).card := hheavy' Q (hP1img hQ)
      _ ≤ 2 * Λ * (64 * Kr ^ 5 * (P1.filter fun p => osAnc m n p = Q).card) := by gcongr
      _ = 128 * Λ * Kr ^ 5 * (P1.filter fun p => osAnc m n p = Q).card := by ring
  have hP1sum : (P1.card : ℝ) = ∑ Q ∈ P1.image (osAnc m n),
      ((P1.filter fun p => osAnc m n p = Q).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image (osAnc m n) P1
  have hi1' : (Qh.card : ℝ) ≤ 4 * Kr ^ 2 * (P1.image (osAnc m n)).card := by
    rw [hKr]; exact_mod_cast hi1
  have hPP1 : (P.card : ℝ) ≤ 2048 * Λ ^ 4 * Kr ^ 7 * P1.card :=
    os62_refined_cardinality hΛ0 hc0 hKr1 hfib1 hP1sum hi1' hQhlow
  ---------------------------------------------------------------- Theorem A.1 for `(P₁, T_p)`
  have hNA13 : 13 ≤ NA := by omega
  have hP1nc : IsDyadicNonconcentrated n t (Λ ^ NA) P1 := by
    refine (hPnc.of_subset hP1P hP1ne hPP1).mono_const ?_
    calc 2048 * Λ ^ 4 * Kr ^ 7 * Λ ≤ Λ * Λ ^ 4 * Λ ^ 7 * Λ := by gcongr; linarith only [hΛ20]
      _ = Λ ^ 13 := by ring
      _ ≤ Λ ^ NA := hpow hNA13
  have hTpsub : ∀ p ∈ P1, Tp p ⊆ Tf p := fun p hp => (hii p hp).1.trans (hTp' p (hP1P hp)).1
  have hTpnc : ∀ p ∈ P1, IsDyadicNonconcentrated n s (Λ ^ NA) (Tp p) := by
    intro p hp
    obtain ⟨hsub, hMle⟩ := hii p hp
    have hcard : ((Tp' p).card : ℝ) = M := by exact_mod_cast (hTp' p (hP1P hp)).2.1
    have hne : (Tp p).Nonempty := by
      rw [← card_pos]
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
      have : (0 : ℝ) < (Tp p).card := by
        by_contra h; push Not at h
        have hMnonpos : (M : ℝ) ≤ 0 := hMle.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
        exact (not_lt_of_ge hMnonpos) hMr
      exact_mod_cast this
    have hr : ((Tp' p).card : ℝ) ≤ 64 * Kr ^ 4 * (Tp p).card := by rw [hcard, hKr]; exact hMle
    refine ((hTp'nc p (hP1P hp)).of_subset hsub hne hr).mono_const ?_
    calc 64 * Kr ^ 4 * Λ ^ 3 ≤ Λ * Λ ^ 4 * Λ ^ 3 := by gcongr; linarith only [hΛ20]
      _ = Λ ^ 8 := by ring
      _ ≤ Λ ^ NA := hpow (by omega)
  have hP1Δ : ((P1.image (osAnc m n)).card : ℝ) ≤ Λ ^ NA * Δ ^ (-t) := by
    calc ((P1.image (osAnc m n)).card : ℝ) ≤ (P.image (osAnc m n)).card := by
          exact_mod_cast card_le_card (image_subset_image hP1P)
      _ ≤ Λ * Δ ^ (-t) := hPΔ
      _ ≤ Λ ^ NA * Δ ^ (-t) := by gcongr; exact (pow_one Λ).symm.le.trans (hpow (by omega))
  have hUP : P1.biUnion Tp ⊆ P.biUnion Tf := by
    intro T hT'
    obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT'
    exact mem_biUnion.mpr ⟨p, hP1P hp, hTpsub p hp hTp⟩
  have hT0P : T0 ⊆ P.biUnion Tf := by
    rw [hT0]
    intro T hT'
    obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT'
    exact mem_biUnion.mpr ⟨p, hP0P hp, (hTp' p (hP0P hp)).1 hTp⟩
  have e4 : Δ ^ (-(4 * s)) * a ^ 4 = 1 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hΔ0.le, ← Real.rpow_add hΔ0]
    rw [show -(4 * s) + s * ((4 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have e2 : Δ ^ (-(2 * s)) * a ^ 2 = 1 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hΔ0.le, ← Real.rpow_add hΔ0]
    rw [show -(2 * s) + s * ((2 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have hΔ4 : 0 < Δ ^ (-(4 * s)) := Real.rpow_pos_of_pos hΔ0 _
  have hgoal : ∀ Z : ℝ, Λ < Z * a ^ 4 → Z ≤ (P.biUnion Tf).card → Λ * Δ ^ (-(4 * s)) <
      (P.biUnion Tf).card := by
    intro Z hZ hZle
    calc Λ * Δ ^ (-(4 * s)) < Z * a ^ 4 * Δ ^ (-(4 * s)) := by gcongr
      _ = Z * (Δ ^ (-(4 * s)) * a ^ 4) := by ring
      _ = Z := by rw [e4, mul_one]
      _ ≤ (P.biUnion Tf).card := hZle
  rcases hA P1 Tp (fun p hp => hP p (hP1P hp)) hP1nc hP1Δ
    (fun p hp T hT' => hT p (hP1P hp) T (hTpsub p hp hT')) hTpnc with hcase | hcase
  · ---------------------------------------------------------------- first alternative
    refine hgoal ((P1.biUnion Tp).card) ?_ (by exact_mod_cast card_le_card hUP)
    have h := mul_lt_mul_of_pos_right hcase (by positivity : (0 : ℝ) < a ^ 4)
    calc Λ ≤ Λ ^ NA := (pow_one Λ).symm.le.trans (hpow (by omega))
      _ = Λ ^ NA * Δ ^ (-(4 * s)) * a ^ 4 := by rw [mul_assoc, e4, mul_one]
      _ < _ := h
  ---------------------------------------------------------------- second alternative
  set P2 := P1.image (osAnc m n) with hP2def
  set TΔ := P2.biUnion TΔf with hTΔdef
  have hTΔsub : (P1.biUnion Tp).image (osAnc m n) ⊆ TΔ := by
    intro U hU
    obtain ⟨T, hT', rfl⟩ := mem_image.mp hU
    obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT'
    exact mem_biUnion.mpr ⟨osAnc m n p, mem_image_of_mem _ hp, hanc p hp T hTp⟩
  have hAcase : Λ ^ (b + 28) < (TΔ.card : ℝ) * a ^ 2 := by
    have h1 : ((((P1.biUnion Tp).image (osAnc m n)).card : ℝ)) ≤ TΔ.card := by
      exact_mod_cast card_le_card hTΔsub
    have h := mul_lt_mul_of_pos_right (hcase.trans_le h1) (by positivity : (0 : ℝ) < a ^ 2)
    calc Λ ^ (b + 28) = Λ ^ NA * (Δ ^ (-(2 * s)) * a ^ 2) := by rw [e2, mul_one, hNA]
      _ = Λ ^ NA * Δ ^ (-(2 * s)) * a ^ 2 := by ring
      _ < _ := h
  have hP2ne : P2.Nonempty := hP1ne.image _
  obtain ⟨Q0, hQ0⟩ := hP2ne
  have hP2u : ∀ Q ∈ P2, OSUnitCell m Q := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    exact OSUnitCell_ancestor hmn (hP p (hP1P hp))
  have hKp : ∀ k : ℕ, Kr ^ k ≤ Λ ^ k := fun k => pow_le_pow_left₀ (by linarith only [hKr1]) hKrΛ k
  have hK2 : 16 * Kr ^ 2 * Λ ^ 3 ≤ Λ * Λ ^ 2 * Λ ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hΛ20]) (hKp 2) (by positivity) hΛ0.le)
      (by positivity)
  have hK5 : 128 * Kr ^ 5 * Λ ^ 2 ≤ Λ * Λ ^ 5 * Λ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hΛ20]) (hKp 5) (by positivity) hΛ0.le)
      (by positivity)
  ---- (6.3): Corollary 2.14 for `(P₂, T_Δ)`
  have hP2card : (Qh.card : ℝ) ≤ 4 * Kr ^ 2 * P2.card := hi1'
  have hP2nc : IsDyadicNonconcentrated m t' (Λ ^ 6) P2 := by
    refine ((hQhnc4.of_subset hP1img ⟨Q0, hQ0⟩ hP2card).of_le_exp (by linarith only [hs0, hst']) ht't).mono_const ?_
    calc 4 * Kr ^ 2 * (4 * Λ ^ 3) = 16 * Kr ^ 2 * Λ ^ 3 := by ring
      _ ≤ Λ * Λ ^ 2 * Λ ^ 3 := hK2
      _ ≤ Λ ^ 6 := by
        calc Λ * Λ ^ 2 * Λ ^ 3 = Λ ^ 6 := by ring
          _ ≤ Λ ^ 6 := le_rfl
  have hMΔr : (0 : ℝ) < MΔ := by exact_mod_cast hMΔ
  have hCor : min ((MΔ : ℝ) * P2.card / 2)
      ((MΔ : ℝ) ^ 2 / (21600 * (m : ℝ) * Λ ^ 6 * (Λ ^ 7 * MΔ * a) ^ θ)) ≤ TΔ.card := by
    have h := os_card_union_ge (n := m) (P := P2) (Tf := TΔf) hP2u
      (fun Q hQ U hU => (hiii Q hQ).2.2 U hU) (s := s) (t := t') (θ := θ) (CP := Λ ^ 6)
      (CT := Λ ^ 7) (m := MΔ) (M := MΔ) hs0.le hs1.le hθ0 hθ1.le ht'eq (one_le_pow₀ hΛ1) hP2nc
      (fun Q hQ => (hiii Q hQ).2.1.mono_const (by
        calc 16 * (K + 1 : ℝ) ^ 3 * Λ ^ 3 = 16 * Kr ^ 3 * Λ ^ 3 := by rw [hKr]
          _ ≤ Λ * Λ ^ 3 * Λ ^ 3 := by gcongr; linarith only [hΛ20]
          _ = Λ ^ 7 := by ring))
      hMΔr (fun Q hQ => by rw [(hiii Q hQ).1]) (fun Q hQ => by rw [(hiii Q hQ).1]) hm1
    rw [← hΔ, ← ha] at h
    exact h
  have hP2a : Λ ^ 34 ≤ (P2.card : ℝ) * a :=
    os62_coarse_mass hΛ0 hc0 (Nat.cast_nonneg _) hQhlow hP2card hK2 hΛac
  have h63 : Λ ^ 28 * MΔ ≤ TΔ.card * a :=
    os62_case2 hΛ20 hmΛ hm1r ha0 hθ1 hb hMΔr hAcase hCor hP2a
  ---- (6.4): Corollary 2.14 inside `Q₀`
  obtain ⟨hMQ0, hnice⟩ := hiv Q0 hQ0
  have hMQr : (0 : ℝ) < MQ Q0 := by exact_mod_cast hMQ0
  have h64 : (MQ Q0 : ℝ) ≤ Λ ^ 20 * a * (TQ Q0).card :=
    os62_rescaled_union hmn hnm hm1 hm1r hs0 hs1 hst hΛ20 hΛ1 hΛ0 hmΛ
      hKr hKr1 hKrΛ hΔ ha hc ha0 hc0 hca hPnc hP1P hQ0 hMQ0 (hfib1 Q0 hQ0) hK5 hPlow hnice
  ---- (5.3)
  have h53' := h53 Q0 hQ0
  set X : ℝ := (TΔ.card : ℝ) with hX
  set Y : ℝ := ((TQ Q0).card : ℝ) with hY
  set Z : ℝ := (T0.card : ℝ) with hZ
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hY0 : 0 ≤ Y := Nat.cast_nonneg _
  have hZ0 : 0 ≤ Z := Nat.cast_nonneg _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h53r : X * Y * M ≤ 46592 * Kr ^ 4 * Z * MΔ * MQ Q0 := by rw [hKr]; exact_mod_cast h53'
  have hZ2 : Λ ^ 2 ≤ Z * a ^ 4 :=
    os62_combine_incidence_bounds hΛ20 hΛ0 hKr1 hKp ha0 hX0 hZ0 hMr hMΔr hMQr hMlow h63 h64 h53r
  refine hgoal Z ?_ (by rw [hZ]; exact_mod_cast card_le_card hT0P)
  calc Λ < Λ ^ 2 := by
        rw [pow_two]
        simpa only [mul_one] using mul_lt_mul_of_pos_left (by linarith only [hΛ20] : 1 < Λ) hΛ0
    _ ≤ Z * a ^ 4 := hZ2

/-- **Theorem 6.2, `Λ`-form.** -/
theorem os_thm_62_Lambda {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ k₀ : ℕ, ∀ m ≥ k₀, ∀ Λ : ℝ, 2 ^ 20 * ((m : ℝ) + 5) ≤ Λ →
      Λ ^ N ≤ FrostmanDyadic.side m ^ (-κ) →
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
        (∀ p ∈ P, OSUnitCell (2 * m) p) → IsDyadicNonconcentrated (2 * m) t Λ P →
        ((P.image (osAnc m (2 * m))).card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-t) →
        (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T) →
        (∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s Λ (Tf p)) →
        Λ * FrostmanDyadic.side m ^ (-(4 * s)) < ((P.biUnion Tf).card : ℝ) := by
  classical
  obtain ⟨η, hη, kA, hA⟩ := os_thm_A1_Lambda hs0 hs1 hst ht2
  set t' := min t 1 with ht'def
  have ht't : t' ≤ t := min_le_left _ _
  have hst' : s < t' := lt_min hst hs1
  set θ := (1 - t') / (1 - s) with hθdef
  have h1s : 0 < 1 - s := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [min_le_right t 1]) h1s.le
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one h1s]; linarith
  have ht'eq : t' = s * θ + (1 - θ) := by rw [hθdef]; field_simp; ring
  set b : ℕ := ⌈60 / (1 - θ)⌉₊ with hbdef
  have hb : 60 ≤ (b : ℝ) * (1 - θ) := by
    have := Nat.le_ceil (60 / (1 - θ))
    rw [div_le_iff₀ (by linarith)] at this
    exact this
  set NA := b + 28 with hNA
  refine ⟨38 * NA, min η (t - s), lt_min hη (by linarith), max kA 1, ?_⟩
  intro m hm Λ hΛ hΛN P Tf hP hPnc hPΔ hT hTnc
  have hmA : kA ≤ m := le_of_max_le_left hm
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  set n := 2 * m with hn
  have hmn : m ≤ n := by omega
  have hnm : n - m = m := by omega
  have hn2 : 2 ≤ n := by omega
  set Δ := FrostmanDyadic.side m with hΔ
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have hΔ1 : Δ ≤ 1 := by
    rw [hΔ]; unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hΛ20 : 2 ^ 20 ≤ Λ := by linarith only [hΛ, hm0]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ20]
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hmΛ : (m : ℝ) ≤ Λ := by linarith only [hΛ, hm0]
  set K := 2 * n + 4 with hK
  set Kr : ℝ := (K : ℝ) + 1 with hKr
  have hKrΛ : Kr ≤ Λ := by rw [hKr, hK, hn]; push_cast; linarith only [hΛ, hm0]
  have hKr1 : 1 ≤ Kr := by rw [hKr]; linarith only [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hpow : ∀ {i j : ℕ}, i ≤ j → Λ ^ i ≤ Λ ^ j := fun h => pow_le_pow_right₀ hΛ1 h
  -- `a = Δ^s`, `c = Δ^t`
  set a := Δ ^ s with ha
  set c := Δ ^ t with hc
  have ha0 : 0 < a := Real.rpow_pos_of_pos hΔ0 s
  have hc0 : 0 < c := Real.rpow_pos_of_pos hΔ0 t
  have hca : c ≤ a := Real.rpow_le_rpow_of_exponent_ge hΔ0 hΔ1 hst.le
  have hδs : FrostmanDyadic.side n ^ s = a ^ 2 := by
    rw [hn, side_two_mul_rpow, ha, ← Real.rpow_natCast, ← Real.rpow_mul hΔ0.le]; ring_nf; rfl
  have hδt : FrostmanDyadic.side n ^ t = c ^ 2 := by
    rw [hn, side_two_mul_rpow, hc, ← Real.rpow_natCast, ← Real.rpow_mul hΔ0.le]; ring_nf; rfl
  have hcneg : c * Δ ^ (-t) = 1 := rpow_neg_mul_self hΔ0 t
  clear_value a c
  -- `Λ^40 ≤ Δ^{-(t-s)} = a / c`
  have hΛac : Λ ^ 40 * c ≤ a := by
    have h1 : Λ ^ 40 ≤ Δ ^ (-min η (t - s)) := (hpow (by omega)).trans hΛN
    have h2 : Δ ^ (-min η (t - s)) ≤ Δ ^ (-(t - s)) :=
      Real.rpow_le_rpow_of_exponent_ge hΔ0 hΔ1 (by linarith only [min_le_right η (t - s)])
    have h3 : Δ ^ (-(t - s)) * c = a := by
      rw [hc, ha, ← Real.rpow_add hΔ0]; ring_nf
    calc Λ ^ 40 * c ≤ Δ ^ (-(t - s)) * c := by gcongr; exact h1.trans h2
      _ = a := h3
  ---------------------------------------------------------------- equal sizes (Lemma 2.7)
  obtain ⟨M, hM0, hMlow, Tp', hTp'⟩ := os_equalize_tubes hn2 hΛ1 hP hT hTnc
  rw [hδs] at hMlow
  have hTp'nc : ∀ p ∈ P, IsDyadicNonconcentrated n s (Λ ^ 3) (Tp' p) := fun p hp =>
    (hTp' p hp).2.2.mono_const (by
      calc 40 * Λ ^ 2 ≤ Λ * Λ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hΛ20]) (pow_nonneg hΛ0.le 2)
        _ = Λ ^ 3 := by ring)
  ---------------------------------------------------------------- heavy squares
  obtain ⟨Qh, hQhsub, hPh, hheavy, hQhnc⟩ := os_heavy_squares hmn hPnc
  set P0 := P.filter fun p => osAnc m n p ∈ Qh with hP0
  have hP0P : P0 ⊆ P := filter_subset _ _
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPnc.1.card_pos
  have hP0ne : P0.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < P0.card := by linarith only [hPh, hPpos]
    exact_mod_cast this
  have hP0u : ∀ p ∈ P0, OSUnitCell n p := fun p hp => hP p (hP0P hp)
  have hImgP : ((P.image (osAnc m n)).card : ℝ) * c ≤ Λ := by
    calc ((P.image (osAnc m n)).card : ℝ) * c ≤ Λ * Δ ^ (-t) * c := by gcongr
      _ = Λ := by rw [mul_assoc, mul_comm (Δ ^ (-t)), hcneg, mul_one]
  have hQhnc4 : IsDyadicNonconcentrated m t (4 * Λ ^ 3) Qh := by
    refine hQhnc.mono_const ?_
    calc 4 * Λ ^ 2 * (P.image (osAnc m n)).card * Δ ^ t
        = 4 * Λ ^ 2 * (((P.image (osAnc m n)).card : ℝ) * c) := by rw [hc]; ring
      _ ≤ 4 * Λ ^ 2 * Λ := by gcongr
      _ = 4 * Λ ^ 3 := by ring
  have himg : P0.image (osAnc m n) = Qh := by
    ext Q; constructor
    · intro hQ; obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ; exact (mem_filter.mp hp).2
    · intro hQ
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hQhsub hQ)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, hQ⟩)
  have hfibeq : ∀ Q ∈ Qh, (P0.filter fun p => osAnc m n p = Q) = P.filter fun p => osAnc m n p = Q := by
    intro Q hQ; ext p
    constructor
    · intro h; obtain ⟨h1, h2⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨(mem_filter.mp h1).1, h2⟩
    · intro h; obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, h2 ▸ hQ⟩, h2⟩
  -- heavy: `|P| Δ^t ≤ 2 Λ |P ∩ Q|`
  have hheavy' : ∀ Q ∈ Qh, (P.card : ℝ) * c ≤ 2 * Λ * (P.filter fun p => osAnc m n p = Q).card := by
    intro Q hQ
    have h := hheavy Q hQ
    unfold osFib at h
    calc (P.card : ℝ) * c ≤ 2 * (P.image (osAnc m n)).card *
          ((P.filter fun p => osAnc m n p = Q).card : ℝ) * c := by gcongr
      _ = 2 * (((P.image (osAnc m n)).card : ℝ) * c) * (P.filter fun p => osAnc m n p = Q).card := by
          ring
      _ ≤ 2 * Λ * (P.filter fun p => osAnc m n p = Q).card :=
          mul_le_mul_of_nonneg_right (by linarith only [hImgP]) (Nat.cast_nonneg _)
  have hPlow : 1 ≤ Λ * c ^ 2 * P.card := by
    have := one_le_nonconc_mul hPnc; rwa [hδt] at this
  have hQhlow : 1 ≤ 4 * Λ ^ 3 * c * Qh.card := by
    have := one_le_nonconc_mul hQhnc4; rwa [← hΔ, ← hc] at this
  ---------------------------------------------------------------- Proposition 5.2
  set T0 := P0.biUnion Tp' with hT0
  have hT0f : ∀ p ∈ P0, Tp' p ⊆ T0 ∧ IsDyadicNonconcentrated n s (Λ ^ 3) (Tp' p) ∧
      (Tp' p).card = M ∧ ∀ T ∈ Tp' p, OSSlopeOK n T ∧ osMeets n p T := fun p hp =>
    ⟨subset_biUnion_of_mem Tp' hp, hTp'nc p (hP0P hp), (hTp' p (hP0P hp)).2.1,
      fun T hT' => hT p (hP0P hp) T ((hTp' p (hP0P hp)).1 hT')⟩
  have hP0K : P0.card ≤ 2 ^ K :=
    (card_unitCells_le hP0u).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hT0K : T0.card ≤ 2 ^ K := by
    refine card_tubes_union_le fun T hT' => ?_
    obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT'
    exact ⟨p, hP0u p hp, (hT0f p hp).2.2.2 T hTp⟩
  obtain ⟨P1, hP1sub, Tp, TΔf, TQ, MΔ, MQ, hP1ne, hi1, hi2, hii, hMΔ, hiii, hanc, hiv, h53⟩ :=
    os_induction_scales (m := m) (n := n) (K := K) hmn hs1.le (one_le_pow₀ hΛ1) hM0 P0 T0 hP0ne
      hP0u Tp' hT0f hP0K hT0K
  rw [himg] at hi1
  simp only [hnm] at hiv
  have hΛA : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ ^ NA := by
    push_cast
    calc 2 ^ 20 * (2 * (m : ℝ) + 5) ≤ Λ * Λ := mul_le_mul hΛ20 (by linarith only [hΛ, hm0]) (by positivity) hΛ0.le
      _ = Λ ^ 2 := by ring
      _ ≤ Λ ^ NA := hpow (by omega)
  have hΛη : (Λ ^ NA) ^ 38 ≤ Δ ^ (-η) := by
    rw [← pow_mul, mul_comm]
    exact hΛN.trans (Real.rpow_le_rpow_of_exponent_ge hΔ0 hΔ1 (by linarith only [min_le_left η (t - s)]))
  exact os62_finish_refinement hNA hmn hnm hm1 hm1r hs0 hs1 hst ht't hst'
    hθ0 hθ1 ht'eq hb hΛ20 hΛ1 hΛ0 hmΛ hKr hKr1 hKrΛ hΔ hΔ0 ha hc ha0 hc0 hca hΛac
    hP hPnc hPΔ hT hM0 hMlow hTp' hTp'nc hP0P hT0 hQhnc4 himg hfibeq hheavy'
    hPlow hQhlow hP1sub hP1ne hi1 hi2 hii hMΔ hiii hanc hiv h53 (hA m hmA (Λ ^ NA) hΛA hΛη)

/-- **Theorem 6.2 (Orponen–Shmerkin), regular case.** Let `0 < s < 1` and `s < t ≤ 2`. There is
`ε > 0` such that for all small `δ = 2^{-2m}`: if `P` is a `(δ, t, δ^{-ε})`-set of `δ`-squares with
`|P|_{δ^{1/2}} ≤ δ^{-t/2-ε}`, and each `T(p)` is a `(δ, s, δ^{-ε})`-set of `δ`-tubes through `p`,
then `|⋃_p T(p)| > δ^{-2s-ε}`. -/
theorem os_thm_62 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
      (∀ p ∈ P, OSUnitCell (2 * m) p) →
      IsDyadicNonconcentrated (2 * m) t (FrostmanDyadic.side (2 * m) ^ (-ε)) P →
      ((P.image (osAnc m (2 * m))).card : ℝ) ≤ FrostmanDyadic.side (2 * m) ^ (-(t / 2 + ε)) →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s (FrostmanDyadic.side (2 * m) ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side (2 * m) ^ (-(2 * s + ε)) < ((P.biUnion Tf).card : ℝ) := by
  obtain ⟨N, κ, hκ, k₀, hA⟩ := os_thm_62_Lambda hs0 hs1 hst ht2
  set ε := κ / (2 * ((N : ℝ) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_linear_le_two_rpow_pow hε
  refine ⟨ε, hε, max k₀ n₀, fun m hm P Tf hP hPnc hPΔ hT hTnc => ?_⟩
  set Λ := FrostmanDyadic.side (2 * m) ^ (-ε) with hΛdef
  have hΛ' : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ := by
    rw [hΛdef, side_rpow_neg_eq_pow]
    exact hn₀ (2 * m) (by have := le_of_max_le_right hm; omega)
  have hΛ : 2 ^ 20 * ((m : ℝ) + 5) ≤ Λ := by
    refine le_trans ?_ hΛ'
    have : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m)
    linarith
  have hΛ1 : 1 ≤ Λ := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hΛκ : Λ ^ N ≤ FrostmanDyadic.side m ^ (-κ) := by
    have h1 : Λ ^ N ≤ Λ ^ (N + 1) := pow_le_pow_right₀ hΛ1 (by omega)
    refine h1.trans (le_of_eq ?_)
    rw [hΛdef, side_two_mul_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (FrostmanDyadic.side_pos m).le, hεdef]
    congr 1
    push_cast
    field_simp
  have e1 := side_two_mul_rpow_mul m ε t
  have e2 := side_two_mul_rpow_mul m ε (4 * s)
  rw [show 4 * s / 2 + ε = 2 * s + ε by ring] at e2
  rw [← hΛdef] at e1 e2
  rw [← e1] at hPΔ
  rw [← e2]
  exact hA m (le_of_max_le_left hm) Λ hΛ hΛκ P Tf hP hPnc hPΔ hT hTnc

end

end Kolmogorov.PointToSet
