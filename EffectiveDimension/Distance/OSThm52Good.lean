/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm52Step

/-!
# Orponen–Shmerkin 2301.10199, Theorem 5.2: (5.22) and (5.24) at one index

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Theorem 5.2, (5.20)–(5.27)
(text l. 2340–2531).

`os52_good` works at one index `j` of the construction, with the square `q = q_j` of level `N₁`:

* the step `j - 1` (levels `N₁ ≤ N₀ = N₁ + h`) gives the blow-up `S_q(P̂_{j-1} ∩ q)` and the
  `Δ`-tube family `T_q` with `N_j = M_q`;
* the configuration `T_j(q)` (level `N₁`, uniform `h`-fibres (5.12)) gives the slope set
  `Θ = σ(T_j(q))` at scale `Δ = 2^{-h}`;
* the step `j` (level `N₁ - h`) gives `|σ(T̂_j(q))|_Δ ≤ 98 N_{j+1}`.

Conclusions: (5.22) `N_j ≲ N_{j+1}`, and, when `N_{j+1} ≤ X N_j` (`j ∉ E`), (5.24)
`N_j Δ^{-v} ≲ X |T_q|`, from the counting core `os_theorem52_quasiProduct` (taken as a hypothesis at level `h`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **(5.22) and (5.24)** at one index of the construction in the proof of Theorem 5.2. -/
theorem os52_good {n N0 N1 h K : ℕ} (hN0 : N0 = N1 + h) (hhN1 : h ≤ N1) (hN0n : N0 ≤ n)
    {s t v ε C0 C1 Lb X : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hC1 : 1 ≤ C1) (hX : 1 ≤ X)
    (H524 : ∀ (B TQ : Finset (ℤ × ℤ)) (Θ : Finset ℤ) (Fam : ℤ × ℤ → Finset (ℤ × ℤ)) (R : ℝ),
      (∀ p ∈ B, OSUnitCell h p) → OSRegW h t ((2 : ℝ) ^ (ε * h)) B →
      (2 : ℝ) ^ (t * h) ≤ (2 : ℝ) ^ (ε * h) * B.card →
      IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s ((2 : ℝ) ^ (ε * h)) Θ →
      (∀ θ ∈ Θ, OSSlopeOK h (θ, 0)) → 1 ≤ R → R ≤ (2 : ℝ) ^ (ε * h) →
      (∀ p ∈ B, Fam p ⊆ TQ ∧ (∀ U ∈ Fam p, OSSlopeOK h U ∧ osMeets h p U ∧ U.1 ∈ Θ) ∧
        (Θ.card : ℝ) ≤ R * ((Fam p).image Prod.fst).card) →
      (Θ.card : ℝ) * (2 : ℝ) ^ (v * h) ≤ 128 * R * TQ.card)
    {P0 : Finset (ℤ × ℤ)} (hreg0 : OSRegW n t C0 P0)
    {Ph0 : Finset (ℤ × ℤ)} (hPh0 : Ph0 ⊆ P0.image (osAnc N0 n))
    {Tp0 TQ0 : ℤ × ℤ → Finset (ℤ × ℤ)} {MQ0 : ℤ × ℤ → ℕ} {q : ℤ × ℤ}
    (hq : q ∈ Ph0.image (osAnc N1 N0))
    (hlowq : (2 : ℝ) ^ (t * h) ≤ Lb * (Ph0.filter fun p => osAnc N1 N0 p = q).card)
    (hTQ0 : ∀ p ∈ Ph0, osAnc N1 N0 p = q → ∃ F ⊆ TQ0 q, F.card = MQ0 q ∧
      ∀ U ∈ F, OSSlopeOK h U ∧ osMeets h (osResc N1 N0 q p) U ∧
        U.1 ∈ (Tp0 p).image (fun T => T.1 / 2 ^ N1))
    {Tf1 : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hTpanc : ∀ p ∈ Ph0, ∀ T ∈ Tp0 p, osAnc N1 N0 T ∈ Tf1 (osAnc N1 N0 p))
    {M1 k : ℕ} (hqu : OSUnitCell N1 q)
    (hTf1 : IsDyadicNonconcentrated N1 s C1 (Tf1 q) ∧ (Tf1 q).card = M1 ∧
      ∀ T ∈ Tf1 q, OSSlopeOK N1 T ∧ osMeets N1 q T)
    (hunif : ∀ V ∈ (Tf1 q).image (osAnc h N1), osFib h N1 (Tf1 q) V = 2 ^ k)
    {Tp1q : Finset (ℤ × ℤ)} {N' : ℕ} (hTp1 : Tp1q ⊆ Tf1 q)
    (hM1 : (M1 : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 5 * Tp1q.card)
    (hN' : (Tp1q.image fun T => T.1 / 2 ^ (N1 - h)).card ≤ 98 * N') :
    (MQ0 q : ℝ) ≤ 1229312 * ((K : ℝ) + 1) ^ 5 * N' ∧
    ((N' : ℝ) ≤ X * MQ0 q → C0 ≤ (2 : ℝ) ^ (ε * h) → Lb ≤ (2 : ℝ) ^ (ε * h) →
      6 * (448 * C1) ≤ (2 : ℝ) ^ (ε * h) →
      1229312 * ((K : ℝ) + 1) ^ 5 * X ≤ (2 : ℝ) ^ (ε * h) →
      (MQ0 q : ℝ) * (2 : ℝ) ^ (v * h) ≤ 896 * (1229312 * ((K : ℝ) + 1) ^ 5 * X) * (TQ0 q).card) := by
  classical
  have hN01 : N0 - N1 = h := by omega
  have hN1N0 : N1 ≤ N0 := by omega
  have hK1 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  obtain ⟨hnc1, hcard1, hTT1⟩ := hTf1
  set Y := (Tf1 q).image (osAnc h N1) with hYdef
  set Θ := Y.image Prod.fst with hΘdef
  have hY : ∀ U ∈ Y, OSSlopeOK h U ∧ osMeets h (osAnc h N1 q) U := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
    exact ⟨OSSlopeOK_ancestor hhN1 (hTT1 T hT).1, osMeets_ancestor hhN1 (hTT1 T hT).2⟩
  have hΘd : IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s (6 * (448 * C1)) Θ :=
    slopes_isDeltaSetZ (OSUnitCell_ancestor hhN1 hqu) hY hs0 hs1 hC1
      (os_coarse_nonconc hhN1 hnc1 fun V hV => hunif V hV)
  -- `|Θ| ≲ N_{j+1}` ((5.22), with (5.13))
  have hΘN' : (Θ.card : ℝ) ≤ 175616 * ((K : ℝ) + 1) ^ 5 * N' := by
    have h1 : (Θ.card : ℝ) ≤ Y.card := by exact_mod_cast card_image_le
    have h2 : (Y.card : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 5 * (Tp1q.image (osAnc h N1)).card :=
      card_image_anc_le_of_unif hunif hTp1 (by rw [hcard1]; exact hM1)
    have h3 : ((Tp1q.image (osAnc h N1)).card : ℝ) ≤ 7 * (98 * N') := by
      have := card_image_anc_le_slopes hhN1 hqu (fun T hT => hTT1 T (hTp1 hT))
      have h4 : (Tp1q.image (osAnc h N1)).card ≤ 7 * (98 * N') := this.trans (by omega)
      exact_mod_cast h4
    have h5 : (0 : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 5 := by positivity
    calc (Θ.card : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 5 * (Tp1q.image (osAnc h N1)).card := h1.trans h2
      _ ≤ 256 * ((K : ℝ) + 1) ^ 5 * (7 * (98 * N')) := mul_le_mul_of_nonneg_left h3 h5
      _ = _ := by ring
  -- the slopes of the families of `T_q` lie in `Θ`, and there are `≥ N_j / 7` of them
  have hslope : ∀ p ∈ Ph0, osAnc N1 N0 p = q → ∀ F : Finset (ℤ × ℤ),
      (∀ U ∈ F, OSSlopeOK h U ∧ osMeets h (osResc N1 N0 q p) U ∧
        U.1 ∈ (Tp0 p).image (fun T => T.1 / 2 ^ N1)) →
      F.image Prod.fst ⊆ Θ ∧ F.card ≤ 7 * (F.image Prod.fst).card := by
    intro p hp hpq F hF
    refine ⟨fun θ hθ => ?_, ?_⟩
    · obtain ⟨U, hU, rfl⟩ := mem_image.mp hθ
      obtain ⟨T, hT, hTU⟩ := mem_image.mp (hF U hU).2.2
      have hmem : osAnc N1 N0 T ∈ Tf1 q := hpq ▸ hTpanc p hp T hT
      refine mem_image.mpr ⟨osAnc h N1 (osAnc N1 N0 T), mem_image_of_mem _ hmem, ?_⟩
      rw [osAnc_comp hhN1 hN1N0, osAnc_eq, show N0 - h = N1 by omega, ← hTU]
    · have hu : OSUnitCell h (osResc N1 N0 q p) := hN01 ▸ osResc_unitCell hpq
      refine card_le_mul_card_image F 7 fun u _ => ?_
      exact card_slopeFibre_le hu F (fun U hU => ⟨(hF U hU).1, (hF U hU).2.1⟩) u
  obtain ⟨p₀, hp₀, hp₀q⟩ := mem_image.mp hq
  have hMQΘ : (MQ0 q : ℝ) ≤ 7 * Θ.card := by
    obtain ⟨F, -, hFc, hFU⟩ := hTQ0 p₀ hp₀ hp₀q
    obtain ⟨h1, h2⟩ := hslope p₀ hp₀ hp₀q F hFU
    have h3 := card_le_card h1
    rw [← hFc]; exact_mod_cast h2.trans (by omega)
  refine ⟨?_, fun hgood hC0 hLb hC1ε hRε => ?_⟩
  · calc (MQ0 q : ℝ) ≤ 7 * Θ.card := hMQΘ
      _ ≤ 7 * (175616 * ((K : ℝ) + 1) ^ 5 * N') := mul_le_mul_of_nonneg_left hΘN' (by norm_num)
      _ = _ := by ring
  -- the counting core at level `h`
  set R := 1229312 * ((K : ℝ) + 1) ^ 5 * X with hR
  have hR1 : 1 ≤ R := by
    rw [hR]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ 1229312 * ((K : ℝ) + 1) ^ 5 * X :=
        mul_le_mul (mul_le_mul (by norm_num) hK1 (by norm_num) (by norm_num)) hX
          (by norm_num) (mul_nonneg (by norm_num) (le_trans (by norm_num) hK1))
  choose! Fp hFpsub hFpcard hFpU using hTQ0
  set sh : ℤ × ℤ → ℤ × ℤ := fun x => (x.1 + 2 ^ (N0 - N1) * q.1, x.2 + 2 ^ (N0 - N1) * q.2) with hsh
  have hinv : ∀ p, sh (osResc N1 N0 q p) = p := fun p => by
    simp only [hsh, osResc]; ext <;> simp
  set S := Ph0.filter fun p => osAnc N1 N0 p = q with hS
  set B := S.image (osResc N1 N0 q) with hB
  have hBcard : B.card = S.card := card_image_of_injective _ (osResc_injective _ _ _)
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(h : ℝ)) := by positivity
  have hcore := H524 B (TQ0 q) Θ (fun x => Fp (sh x)) R
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact hN01 ▸ osResc_unitCell (mem_filter.mp hp).2)
    (by
      have h1 := hreg0.resc hN1N0 hN0n (S := S) ((filter_subset _ _).trans hPh0) q
      rw [hN01] at h1
      exact fun a ha c j => (h1 a ha c j).trans (mul_le_mul_of_nonneg_right hC0 (by positivity)))
    (by
      rw [hBcard]
      exact hlowq.trans (mul_le_mul_of_nonneg_right hLb (Nat.cast_nonneg _)))
    (hΘd.mono_const hδ hC1ε)
    (fun θ hθ => by
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hθ
      exact (hY U hU).1)
    hR1 hRε
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨hpP, hpq⟩ := mem_filter.mp hp
      rw [hinv]
      obtain ⟨h1, h2⟩ := hslope p hpP hpq (Fp p) (hFpU p hpP hpq)
      refine ⟨hFpsub p hpP hpq, fun U hU => ⟨(hFpU p hpP hpq U hU).1, (hFpU p hpP hpq U hU).2.1,
        h1 (mem_image_of_mem _ hU)⟩, ?_⟩
      have h3 : (MQ0 q : ℝ) ≤ 7 * ((Fp p).image Prod.fst).card := by
        rw [← hFpcard p hpP hpq]; exact_mod_cast h2
      have hX0 : (0 : ℝ) ≤ 175616 * ((K : ℝ) + 1) ^ 5 := by positivity
      calc (Θ.card : ℝ) ≤ 175616 * ((K : ℝ) + 1) ^ 5 * N' := hΘN'
        _ ≤ 175616 * ((K : ℝ) + 1) ^ 5 * (X * MQ0 q) := mul_le_mul_of_nonneg_left hgood hX0
        _ ≤ 175616 * ((K : ℝ) + 1) ^ 5 * (X * (7 * ((Fp p).image Prod.fst).card)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (le_trans (by norm_num) hX)) hX0
        _ = R * ((Fp p).image Prod.fst).card := by rw [hR]; ring)
  have hv0 : (0 : ℝ) ≤ (2 : ℝ) ^ (v * h) := by positivity
  calc (MQ0 q : ℝ) * (2 : ℝ) ^ (v * h) ≤ (7 * Θ.card) * (2 : ℝ) ^ (v * h) :=
        mul_le_mul_of_nonneg_right hMQΘ hv0
    _ = 7 * ((Θ.card : ℝ) * (2 : ℝ) ^ (v * h)) := by ring
    _ ≤ 7 * (128 * R * (TQ0 q).card) := mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ = 896 * R * (TQ0 q).card := by ring

end

end Kolmogorov.PointToSet
