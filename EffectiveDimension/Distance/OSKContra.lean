/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKGk

/-!
# Orponen–Shmerkin 2301.10199, §4.8–4.10: the contradiction with the ABC theorem

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.8–4.10 (text l. 1833–2118).

`osk_contra` assembles §4.8–4.10 in cell form. The sets `K_k` (`k ∈ F`, slopes `k δ`) satisfy the
named bounds of `osk_good_tube`, the per-bin bound `Qb` (Lemma 4.82), the tube bound `NA` on
`|π_{k'}(K_{k'} ∩ T)|_δ` for any tube `T` of slope `k δ` (Lemma 4.61, (4.74) and (4.79)), and the
local bound at level `h` (Lemma 4.75). The ABC theorem enters as the hypothesis `hABC` (the
conclusion (4.29) of `os_thm_17` at scale `Δ`). Five numeric inequalities `hbA`–`hbF` are the
exponent bookkeeping of (4.79), (4.86), (4.88), (4.90), (4.92)–(4.94); they are checked for large
`h` in the final assembly.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A `(δ, s, C)`-set is a `(δ, s', C)`-set for `s' ≤ s`. -/
theorem IsDeltaSetZ.mono_exp {δ s s' C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {A : Finset ℤ}
    (h : IsDeltaSetZ δ s C A) (hs : s' ≤ s) : IsDeltaSetZ δ s' C A := by
  refine ⟨h.1, fun x r hr hr1 => (h.2 x r hr hr1).trans ?_⟩
  have hr0 : 0 < r := hδ.trans_le hr
  have : r ^ s ≤ r ^ s' := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hs
  have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC) hA

/-- Integer translates of a `(δ, s, C)`-set. -/
theorem IsDeltaSetZ.translate {δ s C : ℝ} {A : Finset ℤ} (h : IsDeltaSetZ δ s C A) (d : ℤ) :
    IsDeltaSetZ δ s C (A.image (· + d)) := by
  classical
  refine ⟨h.1.image _, fun x r hr hr1 => ?_⟩
  rw [filter_image, card_image_of_injective _ (add_left_injective d),
    card_image_of_injective _ (add_left_injective d)]
  have e : (A.filter fun k : ℤ => |((k + d : ℤ) : ℝ) * δ - x| < r) =
      A.filter fun k : ℤ => |(k : ℝ) * δ - (x - d * δ)| < r := by
    refine filter_congr fun k _ => ?_
    push_cast; ring_nf
  rw [e]
  exact h.2 _ r hr hr1

/-- **§4.8–4.10**: the counter-assumption contradicts the ABC theorem. -/
theorem osk_contra {h N j₀ : ℕ} (hhN : h ≤ N) (hj₀ : j₀ ≤ h) {δ Δ : ℝ} (hδ : 0 < δ)
    (hΔh : Δ * 2 ^ h = 1) (hΔ : Δ = δ * 2 ^ (N - h))
    {F : Finset ℤ} (hFne : F.Nonempty) (hFc : ∀ k ∈ F, ∀ k' ∈ F, |k - k'| < 2 ^ h)
    (hl : ∀ k ∈ F, 0 ≤ (k : ℝ) * δ ∧ (k : ℝ) * δ < 1)
    {K : ℤ → Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) {P X : Finset (ℤ × ℤ)}
    {ωL σ lam CU D Q Nb Wc Mc NA Qb G Cf α β γ χ : ℝ} (hωL : 1 ≤ ωL) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hlam : 0 < lam) (hD : 0 < D) (hQ : 0 < Q) (hNb : 0 < Nb) (hWc : 0 < Wc)
    (hMc : 0 < Mc) (hNA : 0 < NA) (hQb : 0 < Qb) (hCf : 0 ≤ Cf) (hβσ : β ≤ σ)
    (hKP : ∀ k ∈ F, K k ⊆ P) (hKX : ∀ k ∈ F, K k ⊆ X)
    (hU : ∀ k ∈ F, ∀ p ∈ K k, (0 ≤ p.1 ∧ p.1 < 2 ^ N) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ N))
    (hX : ∑ p ∈ X, w p ≤ CU) (hK : ∀ k ∈ F, lam ≤ ∑ p ∈ K k, w p)
    (hDc : ∀ k ∈ F, (((K k).image (osAnc h N)).card : ℝ) ≤ D)
    (hQc : ∀ k ∈ F, ∀ B, ∑ p ∈ (K k).filter (fun p => osAnc h N p = B), w p ≤
      (osBins ((k : ℝ) * δ) ((K k).filter fun p => osAnc h N p = B)).card * Q)
    (hNbc : ∀ k ∈ F, ((osBins ((k : ℝ) * δ) (K k)).card : ℝ) ≤ Nb)
    (hWcc : ∀ B, ∑ p ∈ P.filter (fun p => osAnc h N p = B), w p ≤ Wc)
    (hloc : ∀ k ∈ F, ∀ p ∈ K k, ∀ j : ℕ, j₀ ≤ j → j ≤ h →
      (osMult ωL N h j ((k : ℝ) * δ) P p : ℝ) < 4 * 2 ^ (σ * j))
    (hMcc : ∀ k ∈ F, ∀ p ∈ K k, (osMult ωL N h h ((k : ℝ) * δ) P p : ℝ) ≤ Mc)
    (hQbc : ∀ k ∈ F, ∀ k' ∈ F, ∀ B b, ∑ p ∈ ((K k ∩ K k').filter fun p => osAnc h N p = B).filter
      (fun p => ⌊osPi ((k : ℝ) * δ) p⌋ = b), w p ≤ Qb)
    (hNAc : ∀ k ∈ F, ∀ k' ∈ F, ∀ Bc ⊆ (K k).image (osAnc h N), ∀ m : ℤ,
      (∀ B ∈ Bc, ⌊osPi ((k : ℝ) * δ) B⌋ = m) →
      ((osBins ((k' : ℝ) * δ) ((K k').filter fun p => osAnc h N p ∈ Bc)).card : ℝ) ≤ NA)
    (hFδ : ∀ d : ℤ, IsDeltaSetZ Δ γ Cf (F.image (· + d)))
    (hABC : ∀ {A B C : Finset ℤ}, (A.card : ℝ) ≤ Δ ^ (-α) → IsDeltaSetZ Δ β (Δ ^ (-χ)) B →
      IsDeltaSetZ Δ γ (Δ ^ (-χ)) C → (∀ k ∈ B, |(k : ℝ) * Δ| ≤ 2) →
      (∀ k ∈ C, |(k : ℝ) * Δ| ≤ 2) → ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, Δ ^ χ * (A.card * B.card) ≤ G.card →
        Δ ^ (-χ) * A.card ≤ deltaCount Δ (abcProj Δ c G))
    (hG : G = lam ^ 2 / (4 * CU) * (lam ^ 2 / (4 * CU) / (2 * D * Q)) / (6 * Nb))
    (hbA : NA ≤ Δ ^ (-α))
    (hbB : 24 * 2 ^ j₀ * 2 ^ (σ * h) / (G / 2 / Wc) ≤ Δ ^ (-χ))
    (hbC : Cf * (2 * (Mc * Wc) / G) ≤ Δ ^ (-χ))
    (hbG : Δ ^ χ * (NA * Mc) ≤ G / 2 / (2 * Mc * Qb) * (G / 2 / (2 * NA * Qb)))
    (hbF : 4 * NA < Δ ^ (-χ) * (G / 2 / (2 * Mc * Qb))) : False := by
  classical
  obtain ⟨k₁, hk₁⟩ := hFne
  have hCU : 0 < CU := hlam.trans_le ((hK k₁ hk₁).trans ((sum_le_sum_of_subset_of_nonneg
    (hKX k₁ hk₁) fun p _ _ => hw p).trans hX))
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨k₀, hk₀, m₀, Bc, hBcK, F'', hF''F, hBm, -, hBcMc, hdense, hrow⟩ :=
    osk_good_tube ⟨k₁, hk₁⟩ hw hhN hωL hlam hD hQ hNb hl hKP hKX hU hX hK hDc hQc hNbc hWcc hMcc
  rw [← hG] at hdense hrow
  set θ₀ := (k₀ : ℝ) * δ
  -- `F''` is nonempty and `Bc` is large
  have hFc0 : (0 : ℝ) < F.card := by exact_mod_cast card_pos.2 ⟨k₁, hk₁⟩
  have hF''ne : F''.Nonempty := by
    rw [← card_pos]
    by_contra h0; push Not at h0
    have : F''.card = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hdense
    have : 0 < G * F.card := by positivity
    linarith
  obtain ⟨k₂, hk₂⟩ := hF''ne
  have hBclow : G / 2 / Wc ≤ Bc.card := by
    rw [div_le_iff₀ hWc]
    refine (hrow k₂ hk₂).trans ?_
    calc _ ≤ ∑ _B ∈ Bc, Wc := sum_le_sum fun B _ => le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (inter_subset_left.trans (hKP k₀ hk₀))) fun p _ _ => hw p) (hWcc B)
      _ = Bc.card * Wc := by rw [sum_const, nsmul_eq_mul]
  have hBcpos : (0 : ℝ) < Bc.card := lt_of_lt_of_le (by positivity) hBclow
  have hBcne : Bc.Nonempty := card_pos.1 (by exact_mod_cast hBcpos)
  -- the set `B` (Cor. 4.85)
  set Bset := Bc.image Prod.snd
  have hBsetc : Bset.card = Bc.card := card_image_of_injOn (osk_tube_snd_inj hBm)
  have hθ₀ : |θ₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hl k₀ hk₀).1, (hl k₀ hk₀).2]
  have hBδ : IsDeltaSetZ Δ β (Δ ^ (-χ)) Bset := by
    have h1 := osk_bset_delta hωL hθ₀ hσ0 hσ1 hΔ0 hhN hj₀ hΔh hBcK (hKP k₀ hk₀) (hU k₀ hk₀) hBm
      (hloc k₀ hk₀) hBcne
    have hc1 : 24 * 2 ^ j₀ * 2 ^ (σ * h) / Bc.card ≤ Δ ^ (-χ) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hBclow) hbB
    exact (h1.mono_const hΔ0 hc1).mono_exp hΔ0 (by positivity) hβσ
  -- the set `C` of slope differences
  set Cset := F''.image (· + -k₀)
  have hCδ : IsDeltaSetZ Δ γ (Δ ^ (-χ)) Cset := by
    have hsub : Cset ⊆ F.image (· + -k₀) := image_subset_image hF''F
    have hcard : ((F.image (· + -k₀)).card : ℝ) ≤ 2 * (Mc * Wc) / G * Cset.card := by
      rw [card_image_of_injective _ (add_left_injective _),
        card_image_of_injective _ (add_left_injective _), div_mul_eq_mul_div, le_div_iff₀ hG0]
      linarith
    exact ((hFδ (-k₀)).subset_dense hΔ0 hCf hsub ⟨k₂ + -k₀, mem_image_of_mem _ hk₂⟩ hcard).mono_const hΔ0 hbC
  -- the set `A` (4.79)
  set A := osBins θ₀ ((K k₀).filter fun p => osAnc h N p ∈ Bc)
  have hAc : (A.card : ℝ) ≤ NA := hNAc k₀ hk₀ k₀ hk₀ Bc hBcK m₀ hBm
  have hΔpow : ∀ y : ℤ, 0 ≤ y → y < 2 ^ h → |(y : ℝ) * Δ| ≤ 2 := fun y hy0 hy1 => by
    have : (y : ℝ) < 2 ^ h := by exact_mod_cast hy1
    have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hBb : ∀ y ∈ Bset, |(y : ℝ) * Δ| ≤ 2 := by
    intro y hy
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hy
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (hBcK hB)
    have hu := osk_anc_unit (hU k₀ hk₀ q hq) hhN
    exact hΔpow _ hu.2.1 hu.2.2
  have hCb : ∀ c ∈ Cset, |(c : ℝ) * Δ| ≤ 2 := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    have h1 := hFc k (hF''F hk) k₀ hk₀
    rw [abs_lt] at h1
    have h2 : ((-(2 : ℤ) ^ h : ℤ) : ℝ) < ((k + -k₀ : ℤ) : ℝ) ∧ ((k + -k₀ : ℤ) : ℝ) < ((2 ^ h : ℤ) : ℝ) :=
      ⟨by exact_mod_cast (by omega : -(2 : ℤ) ^ h < k + -k₀), by exact_mod_cast (by omega : k + -k₀ < 2 ^ h)⟩
    push_cast at h2
    rw [abs_mul, abs_of_pos hΔ0]
    have : |((k + -k₀ : ℤ) : ℝ)| ≤ 2 ^ h := by push_cast; rw [abs_le]; constructor <;> linarith
    nlinarith
  obtain ⟨c, hc, hABCc⟩ := hABC (hAc.trans hbA) hBδ hCδ hBb hCb
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
  have hkF := hF''F hk
  -- `A_θ` (4.80–4.81)
  set S0 := K k₀ ∩ K k
  set g := G / 2
  have hmany := osk_many_bins (h := h) (N := N) (l := θ₀) (S := S0) (Bc := Bc) (A := A) (w := w)
    (g := g) (NA := NA) (Qb := Qb) (by positivity) hNA hQb
    (fun p hp hpB => mem_image.2 ⟨p, mem_filter.2 ⟨(mem_inter.1 hp).1, hpB⟩, rfl⟩) hAc
    (hQbc k₀ hk₀ k hkF) (hrow k hk)
  set Θ := g / (2 * NA * Qb)
  set A' := A.filter fun b => Θ ≤ (oskBk h N θ₀ S0 Bc b).card
  have hA'low : g / (2 * Mc * Qb) ≤ A'.card := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (A'.card : ℝ) * (Bc.card * Qb) ≤ A'.card * (Mc * Qb) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBcMc hQb.le) (Nat.cast_nonneg _)
    nlinarith
  -- `G_θ` (4.89–4.90)
  set Gk := A'.biUnion fun b => (oskBk h N θ₀ S0 Bc b).image fun B => (b, B.2)
  have hGk : (A'.card : ℝ) * Θ ≤ Gk.card :=
    osk_card_Gk hBm (fun b => filter_subset _ _) fun b hb => (mem_filter.1 hb).2
  have hGsub : Gk ⊆ A ×ˢ Bset := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := mem_biUnion.1 hx
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
    exact mem_product.2 ⟨(mem_filter.1 hb).1, mem_image.2 ⟨B, (mem_filter.1 hB).1, rfl⟩⟩
  have hGbig : Δ ^ χ * (A.card * Bset.card) ≤ Gk.card := by
    rw [hBsetc]
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    calc Δ ^ χ * (A.card * Bc.card) ≤ Δ ^ χ * (NA * Mc) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hAc hBcMc (Nat.cast_nonneg _) hNA.le) (by positivity)
      _ ≤ g / (2 * Mc * Qb) * Θ := hbG
      _ ≤ A'.card * Θ := mul_le_mul_of_nonneg_right hA'low (by positivity)
      _ ≤ Gk.card := hGk
  have hlow := hABCc Gk hGsub hGbig
  -- Lemma 4.91 and (4.74)
  have hup : deltaCount Δ (abcProj Δ (k + -k₀) Gk) ≤
      4 * (osBins ((k : ℝ) * δ) ((K k).filter fun p => osAnc h N p ∈ Bc)).card := by
    refine osk_abc_bins (θ₀ := θ₀) (h := h) (N := N) hδ.le hΔ0 (by simp only [θ₀]; push_cast; ring) hΔ
      ?_ ?_
    · have h1 := hFc k hkF k₀ hk₀
      have h2 : |((k + -k₀ : ℤ) : ℝ)| ≤ 2 ^ h := by
        have : |k + -k₀| ≤ 2 ^ h := by rw [← sub_eq_add_neg]; exact h1.le
        exact_mod_cast this
      rw [mul_assoc, ← hΔ]
      calc |((k + -k₀ : ℤ) : ℝ)| * Δ ≤ 2 ^ h * Δ := mul_le_mul_of_nonneg_right h2 hΔ0.le
        _ = 1 := by rw [mul_comm]; exact hΔh
    · intro x hx
      obtain ⟨b, hb, hx⟩ := mem_biUnion.1 hx
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
      obtain ⟨hBBc, p, hp, hpB, hpb⟩ := mem_filter.1 hB
      exact ⟨p, mem_filter.2 ⟨(mem_inter.1 hp).2, hpB ▸ hBBc⟩, hpb, by rw [hpB]⟩
  have hNk := hNAc k₀ hk₀ k hkF Bc hBcK m₀ hBm
  have hAA' : (A'.card : ℝ) ≤ A.card := Nat.cast_le.2 (card_le_card (filter_subset _ _))
  have hχ0 : 0 ≤ Δ ^ (-χ) := by positivity
  have h1 : Δ ^ (-χ) * (g / (2 * Mc * Qb)) ≤ Δ ^ (-χ) * A.card :=
    mul_le_mul_of_nonneg_left (hA'low.trans hAA') hχ0
  have h2 : (deltaCount Δ (abcProj Δ (k + -k₀) Gk) : ℝ) ≤ 4 * NA := by
    refine (Nat.cast_le.2 hup).trans ?_
    push_cast
    linarith
  linarith

end

end Kolmogorov.PointToSet
