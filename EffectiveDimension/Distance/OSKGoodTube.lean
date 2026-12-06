/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKHeavy

/-!
# Orponen–Shmerkin 2301.10199, §4.8: the good tube `T₀` and the dense slope set (4.78)

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.8, (4.65)–(4.78) (text l. 1833–1966).

`osk_good_tube` is the combinatorial core of §4.8. The sets `K_k` (`k ∈ F`, slopes `l k ∈ [0, 1)`)
have weight `≥ λ` inside a set of weight `≤ C_U`. The bounds that the paper takes from Lemmas 4.55,
4.61 and the Frostman/regularity constants are hypotheses with names:
* `D` bounds the number of level-`h` cells meeting `K_k`;
* `Q` is the weight per `δ`-bin in one level-`h` cell (Lemma 4.55);
* `Nb` bounds `|π_k(K_k)|_δ` (Lemma 4.61);
* `Wc` bounds the weight of one level-`h` cell; `Mc` bounds the multiplicity at level `h`.

The output is `k₀`, a tube index `m₀`, a set `Bc` of heavy level-`h` cells of `K_{k₀}` in the tube
`⌊π_{k₀}(B)⌋ = m₀` (the paper's `B(T₀)`), and `F'' ⊆ F` with `G |F| ≤ 2 U |F''|` on which
`Σ_{B ∈ Bc} w(B ∩ K_{k₀} ∩ K_k) ≥ G / 2` (4.78), where `Λ = λ²/(4 C_U)`, `β = Λ/(2DQ)`,
`G = Λ β / (6 Nb)` and `U = Mc · Wc`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Ancestors of points in the unit cell lie in the unit cell. -/
theorem osk_anc_unit {h N : ℕ} {p : ℤ × ℤ} (hp : (0 ≤ p.1 ∧ p.1 < 2 ^ N) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ N))
    (hhN : h ≤ N) :
    (0 ≤ (osAnc h N p).1 ∧ (osAnc h N p).1 < 2 ^ h) ∧ (0 ≤ (osAnc h N p).2 ∧ (osAnc h N p).2 < 2 ^ h) := by
  rw [osAnc_eq]
  have hD : (0 : ℤ) < 2 ^ (N - h) := by positivity
  have hs := osk_pow_split hhN
  refine ⟨⟨Int.ediv_nonneg hp.1.1 hD.le, Int.ediv_lt_of_lt_mul hD ?_⟩,
    ⟨Int.ediv_nonneg hp.2.1 hD.le, Int.ediv_lt_of_lt_mul hD ?_⟩⟩
  · rw [← hs]; exact hp.1.2
  · rw [← hs]; exact hp.2.2

/-- Two cells of the unit cell at level `h` lie in each other's window of radius `2^h`. -/
theorem osk_inWin_unit {h : ℕ} {B c : ℤ × ℤ} (hB : (0 ≤ B.1 ∧ B.1 < 2 ^ h) ∧ (0 ≤ B.2 ∧ B.2 < 2 ^ h))
    (hc : (0 ≤ c.1 ∧ c.1 < 2 ^ h) ∧ (0 ≤ c.2 ∧ c.2 < 2 ^ h)) : osInWin c h B := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hB.1.1, hB.1.2, hB.2.1, hB.2.2,
    hc.1.1, hc.1.2, hc.2.1, hc.2.2]

omit [DecidableEq ι] in
/-- **§4.8, the good tube** (combinatorial core). -/
theorem osk_good_tube {F : Finset ι} (hFne : F.Nonempty) {K : ι → Finset (ℤ × ℤ)} {l : ι → ℝ}
    {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) {P X : Finset (ℤ × ℤ)} {h N : ℕ} (hhN : h ≤ N)
    {ω lam CU D Q Nb Wc Mc : ℝ} (hω : 1 ≤ ω) (hlam : 0 < lam) (hD : 0 < D) (hQ : 0 < Q)
    (hNb : 0 < Nb)
    (hl : ∀ k ∈ F, 0 ≤ l k ∧ l k < 1) (hKP : ∀ k ∈ F, K k ⊆ P) (hKX : ∀ k ∈ F, K k ⊆ X)
    (hU : ∀ k ∈ F, ∀ p ∈ K k, (0 ≤ p.1 ∧ p.1 < 2 ^ N) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ N))
    (hX : ∑ p ∈ X, w p ≤ CU) (hK : ∀ k ∈ F, lam ≤ ∑ p ∈ K k, w p)
    (hDc : ∀ k ∈ F, (((K k).image (osAnc h N)).card : ℝ) ≤ D)
    (hQc : ∀ k ∈ F, ∀ B, ∑ p ∈ (K k).filter (fun p => osAnc h N p = B), w p ≤
      (osBins (l k) ((K k).filter fun p => osAnc h N p = B)).card * Q)
    (hNbc : ∀ k ∈ F, ((osBins (l k) (K k)).card : ℝ) ≤ Nb)
    (hWc : ∀ B, ∑ p ∈ P.filter (fun p => osAnc h N p = B), w p ≤ Wc)
    (hMc : ∀ k ∈ F, ∀ p ∈ K k, (osMult ω N h h (l k) P p : ℝ) ≤ Mc) :
    ∃ k₀ ∈ F, ∃ m₀ : ℤ, ∃ Bc ⊆ (K k₀).image (osAnc h N), ∃ F'' ⊆ F,
      (∀ B ∈ Bc, ⌊osPi (l k₀) B⌋ = m₀) ∧
      (∀ B ∈ Bc, lam ^ 2 / (4 * CU) / (2 * D) ≤
        ∑ p ∈ (K k₀).filter (fun p => osAnc h N p = B), w p) ∧
      (Bc.card : ℝ) ≤ Mc ∧
      lam ^ 2 / (4 * CU) * (lam ^ 2 / (4 * CU) / (2 * D * Q)) / (6 * Nb) * F.card ≤
        2 * (Mc * Wc) * F''.card ∧
      ∀ k ∈ F'', lam ^ 2 / (4 * CU) * (lam ^ 2 / (4 * CU) / (2 * D * Q)) / (6 * Nb) / 2 ≤
        ∑ B ∈ Bc, ∑ p ∈ (K k₀ ∩ K k).filter (fun p => osAnc h N p = B), w p := by
  classical
  obtain ⟨k₁, hk₁⟩ := hFne
  have hCU : 0 < CU := hlam.trans_le ((hK k₁ hk₁).trans ((sum_le_sum_of_subset_of_nonneg
    (hKX k₁ hk₁) fun p _ _ => hw p).trans hX))
  obtain ⟨k₀, hk₀, hrow⟩ := osk_pick_row ⟨k₁, hk₁⟩ hw hKX hlam hX hK
  set Λ := lam ^ 2 / (4 * CU) with hΛdef
  have hΛ : 0 < Λ := by positivity
  set β := Λ / (2 * D * Q) with hβdef
  have hβ : 0 < β := by positivity
  set G := Λ * β / (6 * Nb) with hGdef
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast card_pos.2 ⟨k₁, hk₁⟩
  set K₀ := K k₀
  set Y := K₀.image (osAnc h N)
  set v : ℤ × ℤ → ℝ := fun B => ∑ k ∈ F, ∑ p ∈ (K₀ ∩ K k).filter (fun p => osAnc h N p = B), w p
  have hv0 : ∀ B, 0 ≤ v B := fun B => sum_nonneg fun k _ => sum_nonneg fun p _ => hw p
  -- (4.67): the total over cells
  have hYsum : Λ * F.card ≤ ∑ B ∈ Y, v B := by
    have e : ∑ B ∈ Y, v B = ∑ k ∈ F, ∑ p ∈ K₀ ∩ K k, w p := by
      simp only [v]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_fiberwise_of_maps_to (fun p hp => ?_) _
      exact mem_image.2 ⟨p, (mem_inter.1 hp).1, rfl⟩
    rw [e]
    calc Λ * F.card = lam ^ 2 * F.card / (4 * CU) := by rw [hΛdef]; ring
      _ ≤ _ := hrow
  -- (4.68): heavy cells
  set H := Y.filter (fun B => Λ * F.card / (2 * D) ≤ v B)
  have hHsum : Λ * F.card / 2 ≤ ∑ B ∈ H, v B :=
    osk_sum_heavy hD (by positivity) (hDc k₀ hk₀) hYsum
  -- (4.69): heavy cells carry weight of `K₀`
  have hHw : ∀ B ∈ H, Λ / (2 * D) ≤ ∑ p ∈ K₀.filter (fun p => osAnc h N p = B), w p := by
    intro B hB
    have h1 : v B ≤ F.card * ∑ p ∈ K₀.filter (fun p => osAnc h N p = B), w p := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hw p
      exact filter_subset_filter _ inter_subset_left
    have h2 := (mem_filter.1 hB).2
    have e : Λ * F.card / (2 * D) = F.card * (Λ / (2 * D)) := by ring
    rw [e] at h2
    exact le_of_mul_le_mul_left (h2.trans h1) hFc
  -- (4.70): many bins per heavy cell
  have hHb : ∀ B ∈ H, β ≤ (osBins (l k₀) (K₀.filter fun p => osAnc h N p = B)).card := by
    intro B hB
    have h1 := (hHw B hB).trans (hQc k₀ hk₀ B)
    rw [hβdef, div_le_iff₀ (by positivity)]
    calc Λ = Λ / (2 * D) * (2 * D) := by field_simp
      _ ≤ _ := by nlinarith
  -- (4.71): few tubes
  set Tm := H.image fun B => ⌊osPi (l k₀) B⌋
  have hTm : (Tm.card : ℝ) * β ≤ 3 * Nb :=
    (osk_card_tubes_mul_le (hl k₀ hk₀).1 (hl k₀ hk₀).2 hHb).trans
      (mul_le_mul_of_nonneg_left (hNbc k₀ hk₀) (by norm_num))
  have hHne : H.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at hHsum
    have : 0 < Λ * F.card / 2 := by positivity
    linarith
  have hTne : Tm.Nonempty := hHne.image _
  have hTc : (0 : ℝ) < Tm.card := by exact_mod_cast card_pos.2 hTne
  -- (4.73): a heavy tube
  have hfib : ∑ m ∈ Tm, ∑ B ∈ H.filter (fun B => ⌊osPi (l k₀) B⌋ = m), v B = ∑ B ∈ H, v B :=
    sum_fiberwise_of_maps_to (fun B hB => mem_image.2 ⟨B, hB, rfl⟩) _
  obtain ⟨m₀, hm₀, hm₀big⟩ : ∃ m₀ ∈ Tm, (∑ B ∈ H, v B) / Tm.card ≤
      ∑ B ∈ H.filter (fun B => ⌊osPi (l k₀) B⌋ = m₀), v B := by
    by_contra hne
    push Not at hne
    have := sum_lt_sum_of_nonempty hTne hne
    rw [hfib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hTc.ne'] at this
    exact lt_irrefl _ this
  set Bc := H.filter (fun B => ⌊osPi (l k₀) B⌋ = m₀)
  have hBcH : Bc ⊆ H := filter_subset _ _
  have hBcY : Bc ⊆ Y := hBcH.trans (filter_subset _ _)
  have hBcsum : G * F.card ≤ ∑ B ∈ Bc, v B := by
    refine le_trans ?_ ((div_le_div_of_nonneg_right hHsum hTc.le).trans hm₀big)
    rw [hGdef, le_div_iff₀ hTc]
    have : Λ * β / (6 * Nb) * F.card * Tm.card = Λ * F.card / (6 * Nb) * (Tm.card * β) := by ring
    rw [this]
    calc Λ * F.card / (6 * Nb) * (Tm.card * β) ≤ Λ * F.card / (6 * Nb) * (3 * Nb) :=
          mul_le_mul_of_nonneg_left hTm (by positivity)
      _ = Λ * F.card / 2 := by field_simp; ring
  -- few cells in the tube
  have hBcard : (Bc.card : ℝ) ≤ Mc := by
    rcases Bc.eq_empty_or_nonempty with he | ⟨B, hB⟩
    · rw [he, card_empty, Nat.cast_zero]
      obtain ⟨p, hp⟩ : (K k₁).Nonempty := by
        by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
        have := hK k₁ hk₁; rw [hne, sum_empty] at this; linarith
      exact le_trans (Nat.cast_nonneg _) (hMc k₁ hk₁ p hp)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (hBcY hB)
    have hpm : ⌊osPi (l k₀) (osAnc h N p)⌋ = m₀ := (mem_filter.1 hB).2
    refine le_trans (Nat.cast_le.2 (osk_card_le_osMult hω (P := P) (j := h) ?_ (fun B hB =>
      (mem_filter.1 hB).2) hpm ?_)) (hMc k₀ hk₀ p hp)
    · exact hBcY.trans (image_subset_image (hKP k₀ hk₀))
    · intro B' hB'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (hBcY hB')
      exact osk_inWin_unit (osk_anc_unit (hU k₀ hk₀ q hq) hhN) (osk_anc_unit (hU k₀ hk₀ p hp) hhN)
  -- (4.77): the dense slope set
  set u : ι → ℝ := fun k => ∑ B ∈ Bc, ∑ p ∈ (K₀ ∩ K k).filter (fun p => osAnc h N p = B), w p
  have husum : G * F.card ≤ ∑ k ∈ F, u k := by
    refine hBcsum.trans (le_of_eq ?_)
    simp only [u, v]
    exact sum_comm
  have hWc0 : 0 ≤ Wc := (sum_nonneg fun p _ => hw p).trans (hWc (0, 0))
  have huU : ∀ k ∈ F, u k ≤ Mc * Wc := by
    intro k hk
    calc u k ≤ ∑ _B ∈ Bc, Wc := sum_le_sum fun B _ => le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (inter_subset_left.trans (hKP k₀ hk₀))) fun p _ _ => hw p) (hWc B)
      _ = Bc.card * Wc := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Mc * Wc := mul_le_mul_of_nonneg_right hBcard hWc0
  refine ⟨k₀, hk₀, m₀, Bc, hBcY, F.filter (fun k => G / 2 ≤ u k), filter_subset _ _,
    fun B hB => (mem_filter.1 hB).2, fun B hB => ?_, hBcard, osk_dense_row (by positivity) husum huU,
    fun k hk => (mem_filter.1 hk).2⟩
  have := hHw B (hBcH hB)
  calc lam ^ 2 / (4 * CU) / (2 * D) = Λ / (2 * D) := rfl
    _ ≤ _ := this

end

end Kolmogorov.PointToSet
