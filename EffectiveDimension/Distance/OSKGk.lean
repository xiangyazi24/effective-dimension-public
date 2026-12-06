/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKBset
import EffectiveDimension.Distance.OSThm17

/-!
# Orponen–Shmerkin 2301.10199, §4.9–4.10: the sets `A_θ`, `G_θ` and Lemma 4.91

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, (4.80)–(4.92) (text l. 1966–2085).

Cell form, with `δ`-bins `⌊π_l(p)⌋` (`osBins`) and level-`h` cells `B = osAnc h N p`:
* `osk_many_bins` ((4.80)–(4.81), with Lemma 4.82 as the hypothesis `Qb`): if the cells `B ∈ Bc`
  carry weight `≥ g` of `S` and one bin of one cell carries `≤ Qb`, then the bins `b` met by
  `≥ g/(2 NA Qb)` cells (`NA ≥ |A|`) number `≥ g/(2 |Bc| Qb)`;
* `osk_card_Gk` ((4.90)): `|G_θ| = Σ_{b ∈ A_θ} |B_{b,θ}|`;
* `osk_abc_bins` (Lemma 4.91): the `Δ`-cells of `{bΔ + (cΔ)(yΔ) : (b, y) ∈ G_θ}` are within one of
  the `δ`-bins of `π_θ(K_θ ∩ T₀)`, up to four neighbours, when `θ = θ₀ + cδ`, `Δ = 2^{N-h} δ`
  and `|c| δ 2^{N-h} ≤ 1`. No rescaling is needed: `A` is a set of integers read at scale `Δ`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The cells of `Bc` that meet `S` in the bin `b` (the paper's `B_{I,θ}`). -/
def oskBk (h N : ℕ) (l : ℝ) (S Bc : Finset (ℤ × ℤ)) (b : ℤ) : Finset (ℤ × ℤ) :=
  Bc.filter fun B => ∃ p ∈ S, osAnc h N p = B ∧ ⌊osPi l p⌋ = b

/-- **(4.80)–(4.81).** -/
theorem osk_many_bins {h N : ℕ} {l : ℝ} {S Bc : Finset (ℤ × ℤ)} {A : Finset ℤ} {w : ℤ × ℤ → ℝ}
    {g NA Qb : ℝ} (hg0 : 0 ≤ g) (hNA : 0 < NA) (hQb : 0 < Qb)
    (hA : ∀ p ∈ S, osAnc h N p ∈ Bc → ⌊osPi l p⌋ ∈ A) (hAc : (A.card : ℝ) ≤ NA)
    (hQ : ∀ B b, ∑ p ∈ (S.filter fun p => osAnc h N p = B).filter (fun p => ⌊osPi l p⌋ = b), w p ≤ Qb)
    (hg : g ≤ ∑ B ∈ Bc, ∑ p ∈ S.filter (fun p => osAnc h N p = B), w p) :
    g / 2 ≤ (A.filter fun b => g / (2 * NA * Qb) ≤ (oskBk h N l S Bc b).card).card * (Bc.card * Qb) := by
  classical
  set f : ℤ → ℝ := fun b => ∑ B ∈ Bc, ∑ p ∈ (S.filter fun p => osAnc h N p = B).filter
    (fun p => ⌊osPi l p⌋ = b), w p
  have e1 : ∑ B ∈ Bc, ∑ p ∈ S.filter (fun p => osAnc h N p = B), w p = ∑ b ∈ A, f b := by
    simp only [f]
    rw [sum_comm]
    refine sum_congr rfl fun B hB => (sum_fiberwise_of_maps_to (fun p hp => ?_) _).symm
    obtain ⟨hpS, hpB⟩ := mem_filter.1 hp
    exact hA p hpS (hpB ▸ hB)
  have hf : ∀ b, f b ≤ (oskBk h N l S Bc b).card * Qb := by
    intro b
    have : f b = ∑ B ∈ oskBk h N l S Bc b, ∑ p ∈ (S.filter fun p => osAnc h N p = B).filter
        (fun p => ⌊osPi l p⌋ = b), w p := by
      refine (sum_subset (filter_subset _ _) fun B hB hnot => sum_eq_zero fun p hp => ?_).symm
      exfalso
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨hpS, hpB⟩ := mem_filter.1 hp1
      exact hnot (mem_filter.2 ⟨hB, p, hpS, hpB, hp2⟩)
    rw [this, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun B _ => hQ B b
  set Θ := g / (2 * NA * Qb)
  set A' := A.filter fun b => Θ ≤ (oskBk h N l S Bc b).card
  have hsplit := sum_filter_add_sum_filter_not A (fun b => Θ ≤ (oskBk h N l S Bc b).card) f
  have hlow : ∑ b ∈ A.filter (fun b => ¬ Θ ≤ (oskBk h N l S Bc b).card), f b ≤ g / 2 := by
    calc _ ≤ ∑ _b ∈ A.filter (fun b => ¬ Θ ≤ (oskBk h N l S Bc b).card), Θ * Qb :=
          sum_le_sum fun b hb => (hf b).trans
            (mul_le_mul_of_nonneg_right (not_le.1 (mem_filter.1 hb).2).le hQb.le)
      _ ≤ NA * (Θ * Qb) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le _ _)).trans hAc)
            (by positivity)
      _ = g / 2 := by simp only [Θ]; field_simp
  have hhigh : ∑ b ∈ A', f b ≤ A'.card * (Bc.card * Qb) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ => (hf b).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card (filter_subset _ _))) hQb.le)
  rw [e1] at hg
  linarith

/-- **(4.90)**: the size of `G_θ`. -/
theorem osk_card_Gk {Bc : Finset (ℤ × ℤ)} {m : ℤ} {l : ℝ} (hBm : ∀ B ∈ Bc, ⌊osPi l B⌋ = m)
    {A' : Finset ℤ} {Bk : ℤ → Finset (ℤ × ℤ)} (hBk : ∀ b, Bk b ⊆ Bc) {Θ : ℝ}
    (hΘ : ∀ b ∈ A', Θ ≤ (Bk b).card) :
    A'.card * Θ ≤ (A'.biUnion fun b => (Bk b).image fun B => (b, B.2)).card := by
  classical
  rw [card_biUnion]
  · push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun b hb => (hΘ b hb).trans (le_of_eq ?_)
    rw [card_image_of_injOn]
    intro B hB B' hB' he
    exact osk_tube_snd_inj hBm (hBk b hB) (hBk b hB') (Prod.ext_iff.1 he).2
  · intro b _ b' _ hbb'
    refine disjoint_left.2 fun x hx hx' => hbb' ?_
    obtain ⟨B, _, rfl⟩ := mem_image.1 hx
    obtain ⟨B', _, he⟩ := mem_image.1 hx'
    exact ((Prod.ext_iff.1 he).1).symm

/-- The shear identity behind Lemma 4.91: `π_θ(p)` and `⌊π_{θ₀}(p)⌋ + c B₂ Δ` differ by `< 2`. -/
theorem osk_shear_bound {θ₀ θ δ Δ : ℝ} {c : ℤ} {h N : ℕ} (hδ : 0 ≤ δ) (hθ : θ = θ₀ + c * δ)
    (hΔ : Δ = δ * 2 ^ (N - h)) (hc : |(c : ℝ)| * δ * 2 ^ (N - h) ≤ 1) (p : ℤ × ℤ) :
    ⌊osPi θ p⌋ - 2 ≤ ⌊(⌊osPi θ₀ p⌋ : ℝ) + c * (osAnc h N p).2 * Δ⌋ ∧
      ⌊(⌊osPi θ₀ p⌋ : ℝ) + c * (osAnc h N p).2 * Δ⌋ ≤ ⌊osPi θ p⌋ + 1 := by
  obtain ⟨_, ⟨b1, b2⟩⟩ := osAnc_real_bounds h N p
  set D : ℝ := (2 : ℝ) ^ (N - h)
  set y : ℝ := ((osAnc h N p).2 : ℝ)
  set r : ℝ := (p.2 : ℝ) - D * y
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r < D := by simp only [r]; linarith
  have hD : 0 < D := by positivity
  -- `|c δ r| ≤ 1`
  have hcr : |(c : ℝ) * δ * r| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_nonneg hr0]
    calc |(c : ℝ)| * δ * r ≤ |(c : ℝ)| * δ * D :=
          mul_le_mul_of_nonneg_left hr1.le (mul_nonneg (abs_nonneg _) hδ)
      _ ≤ 1 := hc
  have hid : osPi θ p = osPi θ₀ p + c * y * Δ + c * δ * r := by
    simp only [osPi, hθ, hΔ, r, y, D]; ring
  set x := osPi θ p
  set u := osPi θ₀ p
  have hu1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hu2 : u < ⌊u⌋ + 1 := Int.lt_floor_add_one u
  have hx1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hx2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  rw [abs_le] at hcr
  constructor
  · apply Int.le_floor.2; push_cast; linarith
  · have : (⌊u⌋ : ℝ) + c * y * Δ < ((⌊x⌋ + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.floor_lt.2 this
    omega

/-- **Lemma 4.91.** -/
theorem osk_abc_bins {θ₀ θ δ Δ : ℝ} {c : ℤ} {h N : ℕ} (hδ : 0 ≤ δ) (hΔ0 : 0 < Δ)
    (hθ : θ = θ₀ + c * δ) (hΔ : Δ = δ * 2 ^ (N - h)) (hc : |(c : ℝ)| * δ * 2 ^ (N - h) ≤ 1)
    {S : Finset (ℤ × ℤ)} {G : Finset (ℤ × ℤ)}
    (hG : ∀ x ∈ G, ∃ p ∈ S, ⌊osPi θ₀ p⌋ = x.1 ∧ (osAnc h N p).2 = x.2) :
    deltaCount Δ (abcProj Δ c G) ≤ 4 * (osBins θ S).card := by
  classical
  set T := (osBins θ S).biUnion fun b => Icc (b - 2) (b + 1)
  have hsub : deltaCells Δ (abcProj Δ c G) ⊆ ↑T := by
    rintro z ⟨v, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨p, hp, h1, h2⟩ := hG x hx
    have hb := osk_shear_bound (h := h) (N := N) hδ hθ hΔ hc p
    rw [h1, h2] at hb
    have e : ((x.1 : ℝ) * Δ + ((c : ℝ) * Δ) * ((x.2 : ℝ) * Δ)) / Δ = (x.1 : ℝ) + c * x.2 * Δ := by
      field_simp
    simp only [e]
    exact mem_coe.2 (mem_biUnion.2 ⟨⌊osPi θ p⌋, mem_image.2 ⟨p, hp, rfl⟩, mem_Icc.2 hb⟩)
  calc deltaCount Δ (abcProj Δ c G) ≤ T.card := by
        unfold deltaCount
        exact (Set.ncard_le_ncard hsub T.finite_toSet).trans (Set.ncard_coe_finset T).le
    _ ≤ ∑ b ∈ osBins θ S, (Icc (b - 2) (b + 1)).card := card_biUnion_le
    _ = 4 * (osBins θ S).card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun b _ => by rw [Int.card_Icc]; omega

end

end Kolmogorov.PointToSet
