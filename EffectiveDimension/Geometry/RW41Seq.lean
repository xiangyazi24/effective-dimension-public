/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RW64Decomp

/-!
# Ren–Wang, proof of Theorem 4.1: the block intervals as a scale sequence

The intervals `Bl` of `rw_prop_64` (disjoint interiors, lengths `≥ τ m`, inside `[0, m]`) together
with the gaps between them form a sequence `0 = e 0 < e 1 < … < e n = m`; the structured scales of
RW (text l. 1364–1369) are the `j` with `[e j, e (j+1)] ∈ Bl`, the others are bad. The number of
pieces is bounded in terms of `τ` only, and the structured pieces have total length
`∑_{I ∈ Bl} |I|`.
-/

namespace Kolmogorov.PointToSet

open Finset

/-- The intervals `Bl` and the gaps between them, listed in increasing order. -/
theorem rw_block_seq {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ) {Bl : Finset (ℕ × ℕ)}
    (hBl : ∀ I ∈ Bl, I.2 ≤ m ∧ τ * m ≤ (I.2 : ℝ) - I.1)
    (hdisj : ∀ I ∈ Bl, ∀ J ∈ Bl, I ≠ J → RWIvDisj I J) :
    ∃ (n : ℕ) (e : ℕ → ℕ), n ≤ 2 * ⌈1 / τ⌉₊ + 1 ∧ e 0 = 0 ∧ e n = m ∧
      (∀ j < n, e j < e (j + 1)) ∧
      ∑ I ∈ Bl, ((I.2 : ℝ) - I.1) =
        ∑ j ∈ (range n).filter (fun j => (e j, e (j + 1)) ∈ Bl), ((e (j + 1) : ℝ) - e j) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : ∀ I ∈ Bl, I.1 < I.2 := fun I hI => by
    have h := (hBl I hI).2
    have : (I.1 : ℝ) < I.2 := by nlinarith
    exact_mod_cast this
  set E : Finset ℕ := insert 0 (insert m (Bl.image Prod.fst ∪ Bl.image Prod.snd)) with hEdef
  have h0 : 0 ∈ E := mem_insert_self _ _
  have hmE : m ∈ E := mem_insert_of_mem (mem_insert_self _ _)
  have hle : ∀ x ∈ E, x ≤ m := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Nat.zero_le _
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    rcases mem_union.mp hx with hx | hx <;> obtain ⟨I, hI, rfl⟩ := mem_image.mp hx
    · exact (hlt I hI).le.trans (hBl I hI).1
    · exact (hBl I hI).1
  obtain ⟨n, e, hcard, he0, hen, hmono, hmem, hnext, hall⟩ := os_finset_seq E m h0 hmE hle
  have hstep : ∀ j < n, e j < e (j + 1) := fun j hj => hmono j (j + 1) (by omega) (by omega)
  -- every interval of `Bl` is a consecutive pair
  have hkey : ∀ I ∈ Bl, ∃ j < n, e j = I.1 ∧ e (j + 1) = I.2 := by
    intro I hI
    have hI1 : I.1 ∈ E := mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_image_of_mem _ hI)))
    have hI2 : I.2 ∈ E := mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ hI)))
    obtain ⟨j, hjn, hj⟩ := hall I.1 hI1
    have hjn' : j < n := by
      rcases lt_or_eq_of_le hjn with h | rfl
      · exact h
      · exfalso
        have := hlt I hI; have := (hBl I hI).1
        rw [hen] at hj; omega
    refine ⟨j, hjn', hj, le_antisymm (hnext j hjn' I.2 hI2 (by rw [hj]; exact hlt I hI)) ?_⟩
    by_contra hy
    push Not at hy
    set y := e (j + 1) with hydef
    have hy1 : I.1 < y := by rw [← hj]; exact hstep j hjn'
    have hyE : y ∈ E := hmem (j + 1) hjn'
    rcases mem_insert.mp hyE with h | hyE
    · omega
    rcases mem_insert.mp hyE with h | hyE
    · have := (hBl I hI).1; omega
    rcases mem_union.mp hyE with hyE | hyE <;> obtain ⟨J, hJ, hJy⟩ := mem_image.mp hyE
    · by_cases hIJ : I = J
      · subst hIJ; omega
      · rcases hdisj I hI J hJ hIJ with h | h
        · omega
        · have := hlt J hJ; omega
    · by_cases hIJ : I = J
      · subst hIJ; omega
      · rcases hdisj I hI J hJ hIJ with h | h
        · have := hlt J hJ; omega
        · omega
  set G := (range n).filter (fun j => (e j, e (j + 1)) ∈ Bl) with hGdef
  have himg : G.image (fun j => (e j, e (j + 1))) = Bl := by
    ext I
    simp only [mem_image, hGdef, mem_filter, mem_range]
    constructor
    · rintro ⟨j, ⟨-, hj⟩, rfl⟩; exact hj
    · intro hI
      obtain ⟨j, hj, h1, h2⟩ := hkey I hI
      refine ⟨j, ⟨hj, ?_⟩, ?_⟩
      · rw [h1, h2]; exact hI
      · rw [h1, h2]
  have hinj : Set.InjOn (fun j => (e j, e (j + 1))) G := by
    intro a ha b hb hab
    have ha' := (mem_range.mp (mem_filter.mp ha).1)
    have hb' := (mem_range.mp (mem_filter.mp hb).1)
    have h1 : e a = e b := congrArg Prod.fst hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono a b h hb'.le; omega
    · have := hmono b a h ha'.le; omega
  have hsumeq : ∑ I ∈ Bl, ((I.2 : ℝ) - I.1) = ∑ j ∈ G, ((e (j + 1) : ℝ) - e j) := by
    rw [← himg, sum_image hinj]
  -- the number of pieces
  have htot : ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) = m := by
    rw [sum_range_sub (fun j => (e j : ℝ)), hen, he0]; simp
  have hGle : ∑ j ∈ G, ((e (j + 1) : ℝ) - e j) ≤ m := by
    rw [← htot]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => ?_
    have := hstep j (mem_range.mp hj)
    have : (e j : ℝ) < e (j + 1) := by exact_mod_cast this
    linarith
  have hBlc : (Bl.card : ℝ) * (τ * m) ≤ m := by
    calc (Bl.card : ℝ) * (τ * m) = ∑ _I ∈ Bl, τ * m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ Bl, ((I.2 : ℝ) - I.1) := sum_le_sum fun I hI => (hBl I hI).2
      _ ≤ m := hsumeq ▸ hGle
  have hBlτ : (Bl.card : ℝ) ≤ 1 / τ := by
    rw [le_div_iff₀ hτ]
    have := le_of_mul_le_mul_right (a := (m : ℝ)) (by nlinarith : (Bl.card : ℝ) * τ * m ≤ 1 * m) hmR
    linarith
  have hBlN : Bl.card ≤ ⌈1 / τ⌉₊ := by
    have := hBlτ.trans (Nat.le_ceil _); exact_mod_cast this
  have hEc : E.card ≤ 2 + 2 * Bl.card := by
    calc E.card ≤ (insert m (Bl.image Prod.fst ∪ Bl.image Prod.snd)).card + 1 := card_insert_le _ _
      _ ≤ ((Bl.image Prod.fst ∪ Bl.image Prod.snd).card + 1) + 1 := by
          have := card_insert_le m (Bl.image Prod.fst ∪ Bl.image Prod.snd); omega
      _ ≤ (Bl.card + Bl.card + 1) + 1 := by
          have h1 := card_union_le (Bl.image Prod.fst) (Bl.image Prod.snd)
          have h2 := card_image_le (s := Bl) (f := Prod.fst)
          have h3 := card_image_le (s := Bl) (f := Prod.snd)
          omega
      _ = 2 + 2 * Bl.card := by ring
  exact ⟨n, e, by omega, he0, hen, hstep, hsumeq⟩

end Kolmogorov.PointToSet
