/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Lattice points in a box intersected with a slab

A finite set of integer vectors lying in a cube of half-width `R` and in a
slab `|u · m - y| ≤ h` has at most `(2R+1)^(d-1) (2h/κ + 1)` elements, where
`κ ≤ |u k|` for one coordinate `k`. The `d - 1` other coordinates range over
the cube; the remaining one is pinned by the slab to an interval of length
`2h/κ`.

This is the counting step of the literal finite-scale form of Lutz–Stull,
arXiv 1711.02124v2, Lemma 6.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators

/-- A finite set of integers of diameter at most `L` has at most
`⌊L⌋₊ + 1` elements. -/
theorem int_finset_card_le_of_diam (G : Finset ℤ) (L : ℝ)
    (hG : ∀ a ∈ G, ∀ b ∈ G, ((a : ℝ) - b) ≤ L) :
    G.card ≤ ⌊L⌋₊ + 1 := by
  rcases G.eq_empty_or_nonempty with hE | hne
  · simp [hE]
  let a₀ := G.min' hne
  have hsub : G ⊆ Finset.Icc a₀ (a₀ + (⌊L⌋₊ : ℤ)) := by
    intro b hb
    have hab : a₀ ≤ b := G.min'_le b hb
    have hdist : ((b - a₀ : ℤ) : ℝ) ≤ L := by
      push_cast
      exact hG b hb a₀ (G.min'_mem hne)
    have hnn : 0 ≤ b - a₀ := by omega
    have hnat : (b - a₀).toNat ≤ ⌊L⌋₊ := by
      apply Nat.le_floor
      have : (((b - a₀).toNat : ℤ) : ℝ) = ((b - a₀ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      calc (((b - a₀).toNat : ℕ) : ℝ) = (((b - a₀).toNat : ℤ) : ℝ) := by norm_cast
        _ = ((b - a₀ : ℤ) : ℝ) := this
        _ ≤ L := hdist
    have hint : b - a₀ ≤ (⌊L⌋₊ : ℤ) := by
      have := Int.toNat_of_nonneg hnn
      omega
    exact Finset.mem_Icc.mpr ⟨hab, by omega⟩
  calc G.card ≤ (Finset.Icc a₀ (a₀ + (⌊L⌋₊ : ℤ))).card := Finset.card_le_card hsub
    _ = ⌊L⌋₊ + 1 := by
      rw [Int.card_Icc]
      omega

/-- Integers in a real closed interval `[a, b]` number at most `b - a + 1`. -/
theorem int_Icc_ceil_floor_card_le (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  by_cases hle : ⌈a⌉ ≤ ⌊b⌋
  · have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [show (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) =
        (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hnn]
    rw [hcast]
    push_cast
    linarith [Int.floor_le b, Int.le_ceil a]
  · have h0 : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := by omega
    rw [h0]
    push_cast
    linarith

/-- Counting lattice points in a cube intersected with a slab. -/
theorem slab_lattice_card_le {d : ℕ} (u : Fin d → ℝ) (k : Fin d) (κ : ℝ)
    (hκ : 0 < κ) (hk : κ ≤ |u k|)
    (x : Fin d → ℝ) (y R h : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (T : Finset (Fin d → ℤ))
    (hT : ∀ m ∈ T, (∀ j, |(m j : ℝ) - x j| ≤ R) ∧
      |∑ j, u j * (m j : ℝ) - y| ≤ h) :
    (T.card : ℝ) ≤ (2 * R + 1) ^ (d - 1) * (2 * h / κ + 1) := by
  classical
  let f : (Fin d → ℤ) → (Fin d → ℤ) := fun m => Function.update m k 0
  let L : ℝ := 2 * h / κ
  have hL : 0 ≤ L := by positivity
  -- fibre bound
  have hfib : ∀ a ∈ T.image f, (T.filter fun m => f m = a).card ≤ ⌊L⌋₊ + 1 := by
    intro a _
    let F := T.filter fun m => f m = a
    have hinj : Set.InjOn (fun m : Fin d → ℤ => m k) (F : Set (Fin d → ℤ)) := by
      intro m hm m' hm' hkk
      have hm1 := (Finset.mem_filter.mp hm).2
      have hm2 := (Finset.mem_filter.mp hm').2
      funext j
      by_cases hj : j = k
      · subst hj; exact hkk
      · have h1 := congrFun hm1 j
        have h2 := congrFun hm2 j
        simp only [f, Function.update_of_ne hj] at h1 h2
        rw [h1, h2]
    have hcard : F.card = (F.image fun m => m k).card :=
      (Finset.card_image_of_injOn hinj).symm
    change F.card ≤ _
    rw [hcard]
    apply int_finset_card_le_of_diam
    intro b hb b' hb'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hb'
    have hmT := (Finset.mem_filter.mp hm).1
    have hm'T := (Finset.mem_filter.mp hm').1
    have hfe : f m = f m' := (Finset.mem_filter.mp hm).2.trans
      (Finset.mem_filter.mp hm').2.symm
    have hoth : ∀ j, j ≠ k → m j = m' j := by
      intro j hj
      have := congrFun hfe j
      simpa only [f, Function.update_of_ne hj] using this
    have hsum : ∑ j, u j * (m j : ℝ) - ∑ j, u j * (m' j : ℝ) =
        u k * ((m k : ℝ) - m' k) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hz : ∑ j ∈ Finset.univ.erase k, (u j * (m j : ℝ) - u j * (m' j : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hoth j (Finset.ne_of_mem_erase hj)]
        ring
      rw [hz]
      ring
    have h1 := (hT m hmT).2
    have h2 := (hT m' hm'T).2
    have habs : |u k * ((m k : ℝ) - m' k)| ≤ 2 * h := by
      rw [← hsum]
      calc |∑ j, u j * (m j : ℝ) - ∑ j, u j * (m' j : ℝ)|
          = |(∑ j, u j * (m j : ℝ) - y) - (∑ j, u j * (m' j : ℝ) - y)| := by ring_nf
        _ ≤ |∑ j, u j * (m j : ℝ) - y| + |∑ j, u j * (m' j : ℝ) - y| := abs_sub _ _
        _ ≤ 2 * h := by linarith
    rw [abs_mul] at habs
    have hle : κ * |(m k : ℝ) - m' k| ≤ 2 * h :=
      le_trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) habs
    have : |(m k : ℝ) - m' k| ≤ L := by
      dsimp only [L]
      rw [le_div_iff₀ hκ]
      linarith
    exact (le_abs_self _).trans this
  have hmain := Finset.card_le_mul_card_image (f := f) T (⌊L⌋₊ + 1) hfib
  -- image bound
  let I : Fin d → Finset ℤ := fun j =>
    if j = k then {0} else Finset.Icc ⌈x j - R⌉ ⌊x j + R⌋
  have hsub : T.image f ⊆ Fintype.piFinset I := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = k
    · subst hj
      simp [I, f]
    · simp only [I, hj, f, Function.update_of_ne hj, ite_false]
      have hb := (hT m hm).1 j
      rw [abs_le] at hb
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Int.ceil_le.mpr (by linarith)
      · exact Int.le_floor.mpr (by linarith)
  have hIcard : ∀ j, ((I j).card : ℝ) ≤ if j = k then 1 else 2 * R + 1 := by
    intro j
    by_cases hj : j = k
    · simp [I, hj]
    · simp only [I, hj, ite_false]
      have := int_Icc_ceil_floor_card_le (x j - R) (x j + R) (by linarith)
      linarith
  have hpi : ((Fintype.piFinset I).card : ℝ) ≤ (2 * R + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ j, ((I j).card : ℝ) ≤ ∏ j, (if j = k then (1 : ℝ) else 2 * R + 1) :=
          Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hIcard j)
      _ = (2 * R + 1) ^ (d - 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          rw [Finset.prod_congr rfl (fun j hj => ite_eq_right_of_eq_false _ _
              (eq_false (Finset.ne_of_mem_erase hj))),
            Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
          simp
  have himg : ((T.image f).card : ℝ) ≤ (2 * R + 1) ^ (d - 1) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hpi
  have hfl : ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ L + 1 := by
    push_cast
    linarith [Nat.floor_le hL]
  calc (T.card : ℝ) ≤ ((⌊L⌋₊ + 1 : ℕ) : ℝ) * ((T.image f).card : ℝ) := by
        exact_mod_cast hmain
    _ ≤ (L + 1) * (2 * R + 1) ^ (d - 1) :=
        mul_le_mul hfl himg (by positivity) (by positivity)
    _ = (2 * R + 1) ^ (d - 1) * (2 * h / κ + 1) := by
        dsimp only [L]; ring

end Kolmogorov.PointToSet
