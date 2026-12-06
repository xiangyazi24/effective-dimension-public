/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RW64Tent

/-!
# Ren–Wang, Proposition 6.4: counting tools

Elementary helpers for `RW64Decomp`: leftmost and rightmost minimizers on an interval, the piece of a
partition `0 = p 0 < … < p Q = m` containing a point, and the total length of a family of intervals
with disjoint interiors as the number of unit cells they cover.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A leftmost minimizer of `g` on `[a, b]`. -/
theorem rw_left_min (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∃ d, a ≤ d ∧ d ≤ b ∧ (∀ y, a ≤ y → y ≤ b → g d ≤ g y) ∧ ∀ y, a ≤ y → y < d → g d < g y := by
  classical
  obtain ⟨x0, hx0, hmin⟩ := (Icc a b).exists_min_image g ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hex : ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → g x ≤ g y :=
    ⟨x0, (mem_Icc.mp hx0).1, (mem_Icc.mp hx0).2, fun y h1 h2 => hmin y (mem_Icc.mpr ⟨h1, h2⟩)⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, h3, fun y hay hyd => ?_⟩
  by_contra hle
  push Not at hle
  exact Nat.find_min hex hyd ⟨hay, by omega, fun z hz1 hz2 => hle.trans (h3 z hz1 hz2)⟩

/-- A rightmost minimizer of `g` on `[a, b]`. -/
theorem rw_right_min (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ (∀ y, a ≤ y → y ≤ b → g c ≤ g y) ∧ ∀ y, c < y → y ≤ b → g c < g y := by
  classical
  obtain ⟨x0, hx0, hmin⟩ := (Icc a b).exists_min_image g ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  set P : ℕ → Prop := fun x => a ≤ x ∧ ∀ y, a ≤ y → y ≤ b → g x ≤ g y with hP
  have hP0 : P x0 := ⟨(mem_Icc.mp hx0).1, fun y h1 h2 => hmin y (mem_Icc.mpr ⟨h1, h2⟩)⟩
  have hspec : P (Nat.findGreatest P b) := Nat.findGreatest_spec (mem_Icc.mp hx0).2 hP0
  have hle : Nat.findGreatest P b ≤ b := Nat.findGreatest_le _
  refine ⟨Nat.findGreatest P b, hspec.1, hle, hspec.2, fun y hcy hyb => ?_⟩
  by_contra hnot
  push Not at hnot
  have hPy : P y := ⟨by have := hspec.1; omega, fun z hz1 hz2 => hnot.trans (hspec.2 z hz1 hz2)⟩
  have := Nat.le_findGreatest hyb hPy
  omega

/-- The piece of a partition `0 = p 0 ≤ … ≤ p Q = m` containing a cell `x < m`. -/
theorem rw_piece_of {p : ℕ → ℕ} {Q m x : ℕ} (hp0 : p 0 = 0) (hpQ : p Q = m) (hx : x < m) :
    ∃ i < Q, p i ≤ x ∧ x < p (i + 1) := by
  classical
  have hex : ∃ i, x < p (i + 1) := by
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ; omega
    · exact ⟨Q - 1, by rw [show Q - 1 + 1 = Q by omega, hpQ]; exact hx⟩
  have hQpos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ; omega
    · exact hQ
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show x < p (Q - 1 + 1) by rw [show Q - 1 + 1 = Q by omega, hpQ]; exact hx)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, hp0]; exact Nat.zero_le _
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega

/-- The number of cells covered by a union of intervals is at most the sum of their lengths. -/
theorem rw_card_biUnion_Ico_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (l r : ι → ℕ)
    (hlr : ∀ i ∈ s, l i ≤ r i) :
    ((s.biUnion fun i => Ico (l i) (r i)).card : ℝ) ≤ ∑ i ∈ s, ((r i : ℝ) - l i) := by
  have h1 := card_biUnion_le (s := s) (t := fun i => Ico (l i) (r i))
  have h2 : ((∑ i ∈ s, (Ico (l i) (r i)).card : ℕ) : ℝ) = ∑ i ∈ s, ((r i : ℝ) - l i) := by
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.card_Ico, Nat.cast_sub (hlr i hi)]
  calc ((s.biUnion fun i => Ico (l i) (r i)).card : ℝ)
      ≤ ((∑ i ∈ s, (Ico (l i) (r i)).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = _ := h2

/-- For intervals with disjoint interiors, the total length is the number of covered cells. -/
theorem rw_sum_len_eq_card (B : Finset (ℕ × ℕ)) (hle : ∀ I ∈ B, I.1 ≤ I.2)
    (hdisj : ∀ I ∈ B, ∀ J ∈ B, I ≠ J → RWIvDisj I J) :
    ∑ I ∈ B, ((I.2 : ℝ) - I.1) = ((B.biUnion fun I => Ico I.1 I.2).card : ℝ) := by
  rw [card_biUnion]
  · push_cast
    refine sum_congr rfl fun I hI => ?_
    rw [Nat.card_Ico, Nat.cast_sub (hle I hI)]
  · intro I hI J hJ hIJ
    show Disjoint (Ico I.1 I.2) (Ico J.1 J.2)
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rw [mem_Ico] at hxI hxJ
    rcases hdisj I (mem_coe.mp hI) J (mem_coe.mp hJ) hIJ with h | h <;> omega

/-- The lengths of the pieces of a partition add up to `m`. -/
theorem rw_sum_pieces {p : ℕ → ℕ} {Q m : ℕ} (hp0 : p 0 = 0) (hpQ : p Q = m) :
    ∑ i ∈ range Q, ((p (i + 1) : ℝ) - p i) = m := by
  have := Finset.sum_range_sub (fun i => (p i : ℝ)) Q
  simp only [hpQ, hp0, CharP.cast_eq_zero, sub_zero] at this
  exact this

end

end Kolmogorov.PointToSet
