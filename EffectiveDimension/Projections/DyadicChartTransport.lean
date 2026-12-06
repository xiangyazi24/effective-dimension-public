/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentration

/-!
# Dyadic occupancy under a change of coordinates

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 2.1. A bi-Lipschitz map
meets uniformly many cells in either direction. Counting preimages of
coarse cells controls nonconcentration for selected image labels.
-/

namespace Kolmogorov.PointToSet
open Finset FrostmanDyadic
open scoped NNReal
noncomputable section

/-- An image cell meets the image of a source cell at the same scale. -/
def ChartCellMeets (F : PlanePoint → PlanePoint) (n : ℕ) (a b : Index) : Prop :=
  ∃ p : PlanePoint, label n p = a ∧ label n (F p) = b

/-- Cells that meet under the map also meet at every common ancestor level. -/
theorem ChartCellMeets.ancestor {F : PlanePoint → PlanePoint} {m n : ℕ} (hm : m ≤ n)
    {a b : Index} (h : ChartCellMeets F n a b) :
    ChartCellMeets F m (dyadicAncestor m n a) (dyadicAncestor m n b) := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨p, dyadicPointCell_subset_ancestor m n hm a hp,
    dyadicPointCell_subset_ancestor m n hm b hf⟩

private theorem dist_of_same_label {n : ℕ} {p q : PlanePoint} (h : label n p = label n q) :
    dist p q ≤ 2 * side n := by
  have e := (Metric.edist_le_ediam_of_mem (show p ∈ cell n (label n q) from h)
    (show q ∈ cell n (label n q) from rfl)).trans (ediam_cell_le n _)
  rw [edist_dist] at e
  exact (ENNReal.ofReal_le_ofReal_iff (by have := side_pos n; positivity)).mp e

private theorem bounded_labels (n K : ℕ) (S : Set PlanePoint)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ K * side n) :
    ∃ U : Finset Index, U.card ≤ (2*K+1)^2 ∧ ∀ x ∈ S, label n x ∈ U := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · subst S; exact ⟨∅, by simp, by simp⟩
  let I (i : Fin 2) := Finset.Icc (coord n z i - (K : ℤ)) (coord n z i + K)
  have hc (i) : (I i).card = 2*K+1 := by
    simp only [I, Int.card_Icc]
    omega
  refine ⟨I 0 ×ˢ I 1, by rw [card_product, hc, hc, pow_two], ?_⟩
  intro x hx
  have hb (i) : coord n x i ∈ I i := by
    have ha := abs_le.mp ((coord_distance_le x z i).trans (hd x hx z hz))
    have hlo : z i / side n - ((K : ℤ) : ℝ) ≤ x i / side n := by
      rw [le_div_iff₀ (side_pos n), sub_mul, div_mul_cancel₀ _ (side_pos n).ne']
      push_cast; linarith
    have hhi : x i / side n ≤ z i / side n + ((K : ℤ) : ℝ) := by
      rw [div_le_iff₀ (side_pos n), add_mul, div_mul_cancel₀ _ (side_pos n).ne']
      push_cast; linarith
    apply mem_Icc.mpr
    simpa only [coord, Int.floor_sub_intCast, Int.floor_add_intCast] using
      And.intro (Int.floor_mono hlo) (Int.floor_mono hhi)
  exact mem_product.mpr ⟨hb 0, hb 1⟩

/-- Uniform forward and backward occupancy at every dyadic scale. -/
theorem chartCellMeets_finite_neighborhoods {F : PlanePoint → PlanePoint} {L H : ℝ≥0}
    (hf : LipschitzWith L F) (hi : AntilipschitzWith H F) :
    ∃ B : ℕ, 0 < B ∧
      (∀ n a, ∃ U : Finset Index, U.card ≤ B ∧ ∀ b, ChartCellMeets F n a b → b ∈ U) ∧
      (∀ n b, ∃ U : Finset Index, U.card ≤ B ∧ ∀ a, ChartCellMeets F n a b → a ∈ U) := by
  let K : ℕ := ⌈2 * max (L : ℝ) (H : ℝ)⌉₊
  have hL : 2 * (L : ℝ) ≤ K := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num :
    (0:ℝ) ≤ 2)).trans (Nat.le_ceil _)
  have hH : 2 * (H : ℝ) ≤ K := (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num :
    (0:ℝ) ≤ 2)).trans (Nat.le_ceil _)
  refine ⟨(2*K+1)^2, by positivity, ?_, ?_⟩
  · intro n a
    obtain ⟨U, hU, hmem⟩ := bounded_labels n K (F '' cell n a) (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      calc
        dist (F p) (F q) ≤ L * dist p q := hf.dist_le_mul _ _
        _ ≤ (L : ℝ) * (2 * side n) := mul_le_mul_of_nonneg_left
          (dist_of_same_label (hp.trans hq.symm)) L.coe_nonneg
        _ ≤ K * side n := by
          rw [← mul_assoc, mul_comm _ 2]
          exact mul_le_mul_of_nonneg_right hL (side_pos n).le)
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmem _ ⟨p, hp, rfl⟩
  · intro n b
    obtain ⟨U, hU, hmem⟩ := bounded_labels n K (F ⁻¹' cell n b) (by
      intro p hp q hq
      calc
        dist p q ≤ H * dist (F p) (F q) := hi.le_mul_dist _ _
        _ ≤ (H : ℝ) * (2 * side n) := mul_le_mul_of_nonneg_left
          (dist_of_same_label (hp.trans hq.symm)) H.coe_nonneg
        _ ≤ K * side n := by
          rw [← mul_assoc, mul_comm _ 2]
          exact mul_le_mul_of_nonneg_right hH (side_pos n).le)
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨p, rfl, hp⟩
    exact hmem _ hp

/-- The size of a family before choosing one image cell per member. -/
theorem chart_card_le_image {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    {B : ℕ} (hf : ∀ b, (S.filter fun a => f a = b).card ≤ B) :
    S.card ≤ B * (S.image f).card := by
  classical
  calc
    S.card = ∑ b ∈ S.image f, (S.filter fun a => f a = b).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ _b ∈ S.image f, B := sum_le_sum fun b _ => hf b
    _ = _ := by simp [mul_comm]

/-- Inverse occupancy controls the normalized descendant counts of a
selected image of a subfamily. -/
theorem chart_nonconcentration_image {F : PlanePoint → PlanePoint} {n B : ℕ}
    (hinv : ∀ m b, ∃ U : Finset Index, U.card ≤ B ∧ ∀ a, ChartCellMeets F m a b → a ∈ U)
    {P S : Finset Index} {s C D : ℝ} (hP : IsDyadicNonconcentrated n s C P)
    (hS : S ⊆ P) (hne : S.Nonempty) (f : Index → Index)
    (hf : ∀ a ∈ S, ChartCellMeets F n a (f a))
    (hD : 0 ≤ D) (hsize : (P.card : ℝ) ≤ D * (S.image f).card) :
    IsDyadicNonconcentrated n s (B * C * D) (S.image f) := by
  classical
  obtain ⟨_, hs, hC, hcap⟩ := hP
  refine ⟨hne.image _, hs, by positivity, ?_⟩
  intro m hm b
  obtain ⟨U, hu, hU⟩ := hinv m b
  have hsub : dyadicDescendants m n (S.image f) b ⊆
      (U.biUnion (dyadicDescendants m n P)).image f := by
    intro z hz
    obtain ⟨hmem, hanc⟩ := mem_filter.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hmem
    have ht := (hf a ha).ancestor hm
    rw [hanc] at ht
    exact mem_image.mpr ⟨a, mem_biUnion.mpr ⟨_, hU _ ht, mem_filter.mpr ⟨hS ha, rfl⟩⟩, rfl⟩
  have hcard := ((card_le_card hsub).trans card_image_le).trans card_biUnion_le
  calc
    _ ≤ ∑ a ∈ U, ((dyadicDescendants m n P a).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _a ∈ U, C * side m ^ s * P.card := sum_le_sum fun a _ => hcap m hm a
    _ = U.card * (C * side m ^ s * P.card) := by simp
    _ ≤ B * (C * side m ^ s * (D * (S.image f).card)) := by
      have : (U.card : ℝ) ≤ B := by exact_mod_cast hu
      have := side_pos m
      gcongr
    _ = _ := by ring

end
end Kolmogorov.PointToSet
