/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWThm27EmptySet

/-!
# Covering numbers against occupied cells

Orponen–Shmerkin–Wang, arXiv:2209.00348, Section 1.6 and Definition 2.5.
The covering number `oswClosedCoveringNumber` is an infimum over finite covers by closed balls.
Given a map `c` from the ambient space to a type of cells, this module compares the covering
number of a set with the number of cells it occupies, from an arbitrary finite cover (no
minimizing cover is chosen):

* `oswClosedCoveringNumber_le_card`: if points of one cell are within `δ` of each other, the
  covering number is at most the number of occupied cells;
* `card_le_mul_oswClosedCoveringNumber`: if the cells met by a `δ`-ball number at most `M`, the
  number of occupied cells is at most `M` times the covering number;
* `card_filter_le_of_nonconc`: the normalized nonconcentration inequality of Definition 2.5
  bounds the number of occupied cells inside one coarse class.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open scoped ENNReal

variable {A I : Type*}

/-- The covering number is at most the number of occupied cells when the points of one cell are
within `δ` of each other. -/
theorem oswClosedCoveringNumber_le_card (d : A → A → ℝ) (δ : ℝ) (S : Set A) (c : A → I)
    (F : Finset I) (hS : ∀ i ∈ F, ∃ a ∈ S, c a = i) (hF : ∀ a ∈ S, c a ∈ F)
    (hd : ∀ a ∈ S, ∀ a' ∈ S, c a = c a' → d a a' ≤ δ) :
    oswClosedCoveringNumber d δ S ≤ F.card := by
  classical
  let G : Finset A := F.attach.image (fun i => (hS i.1 i.2).choose)
  have hcov : S ⊆ ⋃ z ∈ G, {y | d z y ≤ δ} := by
    intro a ha
    have hi := hF a ha
    have hrep := (hS (c a) hi).choose_spec
    refine Set.mem_iUnion₂.mpr ⟨(hS (c a) hi).choose, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨c a, hi⟩, Finset.mem_attach _ _, rfl⟩
    · exact hd _ hrep.1 a ha hrep.2
  have hG : G.card ≤ F.card := by
    refine Finset.card_image_le.trans ?_
    simp
  unfold oswClosedCoveringNumber
  exact iInf_le_of_le G (iInf_le_of_le hcov (by exact_mod_cast hG))

/-- The number of occupied cells is at most `M` times the covering number, when a `δ`-ball meets at
most `M` cells of the set `S₀ ⊇ S`. -/
theorem card_le_mul_oswClosedCoveringNumber [DecidableEq I] (d : A → A → ℝ) (δ : ℝ)
    (S S₀ : Set A) (hSS : S ⊆ S₀) (c : A → I) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : ∀ (z : A) (F' : Finset I), (∀ i ∈ F', ∃ a ∈ S₀, c a = i ∧ d z a ≤ δ) → F'.card ≤ M)
    (F : Finset I) (hF : ∀ i ∈ F, ∃ a ∈ S, c a = i) :
    (F.card : ℝ≥0∞) ≤ (M : ℝ≥0∞) * oswClosedCoveringNumber d δ S := by
  classical
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have key : (F.card : ℝ≥0∞) / M ≤ oswClosedCoveringNumber d δ S := by
    unfold oswClosedCoveringNumber
    refine le_iInf fun G => le_iInf fun hG => ?_
    rw [ENNReal.div_le_iff hM0 hMt]
    have hsub : F ⊆ G.biUnion (fun z => F.filter (fun i => ∃ a ∈ S₀, c a = i ∧ d z a ≤ δ)) := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := hF i hi
      have := hG ha
      obtain ⟨z, hz, haz⟩ := Set.mem_iUnion₂.mp this
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hi, a, hSS ha, rfl, haz⟩⟩
    have h1 : F.card ≤ G.card * M := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ z ∈ G, (F.filter (fun i => ∃ a ∈ S₀, c a = i ∧ d z a ≤ δ)).card
          ≤ ∑ _z ∈ G, M := Finset.sum_le_sum fun z _ => hM z _ (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = G.card * M := by simp
    calc (F.card : ℝ≥0∞) ≤ ((G.card * M : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
      _ = (G.card : ℝ≥0∞) * M := by push_cast; ring
  rw [ENNReal.div_le_iff hM0 hMt] at key
  rwa [mul_comm] at key

/-- The occupied cells of a coarse class are bounded by the nonconcentration inequality
`N_δ(S ∩ B(x, r)) ≤ C r^s N_δ(S)` of Definition 2.5. Here `g` sends a cell to its coarse class,
points whose cells lie in one class are at distance at most `r`, a `δ`-ball meets at most `M`
cells, and `Fs` is the set of occupied cells of `S`, which is at least the covering number. -/
theorem card_filter_le_of_nonconc {J : Type*} [DecidableEq I] [DecidableEq J] (d : A → A → ℝ) (δ r C s : ℝ)
    (S S₀ : Set A) (hSS : S ⊆ S₀) (c : A → I) (g : I → J) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : ∀ (z : A) (F' : Finset I), (∀ i ∈ F', ∃ a ∈ S₀, c a = i ∧ d z a ≤ δ) → F'.card ≤ M)
    (hdiam : ∀ a ∈ S₀, ∀ a' ∈ S₀, g (c a) = g (c a') → d a a' ≤ r)
    (hδr : δ ≤ r) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hnc : ∀ (x : A) (r' : ℝ), δ ≤ r' →
      oswClosedCoveringNumber d δ (S ∩ {y | d x y ≤ r'}) ≤
        ENNReal.ofReal (C * r' ^ s) * oswClosedCoveringNumber d δ S)
    (Fs : Finset I) (hFs : ∀ i, i ∈ Fs ↔ ∃ a ∈ S, c a = i)
    (hcov : oswClosedCoveringNumber d δ S ≤ Fs.card) (j : J) :
    ((Fs.filter (fun i => g i = j)).card : ℝ) ≤ M * (C * r ^ s) * Fs.card := by
  classical
  have hr0 : 0 ≤ r := hδ.trans hδr
  have hnn : 0 ≤ (M : ℝ) * (C * r ^ s) * Fs.card :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hr0 _)))
      (Nat.cast_nonneg _)
  by_cases hj : ∃ i ∈ Fs, g i = j
  swap
  · have : Fs.filter (fun i => g i = j) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i hi hgi => hj ⟨i, hi, hgi⟩
    rw [this]
    simpa using hnn
  obtain ⟨i0, hi0, hgi0⟩ := hj
  obtain ⟨a0, ha0, rfl⟩ := (hFs i0).mp hi0
  set B : Finset I := Fs.filter (fun i => ∃ a ∈ S ∩ {y | d a0 y ≤ r}, c a = i) with hB
  have hsub : Fs.filter (fun i => g i = j) ⊆ B := by
    intro i hi
    obtain ⟨hiF, hgi⟩ := Finset.mem_filter.mp hi
    obtain ⟨a, ha, rfl⟩ := (hFs i).mp hiF
    refine Finset.mem_filter.mpr ⟨hiF, a, ⟨ha, ?_⟩, rfl⟩
    exact hdiam a0 (hSS ha0) a (hSS ha) (by rw [hgi0, hgi])
  have hBc : (B.card : ℝ≥0∞) ≤ (M : ℝ≥0∞) *
      oswClosedCoveringNumber d δ (S ∩ {y | d a0 y ≤ r}) := by
    refine card_le_mul_oswClosedCoveringNumber d δ _ S₀ (fun a ha => hSS ha.1) c M hM1 hM B ?_
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have h1 : ((Fs.filter (fun i => g i = j)).card : ℝ≥0∞) ≤
      (M : ℝ≥0∞) * (ENNReal.ofReal (C * r ^ s) * (Fs.card : ℝ≥0∞)) := by
    calc ((Fs.filter (fun i => g i = j)).card : ℝ≥0∞) ≤ B.card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := hBc
      _ ≤ (M : ℝ≥0∞) * (ENNReal.ofReal (C * r ^ s) * oswClosedCoveringNumber d δ S) :=
          mul_le_mul' le_rfl (hnc a0 r hδr)
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hcov)
  have h2 : (M : ℝ≥0∞) * (ENNReal.ofReal (C * r ^ s) * (Fs.card : ℝ≥0∞)) =
      ENNReal.ofReal ((M : ℝ) * (C * r ^ s) * Fs.card) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hC (Real.rpow_nonneg hr0 _))), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]
  rw [h2] at h1
  have h3 : ((Fs.filter (fun i => g i = j)).card : ℝ≥0∞) =
      ENNReal.ofReal ((Fs.filter (fun i => g i = j)).card : ℝ) := (ENNReal.ofReal_natCast _).symm
  rw [h3] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h1

/-- The occupied cells of a set whose cells lie in a finite box form a finite set of cells. -/
theorem exists_cell_finset (S : Set A) (c : A → I) (box : Finset I) (hbox : ∀ a ∈ S, c a ∈ box) :
    ∃ Fs : Finset I, ∀ i, i ∈ Fs ↔ ∃ a ∈ S, c a = i := by
  classical
  refine ⟨box.filter (fun i => ∃ a ∈ S, c a = i), fun i => ?_⟩
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨hbox a ha, a, ha, rfl⟩

end

end Kolmogorov.PointToSet
