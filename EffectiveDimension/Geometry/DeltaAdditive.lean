/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Additive combinatorics at scale δ on the line

O'Regan–Shmerkin–Wang, *Simple proofs of discretised projection theorems*
(arXiv:2511.21656), §2.2: Lemma 2.1 (the Ruzsa triangle inequality for
δ-covering numbers) and the Plünnecke–Ruzsa consequences used in
Corollary 2.3, by discretisation into the integer cells `⌊a/δ⌋`.

`deltaCells δ A` is the set of cells `k ∈ ℤ` with `[kδ, (k+1)δ) ∩ A ≠ ∅`;
its cardinality is comparable to the δ-covering number of `A`. The cells
of a sum or difference of two sets differ from the sum or difference of
their cell sets by at most one in each element, so every finite additive
inequality transfers with a constant loss.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped Pointwise

/-- The integer cells `⌊a/δ⌋` met by a set of reals. -/
def deltaCells (δ : ℝ) (A : Set ℝ) : Set ℤ := (fun a => ⌊a / δ⌋) '' A

/-- The number of δ-cells met by a set; comparable to its δ-covering number. -/
noncomputable def deltaCount (δ : ℝ) (A : Set ℝ) : ℕ := (deltaCells δ A).ncard

/-! ### Floors of sums and differences -/

theorem floor_div_add_mem (δ a b : ℝ) :
    ⌊(a + b) / δ⌋ = ⌊a / δ⌋ + ⌊b / δ⌋ ∨ ⌊(a + b) / δ⌋ = ⌊a / δ⌋ + ⌊b / δ⌋ + 1 := by
  rw [add_div]
  have h1 := Int.le_floor_add (a / δ) (b / δ)
  have h2 := Int.le_floor_add_floor (a / δ) (b / δ)
  omega

theorem floor_div_sub_mem (δ a b : ℝ) :
    ⌊(a - b) / δ⌋ = ⌊a / δ⌋ - ⌊b / δ⌋ ∨ ⌊(a - b) / δ⌋ = ⌊a / δ⌋ - ⌊b / δ⌋ - 1 := by
  have h := floor_div_add_mem δ (a - b) b
  rw [sub_add_cancel] at h
  omega

/-! ### Comparing cell sets -/

/-- A finite set covered by a finite set and one translate of it has at most
twice its size. -/
theorem ncard_le_two_mul_of_subset_union_translate {S T : Set ℤ} (hT : T.Finite) (c : ℤ)
    (h : S ⊆ T ∪ (fun k => k + c) '' T) : S.ncard ≤ 2 * T.ncard := by
  have hU : (T ∪ (fun k => k + c) '' T).Finite := hT.union (hT.image _)
  calc S.ncard ≤ (T ∪ (fun k => k + c) '' T).ncard := ncard_le_ncard h hU
    _ ≤ T.ncard + ((fun k => k + c) '' T).ncard := ncard_union_le _ _
    _ = 2 * T.ncard := by
      rw [ncard_image_of_injective _ (add_left_injective c)]; ring

theorem deltaCells_add_subset (δ : ℝ) (A B : Set ℝ) :
    deltaCells δ (A + B) ⊆
      (deltaCells δ A + deltaCells δ B) ∪
        (fun k => k + 1) '' (deltaCells δ A + deltaCells δ B) := by
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  have hab : ⌊a / δ⌋ + ⌊b / δ⌋ ∈ deltaCells δ A + deltaCells δ B :=
    ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  show ⌊(a + b) / δ⌋ ∈ _
  rcases floor_div_add_mem δ a b with h | h
  · rw [h]; exact Or.inl hab
  · exact Or.inr ⟨_, hab, h.symm⟩

theorem add_deltaCells_subset (δ : ℝ) (A B : Set ℝ) :
    deltaCells δ A + deltaCells δ B ⊆
      deltaCells δ (A + B) ∪ (fun k => k + -1) '' deltaCells δ (A + B) := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  have hab : ⌊(a + b) / δ⌋ ∈ deltaCells δ (A + B) := ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  show ⌊a / δ⌋ + ⌊b / δ⌋ ∈ _
  rcases floor_div_add_mem δ a b with h | h
  · rw [← h]; exact Or.inl hab
  · exact Or.inr ⟨_, hab, by simp only; omega⟩

theorem deltaCells_sub_subset (δ : ℝ) (A B : Set ℝ) :
    deltaCells δ (A - B) ⊆
      (deltaCells δ A - deltaCells δ B) ∪
        (fun k => k + -1) '' (deltaCells δ A - deltaCells δ B) := by
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  have hab : ⌊a / δ⌋ - ⌊b / δ⌋ ∈ deltaCells δ A - deltaCells δ B :=
    ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  show ⌊(a - b) / δ⌋ ∈ _
  rcases floor_div_sub_mem δ a b with h | h
  · rw [h]; exact Or.inl hab
  · exact Or.inr ⟨_, hab, by simp only; omega⟩

theorem sub_deltaCells_subset (δ : ℝ) (A B : Set ℝ) :
    deltaCells δ A - deltaCells δ B ⊆
      deltaCells δ (A - B) ∪ (fun k => k + 1) '' deltaCells δ (A - B) := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  have hab : ⌊(a - b) / δ⌋ ∈ deltaCells δ (A - B) := ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  show ⌊a / δ⌋ - ⌊b / δ⌋ ∈ _
  rcases floor_div_sub_mem δ a b with h | h
  · rw [← h]; exact Or.inl hab
  · exact Or.inr ⟨_, hab, by simp only; omega⟩

/-! ### Finiteness -/

theorem deltaCells_finite_of_bounded {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : Bornology.IsBounded A) : (deltaCells δ A).Finite := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  refine (Set.finite_Icc ⌊-R / δ⌋ ⌊R / δ⌋).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  have h := hR ha
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right h.1 hδ.le),
    Int.floor_mono (div_le_div_of_nonneg_right h.2 hδ.le)⟩

/-! ### Transfer of the cell comparisons to counts -/

theorem ncard_add_eq_card {S T : Set ℤ} (hS : S.Finite) (hT : T.Finite) :
    (S + T).ncard = (hS.toFinset + hT.toFinset).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_add, hS.coe_toFinset, hT.coe_toFinset]

theorem ncard_sub_eq_card {S T : Set ℤ} (hS : S.Finite) (hT : T.Finite) :
    (S - T).ncard = (hS.toFinset - hT.toFinset).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_sub, hS.coe_toFinset, hT.coe_toFinset]

variable {δ : ℝ} {A B : Set ℝ}

theorem deltaCount_add_le (hA : (deltaCells δ A).Finite)
    (hB : (deltaCells δ B).Finite) :
    deltaCount δ (A + B) ≤ 2 * (deltaCells δ A + deltaCells δ B).ncard :=
  ncard_le_two_mul_of_subset_union_translate (hA.add hB) 1 (deltaCells_add_subset δ A B)

theorem ncard_add_deltaCells_le (hAB : (deltaCells δ (A + B)).Finite) :
    (deltaCells δ A + deltaCells δ B).ncard ≤ 2 * deltaCount δ (A + B) :=
  ncard_le_two_mul_of_subset_union_translate hAB (-1) (add_deltaCells_subset δ A B)

theorem deltaCount_sub_le (hA : (deltaCells δ A).Finite)
    (hB : (deltaCells δ B).Finite) :
    deltaCount δ (A - B) ≤ 2 * (deltaCells δ A - deltaCells δ B).ncard :=
  ncard_le_two_mul_of_subset_union_translate (hA.sub hB) (-1) (deltaCells_sub_subset δ A B)

theorem ncard_sub_deltaCells_le (hAB : (deltaCells δ (A - B)).Finite) :
    (deltaCells δ A - deltaCells δ B).ncard ≤ 2 * deltaCount δ (A - B) :=
  ncard_le_two_mul_of_subset_union_translate hAB 1 (sub_deltaCells_subset δ A B)

theorem deltaCells_add_finite (hA : (deltaCells δ A).Finite) (hB : (deltaCells δ B).Finite) :
    (deltaCells δ (A + B)).Finite :=
  ((hA.add hB).union ((hA.add hB).image _)).subset (deltaCells_add_subset δ A B)

theorem deltaCells_sub_finite (hA : (deltaCells δ A).Finite) (hB : (deltaCells δ B).Finite) :
    (deltaCells δ (A - B)).Finite :=
  ((hA.sub hB).union ((hA.sub hB).image _)).subset (deltaCells_sub_subset δ A B)

/-! ### Lemma 2.1: the Ruzsa triangle inequality at scale δ -/

/-- **O'Regan–Shmerkin–Wang, Lemma 2.1.** For bounded `X, Y, Z ⊆ ℝ`,
`|X − Z|_δ |Y|_δ ≤ 8 |X − Y|_δ |Y − Z|_δ`. -/
theorem deltaCount_ruzsa_triangle (hδ : 0 < δ) {X Y Z : Set ℝ}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) (hZ : Bornology.IsBounded Z) :
    deltaCount δ (X - Z) * deltaCount δ Y ≤
      8 * (deltaCount δ (X - Y) * deltaCount δ (Y - Z)) := by
  have fX := deltaCells_finite_of_bounded hδ hX
  have fY := deltaCells_finite_of_bounded hδ hY
  have fZ := deltaCells_finite_of_bounded hδ hZ
  have fXY := deltaCells_sub_finite fX fY
  have fYZ := deltaCells_sub_finite fY fZ
  have tri := Finset.ruzsa_triangle_inequality_sub_sub_sub fX.toFinset fY.toFinset fZ.toFinset
  rw [← ncard_sub_eq_card fX fZ, ← ncard_sub_eq_card fX fY, ← ncard_sub_eq_card fZ fY,
    ← Set.ncard_eq_toFinset_card _ fY] at tri
  have hZY : (deltaCells δ Z - deltaCells δ Y).ncard = (deltaCells δ Y - deltaCells δ Z).ncard := by
    rw [← neg_sub, ← Set.image_neg_eq_neg, Set.ncard_image_of_injective _ neg_injective]
  have h1 := deltaCount_sub_le fX fZ (A := X) (B := Z)
  have h2 := ncard_sub_deltaCells_le fXY (A := X) (B := Y)
  have h3 := ncard_sub_deltaCells_le fYZ (A := Y) (B := Z)
  rw [hZY] at tri
  calc deltaCount δ (X - Z) * deltaCount δ Y
      ≤ 2 * (deltaCells δ X - deltaCells δ Z).ncard * (deltaCells δ Y).ncard :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 2 * ((deltaCells δ X - deltaCells δ Y).ncard *
          (deltaCells δ Y - deltaCells δ Z).ncard) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ tri
    _ ≤ 2 * ((2 * deltaCount δ (X - Y)) * (2 * deltaCount δ (Y - Z))) := by
        gcongr
    _ = 8 * (deltaCount δ (X - Y) * deltaCount δ (Y - Z)) := by ring

/-! ### Corollary 2.3: doubling from a small sumset -/

/-- Plünnecke–Ruzsa with two summands, cleared of denominators. -/
theorem card_two_le_of_pluennecke {S T U : Finset ℤ} (hS : S.Nonempty)
    (h : ((T.card : ℚ≥0)) ≤ (U.card / S.card : ℚ≥0) ^ 2 * S.card) :
    T.card * S.card ≤ U.card ^ 2 := by
  have hpos : (0 : ℚ≥0) < S.card := by exact_mod_cast hS.card_pos
  have : ((T.card * S.card : ℕ) : ℚ≥0) ≤ ((U.card ^ 2 : ℕ) : ℚ≥0) := by
    push_cast
    calc (T.card : ℚ≥0) * S.card ≤ (U.card / S.card) ^ 2 * S.card * S.card := by
          gcongr
      _ = (U.card : ℚ≥0) ^ 2 := by field_simp
  exact_mod_cast this

/-- **O'Regan–Shmerkin–Wang, Corollary 2.3, sum part.**
`|X + X|_δ |Y|_δ ≤ 8 |Y + X|_δ²` for bounded `X, Y`. -/
theorem deltaCount_add_self_le (hδ : 0 < δ) {X Y : Set ℝ}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    deltaCount δ (X + X) * deltaCount δ Y ≤ 8 * deltaCount δ (Y + X) ^ 2 := by
  have fX := deltaCells_finite_of_bounded hδ hX
  have fY := deltaCells_finite_of_bounded hδ hY
  rcases (deltaCells δ Y).eq_empty_or_nonempty with hYe | hYne
  · simp [deltaCount, hYe]
  have hYf : fY.toFinset.Nonempty := by simpa using hYne
  have pl := Finset.pluennecke_ruzsa_inequality_nsmul_add hYf fX.toFinset 2
  rw [two_nsmul] at pl
  have key := card_two_le_of_pluennecke hYf pl
  rw [← ncard_add_eq_card fX fX, ← ncard_add_eq_card fY fX,
    ← Set.ncard_eq_toFinset_card _ fY] at key
  have h1 := deltaCount_add_le fX fX (δ := δ) (A := X) (B := X)
  have h2 := ncard_add_deltaCells_le (δ := δ) (A := Y) (B := X) (deltaCells_add_finite fY fX)
  calc deltaCount δ (X + X) * deltaCount δ Y
      ≤ 2 * (deltaCells δ X + deltaCells δ X).ncard * (deltaCells δ Y).ncard :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 2 * (deltaCells δ Y + deltaCells δ X).ncard ^ 2 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ key
    _ ≤ 2 * (2 * deltaCount δ (Y + X)) ^ 2 := by gcongr
    _ = 8 * deltaCount δ (Y + X) ^ 2 := by ring

/-- **O'Regan–Shmerkin–Wang, Corollary 2.3, difference part.**
`|X − X|_δ |Y|_δ ≤ 8 |Y + X|_δ²` for bounded `X, Y`. -/
theorem deltaCount_sub_self_le (hδ : 0 < δ) {X Y : Set ℝ}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    deltaCount δ (X - X) * deltaCount δ Y ≤ 8 * deltaCount δ (Y + X) ^ 2 := by
  have fX := deltaCells_finite_of_bounded hδ hX
  have fY := deltaCells_finite_of_bounded hδ hY
  rcases (deltaCells δ Y).eq_empty_or_nonempty with hYe | hYne
  · simp [deltaCount, hYe]
  have hYf : fY.toFinset.Nonempty := by simpa using hYne
  have pl := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hYf fX.toFinset 1 1
  rw [one_nsmul, show (1 + 1 : ℕ) = 2 from rfl] at pl
  have key := card_two_le_of_pluennecke hYf pl
  rw [← ncard_sub_eq_card fX fX, ← ncard_add_eq_card fY fX,
    ← Set.ncard_eq_toFinset_card _ fY] at key
  have h1 := deltaCount_sub_le fX fX (δ := δ) (A := X) (B := X)
  have h2 := ncard_add_deltaCells_le (δ := δ) (A := Y) (B := X) (deltaCells_add_finite fY fX)
  calc deltaCount δ (X - X) * deltaCount δ Y
      ≤ 2 * (deltaCells δ X - deltaCells δ X).ncard * (deltaCells δ Y).ncard :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 2 * (deltaCells δ Y + deltaCells δ X).ncard ^ 2 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ key
    _ ≤ 2 * (2 * deltaCount δ (Y + X)) ^ 2 := by gcongr
    _ = 8 * deltaCount δ (Y + X) ^ 2 := by ring

end Kolmogorov.PointToSet
