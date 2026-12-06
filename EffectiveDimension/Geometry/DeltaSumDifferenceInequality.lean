/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaAdditive

/-!
# The difference set against the sum set at scale δ

O'Regan–Shmerkin–Wang, *Simple proofs of discretised projection theorems*
(arXiv:2511.21656), Corollary 2.4.  As printed, the bound
`|X − Y|_δ ≲ |X + Y|_δ³ / |Y|_δ²` is false (`osw_corollary24_printed_false`).
The route the paper indicates, the triangle inequality with `Z = −Y` followed by
Corollary 2.3, yields the denominator `|X|_δ |Y|_δ`, which is the form proved
here: `|X − Y|_δ |X|_δ |Y|_δ ≤ 256 |X + Y|_δ³`.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped Pointwise

/-- The negative of a bounded set of reals is bounded. -/
theorem isBounded_neg_set {A : Set ℝ} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (-A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx => ?_
  have h := hR (Set.mem_neg.mp hx)
  rw [Metric.mem_closedBall, Real.dist_eq] at h ⊢
  simpa using h

/-- The sum of two bounded sets of reals is bounded. -/
theorem isBounded_add_set {A B : Set ℝ} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (A + B) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  obtain ⟨S, hS⟩ := hB.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + S)).subset ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h1 := hR ha
  have h2 := hS hb
  rw [Metric.mem_closedBall, Real.dist_eq] at h1 h2 ⊢
  simp only [sub_zero] at h1 h2 ⊢
  exact (abs_add_le a b).trans (add_le_add h1 h2)

/-- Reflection moves each cell of `A` to a cell of `−A` up to one unit. -/
theorem deltaCells_neg_subset (δ : ℝ) (A : Set ℝ) :
    deltaCells δ (-A) ⊆ -deltaCells δ A ∪ (fun k => k + -1) '' (-deltaCells δ A) := by
  rintro _ ⟨b, hb, rfl⟩
  have ha : -b ∈ A := hb
  have hk : ⌊(-b) / δ⌋ ∈ deltaCells δ A := ⟨-b, ha, rfl⟩
  have hneg : -⌊(-b) / δ⌋ ∈ -deltaCells δ A := by
    rw [Set.mem_neg, neg_neg]
    exact hk
  have h1 : ⌊b / δ⌋ = -⌈(-b) / δ⌉ := by
    rw [neg_div, Int.ceil_neg, neg_neg]
  have h2 : ⌊(-b) / δ⌋ ≤ ⌈(-b) / δ⌉ := Int.floor_le_ceil _
  have h3 : ⌈(-b) / δ⌉ ≤ ⌊(-b) / δ⌋ + 1 := Int.ceil_le_floor_add_one _
  show ⌊b / δ⌋ ∈ _
  rcases (by omega : ⌈(-b) / δ⌉ = ⌊(-b) / δ⌋ ∨ ⌈(-b) / δ⌉ = ⌊(-b) / δ⌋ + 1) with h | h
  · rw [h1, h]
    exact Or.inl hneg
  · refine Or.inr ⟨-⌊(-b) / δ⌋, hneg, ?_⟩
    show -⌊(-b) / δ⌋ + -1 = ⌊b / δ⌋
    omega

/-- Reflection changes the cell count by at most a factor of two. -/
theorem deltaCount_neg_le {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : Bornology.IsBounded A) :
    deltaCount δ (-A) ≤ 2 * deltaCount δ A := by
  have hT : (-deltaCells δ A).Finite := (deltaCells_finite_of_bounded hδ hA).neg
  calc deltaCount δ (-A) ≤ 2 * (-deltaCells δ A).ncard :=
        ncard_le_two_mul_of_subset_union_translate hT (-1) (deltaCells_neg_subset δ A)
    _ = 2 * deltaCount δ A := by
        unfold deltaCount
        rw [← Set.image_neg_eq_neg, Set.ncard_image_of_injective _ neg_injective]

/-- **O'Regan–Shmerkin–Wang, Corollary 2.4, with the denominator `|X|_δ |Y|_δ`.**
For bounded `X, Y ⊆ ℝ`,
`|X − Y|_δ |X|_δ |Y|_δ ≤ 256 |X + Y|_δ³`.
The printed denominator `|Y|_δ²` fails (`osw_corollary24_printed_false`). -/
theorem osw_corollary24_sub_le_add_cube {δ : ℝ} (hδ : 0 < δ) {X Y : Set ℝ}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    deltaCount δ (X - Y) * deltaCount δ X * deltaCount δ Y ≤
      256 * deltaCount δ (X + Y) ^ 3 := by
  have hN : Bornology.IsBounded (-X) := isBounded_neg_set hX
  have hXY : Bornology.IsBounded (X + Y) := isBounded_add_set hX hY
  have tri := deltaCount_ruzsa_triangle hδ hX hN hY
  have e1 : X - -X = X + X := by rw [sub_eq_add_neg, neg_neg]
  have e2 : -X - Y = -(X + Y) := by rw [sub_eq_add_neg, neg_add]
  rw [e1, e2] at tri
  have hx : deltaCount δ X ≤ 2 * deltaCount δ (-X) := by
    have h := deltaCount_neg_le hδ hN
    rwa [neg_neg] at h
  have hn : deltaCount δ (-(X + Y)) ≤ 2 * deltaCount δ (X + Y) := deltaCount_neg_le hδ hXY
  have cor := deltaCount_add_self_le hδ hX hY
  rw [add_comm Y X] at cor
  calc deltaCount δ (X - Y) * deltaCount δ X * deltaCount δ Y
      ≤ deltaCount δ (X - Y) * (2 * deltaCount δ (-X)) * deltaCount δ Y := by gcongr
    _ = 2 * (deltaCount δ (X - Y) * deltaCount δ (-X)) * deltaCount δ Y := by ring
    _ ≤ 2 * (8 * (deltaCount δ (X + X) * deltaCount δ (-(X + Y)))) * deltaCount δ Y := by
        gcongr
    _ ≤ 2 * (8 * (deltaCount δ (X + X) * (2 * deltaCount δ (X + Y)))) * deltaCount δ Y := by
        gcongr
    _ = 32 * deltaCount δ (X + Y) * (deltaCount δ (X + X) * deltaCount δ Y) := by ring
    _ ≤ 32 * deltaCount δ (X + Y) * (8 * deltaCount δ (X + Y) ^ 2) := by gcongr
    _ = 256 * deltaCount δ (X + Y) ^ 3 := by ring

/-- For sets of comparable size, `|Y|_δ ≤ K |X|_δ`, the printed shape of
Corollary 2.4 holds with constant `256 K`. -/
theorem osw_corollary24_of_comparable {δ : ℝ} (hδ : 0 < δ) {X Y : Set ℝ}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) {K : ℕ}
    (hK : deltaCount δ Y ≤ K * deltaCount δ X) :
    deltaCount δ (X - Y) * deltaCount δ Y ^ 2 ≤ 256 * K * deltaCount δ (X + Y) ^ 3 := by
  have h := osw_corollary24_sub_le_add_cube hδ hX hY
  calc deltaCount δ (X - Y) * deltaCount δ Y ^ 2
      = deltaCount δ (X - Y) * deltaCount δ Y * deltaCount δ Y := by ring
    _ ≤ deltaCount δ (X - Y) * (K * deltaCount δ X) * deltaCount δ Y := by gcongr
    _ = K * (deltaCount δ (X - Y) * deltaCount δ X * deltaCount δ Y) := by ring
    _ ≤ K * (256 * deltaCount δ (X + Y) ^ 3) := by gcongr
    _ = 256 * K * deltaCount δ (X + Y) ^ 3 := by ring

end Kolmogorov.PointToSet
