/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionIndex
import EffectiveDimension.Geometry.FiniteBSG

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: the Balog–Szemerédi–Gowers step on cell indices

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. After two
applications of Lemma 2.7 every kept square `a ∈ T` carries a pair of line-cell indices
`pairIdx a = (j, k)` for the forms `U = linForm cU`, `V = linForm cV`. Let `G` be the set of these pairs and
`A`, `B` its coordinate projections. The sums `j + k` lie within a bounded number of cells of
`(U + V)(E_T)`, so `|G + |` is controlled by `N_δ((U+V)(E_T))`. The finite BSG theorem then yields
`A' ⊆ A`, `B' ⊆ B` with small `|A' + B'|` and a large set `F ⊆ T` of squares whose pair lies in
`A' × B'`.
-/

open MeasureTheory Set Metric
open scoped Pointwise

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-- First coordinates of the index pairs. -/
noncomputable def idxA (δ : ℝ) (cU cV : ℝ × ℝ) (S₁ S₂ : Finset ℤ) (T : Finset (ℤ × ℤ)) : Finset ℤ := by
  classical
  exact (T.image (pairIdx δ cU cV S₁ S₂)).image Prod.fst

/-- Second coordinates of the index pairs. -/
noncomputable def idxB (δ : ℝ) (cU cV : ℝ × ℝ) (S₁ S₂ : Finset ℤ) (T : Finset (ℤ × ℤ)) : Finset ℤ := by
  classical
  exact (T.image (pairIdx δ cU cV S₁ S₂)).image Prod.snd

/-- The number of cells of slack in the sum bound. -/
noncomputable def sumSlack (cU cV : ℝ × ℝ) : ℤ := ⌈formWidth cU + formWidth cV + 2⌉ + 1

theorem sumSlack_nonneg (cU cV : ℝ × ℝ) : 0 ≤ sumSlack cU cV := by
  unfold sumSlack
  have : (0 : ℝ) ≤ formWidth cU + formWidth cV + 2 := by
    have := formWidth_nonneg cU; have := formWidth_nonneg cV; linarith
  have := Int.ceil_nonneg this
  omega

theorem pairIdx_subset_product {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ} (T : Finset (ℤ × ℤ)) :
    T.image (pairIdx δ cU cV S₁ S₂) ⊆ idxA δ cU cV S₁ S₂ T ×ˢ idxB δ cU cV S₁ S₂ T := by
  classical
  intro p hp
  rw [Finset.mem_product]
  unfold idxA idxB
  constructor
  · convert Finset.mem_image_of_mem Prod.fst hp
  · convert Finset.mem_image_of_mem Prod.snd hp

theorem idxA_subset {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ} {P T : Finset (ℤ × ℤ)}
    (hTU : T ⊆ meetCells δ (linForm cU) S₁ P) : idxA δ cU cV S₁ S₂ T ⊆ S₁ := by
  classical
  intro j hj
  unfold idxA at hj
  have hj' : j ∈ (T.image (pairIdx δ cU cV S₁ S₂)).image Prod.fst := by convert hj
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
  exact (meetIdx_spec (hTU ha)).1

theorem idxB_subset {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ} {Q T : Finset (ℤ × ℤ)}
    (hTV : T ⊆ meetCells δ (linForm cV) S₂ Q) : idxB δ cU cV S₁ S₂ T ⊆ S₂ := by
  classical
  intro k hk
  unfold idxB at hk
  have hk' : k ∈ (T.image (pairIdx δ cU cV S₁ S₂)).image Prod.snd := by convert hk
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
  exact (meetIdx_spec (hTV ha)).1

/-- **Sum bound**: the index sums occupy at most `(2W+1) N_δ((U+V)(E_T))` integers. -/
theorem card_image_sum_le (hδ : 0 < δ) {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ}
    {P Q T : Finset (ℤ × ℤ)} (hTU : T ⊆ meetCells δ (linForm cU) S₁ P)
    (hTV : T ⊆ meetCells δ (linForm cV) S₂ Q) :
    (((T.image (pairIdx δ cU cV S₁ S₂)).image fun p => p.1 + p.2).card : ℝ) ≤
      (2 * sumSlack cU cV + 1 : ℤ) * deltaCount δ (linForm (cU + cV) '' cellUnion2 δ T) := by
  classical
  set M := sumSlack cU cV
  have hM := sumSlack_nonneg cU cV
  have hK := isCompact_linForm_image (cU + cV) δ T
  have hfin := deltaCells_finite_of_bounded hδ hK.isBounded
  set D := hfin.toFinset
  have hsub : ((T.image (pairIdx δ cU cV S₁ S₂)).image fun p => p.1 + p.2) ⊆
      D.biUnion fun i => Finset.Icc (i - M) (i + M) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨i, hi, hmem⟩ := sum_mem_thicken hδ (hTU ha) (hTV ha)
    refine Finset.mem_biUnion.2 ⟨i, ?_, hmem⟩
    rw [Set.Finite.mem_toFinset]
    refine Set.image_mono (Set.image_mono ?_) hi
    intro z hz; exact mem_cellUnion2.2 ⟨a, ha, hz⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hIcc : ∀ i ∈ D, (Finset.Icc (i - M) (i + M)).card = (2 * M + 1).toNat := by
    intro i _; rw [Int.card_Icc]; congr 1; ring
  rw [Finset.sum_congr rfl hIcc, Finset.sum_const, smul_eq_mul] at hcard
  have hD : D.card = deltaCount δ (linForm (cU + cV) '' cellUnion2 δ T) := by
    unfold deltaCount; rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hD] at hcard
  have h2 : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  calc _ ≤ ((deltaCount δ (linForm (cU + cV) '' cellUnion2 δ T) * (2 * M + 1).toNat : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = _ := by push_cast [h2]; ring

/-- **The BSG step on cell indices.** -/
theorem exists_bsg_cells (hδ : 0 < δ) {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ}
    {P Q T : Finset (ℤ × ℤ)} (hTU : T ⊆ meetCells δ (linForm cU) S₁ P)
    (hTV : T ⊆ meetCells δ (linForm cV) S₂ Q) {K : ℝ} (hK : 1 ≤ K)
    (hGK : ((idxA δ cU cV S₁ S₂ T).card : ℝ) * (idxB δ cU cV S₁ S₂ T).card ≤
      K * (T.image (pairIdx δ cU cV S₁ S₂)).card) :
    ∃ A' ⊆ idxA δ cU cV S₁ S₂ T, ∃ B' ⊆ idxB δ cU cV S₁ S₂ T,
      ((idxA δ cU cV S₁ S₂ T).card : ℝ) ≤ 6 * K * A'.card ∧
      ((idxB δ cU cV S₁ S₂ T).card : ℝ) ≤ 4 * K * B'.card ∧
      ((idxA δ cU cV S₁ S₂ T).card : ℝ) * (idxB δ cU cV S₁ S₂ T).card ≤
        24 * K ^ 2 * (T.filter fun a => pairIdx δ cU cV S₁ S₂ a ∈ A' ×ˢ B').card ∧
      ((A' + B').card : ℝ) * ((idxA δ cU cV S₁ S₂ T).card * (idxB δ cU cV S₁ S₂ T).card) ≤
        12288 * K ^ 5 * ((2 * sumSlack cU cV + 1 : ℤ) *
          (deltaCount δ (linForm (cU + cV) '' cellUnion2 δ T) : ℝ)) ^ 3 := by
  classical
  obtain ⟨A', hA', B', hB', h1, h2, h3, h4⟩ :=
    bsg _ _ _ (pairIdx_subset_product (δ := δ) (cU := cU) (cV := cV) (S₁ := S₁) (S₂ := S₂) T) hK hGK
  refine ⟨A', hA', B', hB', h1, h2, ?_, ?_⟩
  · refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : ((T.image (pairIdx δ cU cV S₁ S₂)).filter fun p => p.1 ∈ A' ∧ p.2 ∈ B') ⊆
        (T.filter fun a => pairIdx δ cU cV S₁ S₂ a ∈ A' ×ˢ B').image (pairIdx δ cU cV S₁ S₂) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, Finset.mem_product.2 hp2⟩, rfl⟩
    exact_mod_cast (Finset.card_le_card this).trans Finset.card_image_le
  · refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_image_sum_le hδ hTU hTV) 3

/-- **Index-level Ruzsa bounds** from a small sumset `A' + B'`. -/
theorem ruzsa_index_bounds (A' B' : Finset ℤ) :
    ((A' - A').card : ℝ) * B'.card ≤ ((A' + B').card : ℝ) ^ 2 ∧
      ((A' + A').card : ℝ) * B'.card ≤ ((A' + B').card : ℝ) ^ 2 ∧
      ((B' - A').card : ℝ) * A'.card * B'.card ≤ ((A' + B').card : ℝ) ^ 3 := by
  have h1 := Finset.ruzsa_triangle_inequality_sub_add_add A' B' A'
  have h2 := Finset.ruzsa_triangle_inequality_add_add_add A' B' A'
  have h3 := Finset.ruzsa_triangle_inequality_sub_add_add B' A' A'
  rw [add_comm B' A'] at h2 h3
  have h1' : ((A' - A').card : ℝ) * B'.card ≤ (A' + B').card * (A' + B').card := by exact_mod_cast h1
  have h2' : ((A' + A').card : ℝ) * B'.card ≤ (A' + B').card * (A' + B').card := by exact_mod_cast h2
  have h3' : ((B' - A').card : ℝ) * A'.card ≤ (A' + B').card * (A' + A').card := by exact_mod_cast h3
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc ((B' - A').card : ℝ) * A'.card * B'.card ≤ (A' + B').card * (A' + A').card * B'.card := by
        gcongr
    _ = (A' + B').card * ((A' + A').card * B'.card) := by ring
    _ ≤ (A' + B').card * ((A' + B').card * (A' + B').card) := by gcongr
    _ = _ := by ring

end Kolmogorov.PointToSet
