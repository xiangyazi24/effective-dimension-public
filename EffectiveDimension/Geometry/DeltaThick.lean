/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CellCollision
import EffectiveDimension.Geometry.DeltaPluennecke

/-!
# Thick sets: δ-covering numbers versus Lebesgue measure

A set `U ⊆ ℝ` is `ℓ`-thick if every point of `U` lies in a closed interval of length `ℓ`
contained in `U`. Finite unions of δ-balls, their dilates and all sums with them are thick. For
such sets the δ-cell count and the Lebesgue measure agree up to constants:
`|U| ≤ δ |U|_δ` always, and `ℓ |U|_δ ≤ 6 |U|` when `U` is `ℓ`-thick with `ℓ ≤ δ`.

This is the bridge used for Proposition 4.1 and Theorem 1.2 of O'Regan–Shmerkin–Wang
(arXiv:2511.21656), where the source passes freely between `|·|` and `|·|_δ`; Lebesgue measure
scales exactly under dilation, cell counts satisfy the additive inequalities.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- Every point lies in a closed interval of length `ℓ` inside the set. -/
def IsThick (ℓ : ℝ) (U : Set ℝ) : Prop :=
  ∀ u ∈ U, ∃ a, u ∈ Icc a (a + ℓ) ∧ Icc a (a + ℓ) ⊆ U

theorem IsThick.mono {ℓ ℓ' : ℝ} {U : Set ℝ} (h : IsThick ℓ U) (hℓ : ℓ' ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    IsThick ℓ' U := by
  intro u hu
  obtain ⟨a, ⟨h1, h2⟩, hsub⟩ := h u hu
  by_cases hle : u ≤ a + ℓ'
  · exact ⟨a, ⟨h1, hle⟩, (Icc_subset_Icc le_rfl (by linarith)).trans hsub⟩
  · refine ⟨u - ℓ', ⟨by linarith, by linarith⟩, ?_⟩
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans hsub

theorem IsThick.add_left {ℓ : ℝ} {Y : Set ℝ} (h : IsThick ℓ Y) (X : Set ℝ) :
    IsThick ℓ (X + Y) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, ⟨h1, h2⟩, hsub⟩ := h y hy
  refine ⟨x + a, ⟨by linarith, by linarith⟩, ?_⟩
  intro z hz
  refine ⟨x, hx, z - x, hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩

theorem IsThick.add_right {ℓ : ℝ} {X : Set ℝ} (h : IsThick ℓ X) (Y : Set ℝ) :
    IsThick ℓ (X + Y) := by
  rw [add_comm]; exact h.add_left Y

theorem IsThick.smul {ℓ : ℝ} {U : Set ℝ} (h : IsThick ℓ U) {c : ℝ} (hc : 0 < c) :
    IsThick (c * ℓ) (c • U) := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨a, ⟨h1, h2⟩, hsub⟩ := h u hu
  refine ⟨c * a, ⟨?_, ?_⟩, ?_⟩
  · simp only [smul_eq_mul]; exact mul_le_mul_of_nonneg_left h1 hc.le
  · simp only [smul_eq_mul]; nlinarith
  · intro z hz
    refine ⟨z / c, hsub ⟨?_, ?_⟩, by simp [smul_eq_mul]; field_simp⟩
    · rw [le_div_iff₀ hc]; linarith [hz.1]
    · rw [div_le_iff₀ hc]; linarith [hz.2]

theorem IsThick.neg {ℓ : ℝ} {U : Set ℝ} (h : IsThick ℓ U) : IsThick ℓ (-U) := by
  intro u hu
  obtain ⟨a, ⟨h1, h2⟩, hsub⟩ := h (-u) hu
  refine ⟨-(a + ℓ), ⟨by linarith, by linarith⟩, fun z hz => ?_⟩
  show -z ∈ U
  exact hsub ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- Lebesgue measure is at most `δ` times the cell count. -/
theorem volume_le_deltaCount {δ : ℝ} (hδ : 0 < δ) {U : Set ℝ} (hU : (deltaCells δ U).Finite) :
    volume U ≤ ENNReal.ofReal (δ * deltaCount δ U) := by
  have hsub : U ⊆ ⋃ k ∈ hU.toFinset, cell δ k := by
    intro u hu
    simp only [mem_iUnion, hU.mem_toFinset, exists_prop]
    exact ⟨⌊u / δ⌋, ⟨u, hu, rfl⟩, (mem_cell_iff hδ).2 rfl⟩
  calc volume U ≤ volume (⋃ k ∈ hU.toFinset, cell δ k) := measure_mono hsub
    _ ≤ ∑ k ∈ hU.toFinset, volume (cell δ k) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (δ * deltaCount δ U) := by
      simp only [volume_cell, Finset.sum_const, nsmul_eq_mul]
      rw [deltaCount, Set.ncard_eq_toFinset_card _ hU, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, mul_comm]

/-- A thick interval meets one of the two cells around its right end in at least half its
length. -/
theorem exists_heavy_cell {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hℓδ : ℓ ≤ δ) {U : Set ℝ}
    {u a : ℝ} (hua : u ∈ Icc a (a + ℓ)) (hsub : Icc a (a + ℓ) ⊆ U) :
    ∃ j : ℕ, j ≤ 2 ∧ ENNReal.ofReal (ℓ / 2) ≤
      volume (U ∩ cell δ (⌊u / δ⌋ - 1 + j)) := by
  set m := ⌊(a + ℓ) / δ⌋
  have hm1 : m * δ ≤ a + ℓ := by
    have := Int.floor_le ((a + ℓ) / δ); rwa [le_div_iff₀ hδ] at this
  have hm2 : a + ℓ < (m + 1) * δ := by
    have := Int.lt_floor_add_one ((a + ℓ) / δ); rwa [div_lt_iff₀ hδ] at this
  have hk1 : ⌊u / δ⌋ ≤ m := Int.floor_mono (div_le_div_of_nonneg_right hua.2 hδ.le)
  have hk2 : m ≤ ⌊u / δ⌋ + 1 := by
    rw [← Int.lt_add_one_iff, Int.floor_lt]
    rw [div_lt_iff₀ hδ]; push_cast
    have := Int.lt_floor_add_one (u / δ); rw [div_lt_iff₀ hδ] at this
    nlinarith [hua.1]
  have hJ : Icc a (a + ℓ) ⊆ (U ∩ cell δ (m - 1)) ∪ (U ∩ cell δ m) := by
    intro z hz
    have hzU := hsub hz
    by_cases hzm : z < m * δ
    · left; refine ⟨hzU, ?_, ?_⟩
      · push_cast; nlinarith [hz.1]
      · push_cast; linarith
    · right; refine ⟨hzU, by push Not at hzm; exact hzm, by linarith [hz.2]⟩
  have hvol : ENNReal.ofReal ℓ ≤ volume (U ∩ cell δ (m - 1)) + volume (U ∩ cell δ m) := by
    calc ENNReal.ofReal ℓ = volume (Icc a (a + ℓ)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ volume ((U ∩ cell δ (m - 1)) ∪ (U ∩ cell δ m)) := measure_mono hJ
      _ ≤ _ := measure_union_le _ _
  have hhalf : ENNReal.ofReal (ℓ / 2) ≤ volume (U ∩ cell δ (m - 1)) ∨
      ENNReal.ofReal (ℓ / 2) ≤ volume (U ∩ cell δ m) := by
    by_contra hc
    push Not at hc
    have := ENNReal.add_lt_add hc.1 hc.2
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
    exact absurd hvol (not_le.2 this)
  rcases hhalf with h | h
  · refine ⟨(m - ⌊u / δ⌋).toNat, by omega, ?_⟩
    convert h using 4; omega
  · refine ⟨(m + 1 - ⌊u / δ⌋).toNat, by omega, ?_⟩
    convert h using 4; omega

/-- **Cell count of a thick set.** If `U` is measurable, bounded and `ℓ`-thick with
`0 < ℓ ≤ δ`, then `ℓ |U|_δ ≤ 6 |U|`. -/
theorem deltaCount_mul_le_volume {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hℓδ : ℓ ≤ δ) {U : Set ℝ}
    (hUm : MeasurableSet U) (hU : (deltaCells δ U).Finite) (hth : IsThick ℓ U) :
    ENNReal.ofReal (ℓ * deltaCount δ U) ≤ 6 * volume U := by
  set H := hU.toFinset.filter fun k => ENNReal.ofReal (ℓ / 2) ≤ volume (U ∩ cell δ k)
  -- every met cell is within one of a heavy cell
  have hcount : deltaCount δ U ≤ (2 + 1) * H.card := by
    refine (ncard_le_of_subset_shifts (H.image fun k => k - 1) 2 ?_).trans
      (Nat.mul_le_mul_left _ Finset.card_image_le)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, hua, hsub⟩ := hth u hu
    obtain ⟨j, hj, hvol⟩ := exists_heavy_cell hδ hℓ hℓδ hua hsub
    refine ⟨⌊u / δ⌋ - 1 + j - 1, Finset.mem_image.2 ⟨⌊u / δ⌋ - 1 + j, ?_, rfl⟩, 2 - j,
      by omega, by push_cast [Nat.cast_sub hj]; ring⟩
    refine Finset.mem_filter.2 ⟨?_, hvol⟩
    rw [hU.mem_toFinset]
    have hpos : (0 : ℝ≥0∞) < volume (U ∩ cell δ (⌊u / δ⌋ - 1 + j)) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hvol
    obtain ⟨z, hzU, hz⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨z, hzU, (mem_cell_iff hδ).1 hz⟩
  -- the heavy cells carry measure
  have hheavy : ENNReal.ofReal (ℓ / 2) * H.card ≤ volume U := by
    calc ENNReal.ofReal (ℓ / 2) * H.card = ∑ _k ∈ H, ENNReal.ofReal (ℓ / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ H, volume (U ∩ cell δ k) := Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2
      _ = volume (⋃ k ∈ H, U ∩ cell δ k) := by
          refine (measure_biUnion_finset ?_ fun k _ => hUm.inter measurableSet_Ico).symm
          intro j _ k _ hjk
          exact ((cell_disjoint hδ hjk).mono inter_subset_right inter_subset_right)
      _ ≤ volume U := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  calc ENNReal.ofReal (ℓ * deltaCount δ U) ≤ ENNReal.ofReal (ℓ * ((2 + 1) * H.card : ℕ)) := by
        gcongr
    _ = 6 * (ENNReal.ofReal (ℓ / 2) * H.card) := by
        rw [show (6 : ℝ≥0∞) * (ENNReal.ofReal (ℓ / 2) * H.card) =
            ENNReal.ofReal (6 * (ℓ / 2 * H.card)) by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]]
        congr 1; push_cast; ring
    _ ≤ 6 * volume U := by gcongr

end Kolmogorov.PointToSet
