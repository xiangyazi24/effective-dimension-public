/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.DeltaSetEnergy
import EffectiveDimension.Geometry.BourgainProjection

/-!
# Grid cells in the plane and their linear projections

Tools for the repaired Proposition 5.2 of O'Regan–Shmerkin–Wang (arXiv:2511.21656).
A *cell set* is a finite union of closed grid squares `δ(a + [0,1]²)`; its Lebesgue measure is `δ²` times
the number of cells. For a linear form `L(z) = c₁z₁ + c₂z₂` the image `L(E)` of a cell set is compact and
`|c₁|δ`-thick (each square contains a horizontal segment of length `δ`), so its `δ`-cell count is at most
`6|L(E)|/(min(|c₁|,1)δ)` (`deltaCount_mul_le_volume`). The projections `p_t(x,y) = x + ty` are the forms
`(1,t)`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- The closed grid square with index `a`. -/
def cell2 (δ : ℝ) (a : ℤ × ℤ) : Set (ℝ × ℝ) := cellIcc δ a.1 ×ˢ cellIcc δ a.2

/-- The half-open grid square with index `a`. -/
def cellIco2 (δ : ℝ) (a : ℤ × ℤ) : Set (ℝ × ℝ) := cellIco δ a.1 ×ˢ cellIco δ a.2

/-- A cell set: the union of the closed squares with indices in `P`. -/
def cellUnion2 (δ : ℝ) (P : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ a ∈ P, cell2 δ a

/-- The lower left corner of a square. -/
def corner2 (δ : ℝ) (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ) * δ, (a.2 : ℝ) * δ)

/-- The linear form `z ↦ c₁ z₁ + c₂ z₂`. -/
def linForm (c : ℝ × ℝ) (z : ℝ × ℝ) : ℝ := c.1 * z.1 + c.2 * z.2

variable {δ : ℝ}

theorem bourgainProj_eq_linForm (t : ℝ) : bourgainProj t = linForm (1, t) := by
  ext z; simp [bourgainProj, linForm]

theorem continuous_linForm (c : ℝ × ℝ) : Continuous (linForm c) := by
  unfold linForm; fun_prop

theorem corner2_mem (hδ : 0 ≤ δ) (a : ℤ × ℤ) : corner2 δ a ∈ cell2 δ a := by
  simp only [corner2, cell2, cellIcc, mem_prod, mem_Icc]
  refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> nlinarith

theorem mem_cellUnion2 {P : Finset (ℤ × ℤ)} {z : ℝ × ℝ} :
    z ∈ cellUnion2 δ P ↔ ∃ a ∈ P, z ∈ cell2 δ a := by
  simp [cellUnion2]

theorem cellUnion2_mono {P Q : Finset (ℤ × ℤ)} (h : Q ⊆ P) : cellUnion2 δ Q ⊆ cellUnion2 δ P :=
  biUnion_subset_biUnion_left (by exact_mod_cast h)

theorem isCompact_cellUnion2 (δ : ℝ) (P : Finset (ℤ × ℤ)) : IsCompact (cellUnion2 δ P) :=
  P.isCompact_biUnion fun _ _ => isCompact_Icc.prod isCompact_Icc

theorem measurableSet_cellUnion2 (δ : ℝ) (P : Finset (ℤ × ℤ)) : MeasurableSet (cellUnion2 δ P) :=
  (isCompact_cellUnion2 δ P).measurableSet

theorem volume_cell2 (hδ : 0 ≤ δ) (a : ℤ × ℤ) : volume (cell2 δ a) = ENNReal.ofReal (δ ^ 2) := by
  rw [cell2, Measure.volume_eq_prod, Measure.prod_prod, volume_cellIcc, volume_cellIcc,
    ← ENNReal.ofReal_mul hδ, sq]

theorem volume_cellIco2 (hδ : 0 ≤ δ) (a : ℤ × ℤ) : volume (cellIco2 δ a) = ENNReal.ofReal (δ ^ 2) := by
  rw [cellIco2, Measure.volume_eq_prod, Measure.prod_prod, volume_cellIco, volume_cellIco,
    ← ENNReal.ofReal_mul hδ, sq]

theorem cellIco2_subset_cell2 (δ : ℝ) (a : ℤ × ℤ) : cellIco2 δ a ⊆ cell2 δ a :=
  prod_mono (cellIco_subset_cellIcc δ a.1) (cellIco_subset_cellIcc δ a.2)

theorem pairwiseDisjoint_cellIco2 (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) :
    (P : Set (ℤ × ℤ)).PairwiseDisjoint (cellIco2 δ) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  rw [mem_cellIco_iff hδ] at h1 h2 h3 h4
  exact hab (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))

theorem volume_cellUnion2 (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) :
    volume (cellUnion2 δ P) = ENNReal.ofReal (δ ^ 2 * P.card) := by
  apply le_antisymm
  · calc volume (cellUnion2 δ P) ≤ ∑ a ∈ P, volume (cell2 δ a) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (δ ^ 2 * P.card) := by
        simp only [volume_cell2 hδ.le, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
  · calc ENNReal.ofReal (δ ^ 2 * P.card) = ∑ a ∈ P, volume (cellIco2 δ a) := by
          simp only [volume_cellIco2 hδ.le, Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
      _ = volume (⋃ a ∈ P, cellIco2 δ a) :=
          (measure_biUnion_finset (pairwiseDisjoint_cellIco2 hδ P)
            fun a _ => measurableSet_Ico.prod measurableSet_Ico).symm
      _ ≤ volume (cellUnion2 δ P) :=
          measure_mono (iUnion₂_mono fun a _ => cellIco2_subset_cell2 δ a)

/-- The measure of a cell set, as a real number. -/
theorem volume_cellUnion2_toReal (hδ : 0 < δ) (P : Finset (ℤ × ℤ)) :
    (volume (cellUnion2 δ P)).toReal = δ ^ 2 * P.card := by
  rw [volume_cellUnion2 hδ, ENNReal.toReal_ofReal (by positivity)]

/-- A linear form moves by at most `(|c₁| + |c₂|)δ` across a square. -/
theorem abs_linForm_sub_corner_le (hδ : 0 ≤ δ) (c : ℝ × ℝ) {a : ℤ × ℤ} {z : ℝ × ℝ}
    (hz : z ∈ cell2 δ a) :
    |linForm c z - linForm c (corner2 δ a)| ≤ (|c.1| + |c.2|) * δ := by
  simp only [cell2, cellIcc, mem_prod, mem_Icc] at hz
  have h1 : |z.1 - a.1 * δ| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |z.2 - a.2 * δ| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have : linForm c z - linForm c (corner2 δ a) = c.1 * (z.1 - a.1 * δ) + c.2 * (z.2 - a.2 * δ) := by
    simp only [linForm, corner2]; ring
  rw [this]
  calc |c.1 * (z.1 - a.1 * δ) + c.2 * (z.2 - a.2 * δ)|
      ≤ |c.1| * |z.1 - a.1 * δ| + |c.2| * |z.2 - a.2 * δ| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |c.1| * δ + |c.2| * δ := by gcongr
    _ = (|c.1| + |c.2|) * δ := by ring

/-- Images of cell sets under a linear form with `c₁ ≠ 0` are `|c₁|δ`-thick. -/
theorem isThick_linForm_image (hδ : 0 ≤ δ) (c : ℝ × ℝ) (P : Finset (ℤ × ℤ)) :
    IsThick (|c.1| * δ) (linForm c '' cellUnion2 δ P) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ha, hza⟩ := mem_cellUnion2.1 hz
  have hz1 := hza.1
  simp only [cellIcc, mem_Icc] at hz1
  -- the horizontal segment through `z`
  set lo := a.1 * δ
  set hi := (a.1 + 1) * δ
  have hseg : ∀ x ∈ Icc lo hi, linForm c (x, z.2) ∈ linForm c '' cellUnion2 δ P := fun x hx =>
    ⟨(x, z.2), mem_cellUnion2.2 ⟨a, ha, hx, hza.2⟩, rfl⟩
  rcases le_or_gt 0 c.1 with hc | hc
  · refine ⟨linForm c (lo, z.2), ⟨?_, ?_⟩, ?_⟩
    · simp only [linForm]; nlinarith
    · simp only [linForm]; rw [abs_of_nonneg hc]; nlinarith
    · intro w hw
      rcases eq_or_lt_of_le hc with h0 | hpos
      · have : w = linForm c (lo, z.2) := by
          simp only [linForm, ← h0, abs_zero, zero_mul, add_zero] at hw ⊢
          exact le_antisymm hw.2 hw.1
        rw [this]; exact hseg lo ⟨le_rfl, by simp only [lo, hi]; nlinarith⟩
      · set x := lo + (w - linForm c (lo, z.2)) / c.1
        have hx : linForm c (x, z.2) = w := by
          simp only [x, linForm]; field_simp; ring
        rw [← hx]
        refine hseg x ⟨?_, ?_⟩
        · simp only [x]
          have : 0 ≤ (w - linForm c (lo, z.2)) / c.1 := div_nonneg (by linarith [hw.1]) hpos.le
          linarith
        · simp only [x, hi]
          rw [abs_of_pos hpos] at hw
          have : (w - linForm c (lo, z.2)) / c.1 ≤ δ := by
            rw [div_le_iff₀ hpos]; linarith [hw.2]
          linarith
  · refine ⟨linForm c (hi, z.2), ⟨?_, ?_⟩, ?_⟩
    · simp only [linForm]; nlinarith
    · simp only [linForm]; rw [abs_of_neg hc]; nlinarith
    · intro w hw
      set x := hi + (w - linForm c (hi, z.2)) / c.1
      have hc0 : c.1 ≠ 0 := hc.ne
      have hx : linForm c (x, z.2) = w := by
        simp only [x, linForm]; field_simp; ring
      rw [← hx]
      refine hseg x ⟨?_, ?_⟩
      · simp only [x, lo]
        rw [abs_of_neg hc] at hw
        have : -δ ≤ (w - linForm c (hi, z.2)) / c.1 := by
          rw [le_div_iff_of_neg hc]; linarith [hw.2]
        simp only [hi] at this ⊢; linarith
      · simp only [x]
        have : (w - linForm c (hi, z.2)) / c.1 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith [hw.1]) hc.le
        linarith

theorem isCompact_linForm_image (c : ℝ × ℝ) (δ : ℝ) (P : Finset (ℤ × ℤ)) :
    IsCompact (linForm c '' cellUnion2 δ P) :=
  (isCompact_cellUnion2 δ P).image (continuous_linForm c)

/-- The `δ`-cell count of a projected cell set: `min(|c₁|,1) δ N_δ(L(E)) ≤ 6 |L(E)|`. -/
theorem deltaCount_linForm_le (hδ : 0 < δ) (c : ℝ × ℝ) (hc : c.1 ≠ 0) (P : Finset (ℤ × ℤ)) :
    min |c.1| 1 * δ * deltaCount δ (linForm c '' cellUnion2 δ P) ≤
      6 * (volume (linForm c '' cellUnion2 δ P)).toReal := by
  have hK := isCompact_linForm_image c δ P
  have hℓ : 0 < min |c.1| 1 * δ := mul_pos (lt_min (abs_pos.2 hc) one_pos) hδ
  have hth : IsThick (min |c.1| 1 * δ) (linForm c '' cellUnion2 δ P) :=
    (isThick_linForm_image hδ.le c P).mono (by gcongr; exact min_le_left _ _) hℓ.le
  have h := deltaCount_mul_le_volume hδ hℓ (by
      calc min |c.1| 1 * δ ≤ 1 * δ := by gcongr; exact min_le_right _ _
        _ = δ := one_mul δ) hK.measurableSet
    (deltaCells_finite_of_bounded hδ hK.isBounded) hth
  have hfin := (hK.measure_lt_top (μ := volume)).ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) h
  rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

/-- The index of a square for a linear form. -/
noncomputable def formIndex (δ : ℝ) (c : ℝ × ℝ) (a : ℤ × ℤ) : ℤ := ⌊linForm c (corner2 δ a) / δ⌋

theorem formIndex_mem_deltaCells (hδ : 0 ≤ δ) (c : ℝ × ℝ) {P : Finset (ℤ × ℤ)} {a : ℤ × ℤ}
    (ha : a ∈ P) : formIndex δ c a ∈ deltaCells δ (linForm c '' cellUnion2 δ P) :=
  ⟨_, ⟨corner2 δ a, mem_cellUnion2.2 ⟨a, ha, corner2_mem hδ a⟩, rfl⟩, rfl⟩

end Kolmogorov.PointToSet
