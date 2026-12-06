/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.PlaneCells

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: index maps for the Balog–Szemerédi–Gowers step

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. For a
linear form `L` and a set `S ⊆ ℤ` of `δ`-cells of the line, `meetCells` keeps the squares of `P` whose image
under `L` meets a cell of `S`, and `meetIdx` picks such a cell. This is how the one-dimensional pieces given by
Lemma 2.7 are pulled back to the plane:

* the points of `E` that `L` maps into the cells of `S` lie in the squares of `meetCells`;
* the image of a kept square lies within `W = ⌈2w⌉ + 1` cells of its index (`w = |c₁| + |c₂|`);
* two kept squares with the same pair of indices for two independent forms `U, V` differ by at most
  `R = 4(w_U+1)(w_V+1)/|det|` in each coordinate, so the index map `a ↦ (j(a), k(a))` has fibres of size
  `≤ (2R+1)²`;
* the index sums `j(a) + k(a)` lie within `W` of the cells of `(U + V)(E)`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-- The squares of `P` whose image under `L` meets a cell of `S`. -/
noncomputable def meetCells (δ : ℝ) (L : ℝ × ℝ → ℝ) (S : Finset ℤ) (P : Finset (ℤ × ℤ)) :
    Finset (ℤ × ℤ) := by
  classical
  exact P.filter fun a => ∃ k ∈ S, (cellIcc δ k ∩ L '' cell2 δ a).Nonempty

/-- A cell of `S` met by the image of the square `a` (if any). -/
noncomputable def meetIdx (δ : ℝ) (L : ℝ × ℝ → ℝ) (S : Finset ℤ) (a : ℤ × ℤ) : ℤ := by
  classical
  exact if h : ∃ k ∈ S, (cellIcc δ k ∩ L '' cell2 δ a).Nonempty then h.choose else 0

theorem meetCells_subset (δ : ℝ) (L : ℝ × ℝ → ℝ) (S : Finset ℤ) (P : Finset (ℤ × ℤ)) :
    meetCells δ L S P ⊆ P := by
  classical
  unfold meetCells; convert Finset.filter_subset _ P

theorem mem_meetCells {L : ℝ × ℝ → ℝ} {S : Finset ℤ} {P : Finset (ℤ × ℤ)} {a : ℤ × ℤ} :
    a ∈ meetCells δ L S P ↔ a ∈ P ∧ ∃ k ∈ S, (cellIcc δ k ∩ L '' cell2 δ a).Nonempty := by
  classical
  unfold meetCells; convert Finset.mem_filter

theorem meetIdx_spec {L : ℝ × ℝ → ℝ} {S : Finset ℤ} {P : Finset (ℤ × ℤ)} {a : ℤ × ℤ}
    (ha : a ∈ meetCells δ L S P) :
    meetIdx δ L S a ∈ S ∧ (cellIcc δ (meetIdx δ L S a) ∩ L '' cell2 δ a).Nonempty := by
  classical
  have h := (mem_meetCells.1 ha).2
  have e : meetIdx δ L S a = h.choose := by
    unfold meetIdx; rw [dite_eq_left h]
  rw [e]; exact h.choose_spec

/-- The points of the cell set mapped into the cells of `S` lie in the kept squares. -/
theorem preimage_inter_subset_meetCells (L : ℝ × ℝ → ℝ) (S : Finset ℤ) (P : Finset (ℤ × ℤ)) :
    L ⁻¹' cellUnion δ S ∩ cellUnion2 δ P ⊆ cellUnion2 δ (meetCells δ L S P) := by
  rintro z ⟨hzS, hzP⟩
  obtain ⟨a, ha, hza⟩ := mem_cellUnion2.1 hzP
  simp only [mem_preimage, cellUnion, mem_iUnion] at hzS
  obtain ⟨k, hk, hzk⟩ := hzS
  exact mem_cellUnion2.2 ⟨a, mem_meetCells.2 ⟨ha, k, hk, L z, hzk, z, hza, rfl⟩, hza⟩

/-- Rounding: a point within `Rδ` of the cell `j` lies in a cell within `⌈R⌉ + 1` of `j`. -/
theorem floor_mem_Icc_of_abs_sub_le (hδ : 0 < δ) {u R : ℝ} {j : ℤ} (h : |u - j * δ| ≤ R * δ) :
    ⌊u / δ⌋ ∈ Finset.Icc (j - (⌈R⌉ + 1)) (j + (⌈R⌉ + 1)) := by
  rw [abs_le] at h
  have h1 : u / δ ≤ j + R := by rw [div_le_iff₀ hδ]; linarith
  have h2 : j - R ≤ u / δ := by rw [le_div_iff₀ hδ]; linarith
  have hR := Int.le_ceil R
  have f1 := Int.floor_le (u / δ)
  have f2 := Int.lt_floor_add_one (u / δ)
  rw [Finset.mem_Icc]
  constructor
  · have : ((j - (⌈R⌉ + 1) : ℤ) : ℝ) < ⌊u / δ⌋ + 1 := by push_cast; linarith
    exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
  · have : ((⌊u / δ⌋ : ℤ) : ℝ) ≤ j + (⌈R⌉ + 1) := by linarith
    exact_mod_cast this

theorem mem_cellIcc_floor (hδ : 0 < δ) (u : ℝ) : u ∈ cellIcc δ ⌊u / δ⌋ := by
  have h1 := Int.floor_le (u / δ)
  have h2 := Int.lt_floor_add_one (u / δ)
  refine ⟨?_, ?_⟩
  · have := (le_div_iff₀ hδ).1 h1; linarith
  · have := (div_lt_iff₀ hδ).1 h2; linarith

/-- The width of a linear form across one square. -/
def formWidth (c : ℝ × ℝ) : ℝ := |c.1| + |c.2|

theorem formWidth_nonneg (c : ℝ × ℝ) : 0 ≤ formWidth c := by unfold formWidth; positivity

/-- The image of a kept square lies within `⌈2w⌉ + 2` cells of its index. -/
theorem image_cell2_subset (hδ : 0 < δ) (c : ℝ × ℝ) {S : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {a : ℤ × ℤ} (ha : a ∈ meetCells δ (linForm c) S P) :
    linForm c '' cell2 δ a ⊆ cellUnion δ (Finset.Icc (meetIdx δ (linForm c) S a - (⌈2 * formWidth c + 1⌉ + 1))
      (meetIdx δ (linForm c) S a + (⌈2 * formWidth c + 1⌉ + 1))) := by
  obtain ⟨-, ⟨u, hu, z₀, hz₀, rfl⟩⟩ := meetIdx_spec ha
  set j := meetIdx δ (linForm c) S a
  rintro _ ⟨z, hz, rfl⟩
  have h1 := abs_linForm_sub_corner_le hδ.le c hz
  have h2 := abs_linForm_sub_corner_le hδ.le c hz₀
  simp only [cellIcc, mem_Icc] at hu
  have h3 : |linForm c z - j * δ| ≤ (2 * formWidth c + 1) * δ := by
    rw [abs_le] at h1 h2 ⊢
    simp only [formWidth]
    constructor <;> nlinarith [hu.1, hu.2]
  simp only [cellUnion, mem_iUnion]
  exact ⟨_, floor_mem_Icc_of_abs_sub_le hδ h3, mem_cellIcc_floor hδ _⟩

/-- A kept square's corner is within `(w+1)δ` of its index cell. -/
theorem abs_corner_sub_meetIdx_le (hδ : 0 < δ) (c : ℝ × ℝ) {S : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {a : ℤ × ℤ} (ha : a ∈ meetCells δ (linForm c) S P) :
    |linForm c (corner2 δ a) - meetIdx δ (linForm c) S a * δ| ≤ (formWidth c + 1) * δ := by
  obtain ⟨-, ⟨u, hu, z₀, hz₀, rfl⟩⟩ := meetIdx_spec ha
  have h2 := abs_linForm_sub_corner_le hδ.le c hz₀
  simp only [cellIcc, mem_Icc] at hu
  rw [abs_le] at h2 ⊢
  simp only [formWidth]
  constructor <;> nlinarith [hu.1, hu.2]

/-- Boxes of integer points. -/
theorem robustIndex_card_le_of_box {T : Finset (ℤ × ℤ)} (a₀ : ℤ × ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hT : ∀ a ∈ T, |((a.1 - a₀.1 : ℤ) : ℝ)| ≤ R ∧ |((a.2 - a₀.2 : ℤ) : ℝ)| ≤ R) :
    (T.card : ℝ) ≤ (2 * R + 1) ^ 2 := by
  set n := ⌊R⌋
  have hn : (0 : ℤ) ≤ n := Int.floor_nonneg.2 hR
  have hsub : T ⊆ Finset.Icc (a₀.1 - n) (a₀.1 + n) ×ˢ Finset.Icc (a₀.2 - n) (a₀.2 + n) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hT a ha
    have b1 : |a.1 - a₀.1| ≤ n := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
    have b2 : |a.2 - a₀.2| ≤ n := Int.le_floor.2 (by rw [Int.cast_abs]; exact h2)
    rw [abs_le] at b1 b2
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hc
  have e : (a₀.1 + n + 1 - (a₀.1 - n)).toNat = (2 * n + 1).toNat := by congr 1; ring
  have e' : (a₀.2 + n + 1 - (a₀.2 - n)).toNat = (2 * n + 1).toNat := by congr 1; ring
  rw [e, e'] at hc
  have hcast : ((2 * n + 1).toNat : ℝ) = 2 * n + 1 := by
    rw [show ((2 * n + 1).toNat : ℝ) = (((2 * n + 1).toNat : ℤ) : ℝ) by norm_cast,
      Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hnR : (n : ℝ) ≤ R := Int.floor_le R
  calc (T.card : ℝ) ≤ ((2 * n + 1).toNat * (2 * n + 1).toNat : ℕ) := by exact_mod_cast hc
    _ = (2 * n + 1) * (2 * n + 1) := by push_cast; rw [hcast]
    _ ≤ (2 * R + 1) * (2 * R + 1) := by
        have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ 2 * n + 1 := by linarith
        gcongr
    _ = (2 * R + 1) ^ 2 := by ring

/-- Determinant of two forms. -/
def formDet (cU cV : ℝ × ℝ) : ℝ := cU.1 * cV.2 - cU.2 * cV.1

/-- The fibre radius of the index map. -/
noncomputable def fibreRad (cU cV : ℝ × ℝ) : ℝ :=
  4 * (formWidth cU + 1) * (formWidth cV + 1) / |formDet cU cV|

/-- Two squares with the same indices for two independent forms are close. -/
theorem abs_sub_le_fibreRad (hδ : 0 < δ) {cU cV : ℝ × ℝ} (hD : formDet cU cV ≠ 0)
    {S₁ S₂ : Finset ℤ} {P Q : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (haU : a ∈ meetCells δ (linForm cU) S₁ P) (hbU : b ∈ meetCells δ (linForm cU) S₁ P)
    (haV : a ∈ meetCells δ (linForm cV) S₂ Q) (hbV : b ∈ meetCells δ (linForm cV) S₂ Q)
    (hj : meetIdx δ (linForm cU) S₁ a = meetIdx δ (linForm cU) S₁ b)
    (hk : meetIdx δ (linForm cV) S₂ a = meetIdx δ (linForm cV) S₂ b) :
    |((a.1 - b.1 : ℤ) : ℝ)| ≤ fibreRad cU cV ∧ |((a.2 - b.2 : ℤ) : ℝ)| ≤ fibreRad cU cV := by
  have hU1 := abs_corner_sub_meetIdx_le hδ cU haU
  have hU2 := abs_corner_sub_meetIdx_le hδ cU hbU
  have hV1 := abs_corner_sub_meetIdx_le hδ cV haV
  have hV2 := abs_corner_sub_meetIdx_le hδ cV hbV
  rw [hj] at hU1; rw [hk] at hV1
  set d₁ : ℝ := ((a.1 - b.1 : ℤ) : ℝ)
  set d₂ : ℝ := ((a.2 - b.2 : ℤ) : ℝ)
  set wU := formWidth cU
  set wV := formWidth cV
  have eU : |cU.1 * d₁ + cU.2 * d₂| ≤ 2 * (wU + 1) := by
    have : linForm cU (corner2 δ a) - linForm cU (corner2 δ b) = δ * (cU.1 * d₁ + cU.2 * d₂) := by
      simp only [linForm, corner2, d₁, d₂]; push_cast; ring
    have h := abs_sub_le (linForm cU (corner2 δ a)) (meetIdx δ (linForm cU) S₁ b * δ)
      (linForm cU (corner2 δ b))
    rw [abs_sub_comm (meetIdx δ (linForm cU) S₁ b * δ), this, abs_mul, abs_of_pos hδ] at h
    have : δ * |cU.1 * d₁ + cU.2 * d₂| ≤ δ * (2 * (wU + 1)) := by linarith
    exact le_of_mul_le_mul_left this hδ
  have eV : |cV.1 * d₁ + cV.2 * d₂| ≤ 2 * (wV + 1) := by
    have : linForm cV (corner2 δ a) - linForm cV (corner2 δ b) = δ * (cV.1 * d₁ + cV.2 * d₂) := by
      simp only [linForm, corner2, d₁, d₂]; push_cast; ring
    have h := abs_sub_le (linForm cV (corner2 δ a)) (meetIdx δ (linForm cV) S₂ b * δ)
      (linForm cV (corner2 δ b))
    rw [abs_sub_comm (meetIdx δ (linForm cV) S₂ b * δ), this, abs_mul, abs_of_pos hδ] at h
    have : δ * |cV.1 * d₁ + cV.2 * d₂| ≤ δ * (2 * (wV + 1)) := by linarith
    exact le_of_mul_le_mul_left this hδ
  have hDpos : 0 < |formDet cU cV| := abs_pos.2 hD
  have hwU1 : |cU.1| ≤ wU := le_add_of_nonneg_right (abs_nonneg _)
  have hwU2 : |cU.2| ≤ wU := le_add_of_nonneg_left (abs_nonneg _)
  have hwV1 : |cV.1| ≤ wV := le_add_of_nonneg_right (abs_nonneg _)
  have hwV2 : |cV.2| ≤ wV := le_add_of_nonneg_left (abs_nonneg _)
  have hwU : 0 ≤ wU := formWidth_nonneg cU
  have hwV : 0 ≤ wV := formWidth_nonneg cV
  set eu := cU.1 * d₁ + cU.2 * d₂
  set ev := cV.1 * d₁ + cV.2 * d₂
  have k1 : formDet cU cV * d₁ = cV.2 * eu - cU.2 * ev := by simp only [formDet, eu, ev]; ring
  have k2 : formDet cU cV * d₂ = cU.1 * ev - cV.1 * eu := by simp only [formDet, eu, ev]; ring
  have b1 : |formDet cU cV| * |d₁| ≤ 4 * (wU + 1) * (wV + 1) := by
    rw [← abs_mul, k1]
    calc |cV.2 * eu - cU.2 * ev| ≤ |cV.2| * |eu| + |cU.2| * |ev| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ wV * (2 * (wU + 1)) + wU * (2 * (wV + 1)) := by gcongr
      _ ≤ 4 * (wU + 1) * (wV + 1) := by nlinarith
  have b2 : |formDet cU cV| * |d₂| ≤ 4 * (wU + 1) * (wV + 1) := by
    rw [← abs_mul, k2]
    calc |cU.1 * ev - cV.1 * eu| ≤ |cU.1| * |ev| + |cV.1| * |eu| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ wU * (2 * (wV + 1)) + wV * (2 * (wU + 1)) := by gcongr
      _ ≤ 4 * (wU + 1) * (wV + 1) := by nlinarith
  refine ⟨?_, ?_⟩ <;> rw [fibreRad, le_div_iff₀ hDpos] <;> linarith

/-- The pair of indices of a square. -/
noncomputable def pairIdx (δ : ℝ) (cU cV : ℝ × ℝ) (S₁ S₂ : Finset ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  (meetIdx δ (linForm cU) S₁ a, meetIdx δ (linForm cV) S₂ a)

/-- **Fibre bound**: the index map loses at most a factor `(2R+1)²`. -/
theorem card_le_fibre_mul (hδ : 0 < δ) {cU cV : ℝ × ℝ} (hD : formDet cU cV ≠ 0)
    {S₁ S₂ : Finset ℤ} {P Q T : Finset (ℤ × ℤ)} (hTU : T ⊆ meetCells δ (linForm cU) S₁ P)
    (hTV : T ⊆ meetCells δ (linForm cV) S₂ Q) :
    (T.card : ℝ) ≤ (2 * fibreRad cU cV + 1) ^ 2 * (T.image (pairIdx δ cU cV S₁ S₂)).card := by
  classical
  have hR : 0 ≤ fibreRad cU cV := by
    unfold fibreRad; have := formWidth_nonneg cU; have := formWidth_nonneg cV; positivity
  set n := ⌊(2 * fibreRad cU cV + 1) ^ 2⌋₊
  have hfib : ∀ p ∈ T.image (pairIdx δ cU cV S₁ S₂),
      (T.filter fun a => pairIdx δ cU cV S₁ S₂ a = p).card ≤ n := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    refine Nat.le_floor (robustIndex_card_le_of_box b hR fun a ha => ?_)
    obtain ⟨haT, hab⟩ := Finset.mem_filter.1 ha
    simp only [pairIdx, Prod.mk.injEq] at hab
    exact abs_sub_le_fibreRad hδ hD (hTU haT) (hTU hb) (hTV haT) (hTV hb) hab.1 hab.2
  have h := Finset.card_le_mul_card_image T n hfib
  calc (T.card : ℝ) ≤ (n * (T.image (pairIdx δ cU cV S₁ S₂)).card : ℕ) := by exact_mod_cast h
    _ ≤ _ := by push_cast; gcongr; exact Nat.floor_le (by positivity)

/-- **Sum bound**: the index sums lie within `W` cells of the cells of `(U+V)(E)`. -/
theorem sum_mem_thicken (hδ : 0 < δ) {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ} {P Q : Finset (ℤ × ℤ)}
    {a : ℤ × ℤ} (haU : a ∈ meetCells δ (linForm cU) S₁ P) (haV : a ∈ meetCells δ (linForm cV) S₂ Q) :
    ∃ i ∈ deltaCells δ (linForm (cU + cV) '' cell2 δ a),
      meetIdx δ (linForm cU) S₁ a + meetIdx δ (linForm cV) S₂ a ∈
        Finset.Icc (i - (⌈formWidth cU + formWidth cV + 2⌉ + 1))
          (i + (⌈formWidth cU + formWidth cV + 2⌉ + 1)) := by
  have hU := abs_corner_sub_meetIdx_le hδ cU haU
  have hV := abs_corner_sub_meetIdx_le hδ cV haV
  set j := meetIdx δ (linForm cU) S₁ a
  set k := meetIdx δ (linForm cV) S₂ a
  set u := linForm (cU + cV) (corner2 δ a)
  refine ⟨⌊u / δ⌋, ⟨u, ⟨corner2 δ a, corner2_mem hδ.le a, rfl⟩, rfl⟩, ?_⟩
  have hsum : u = linForm cU (corner2 δ a) + linForm cV (corner2 δ a) := by
    simp only [u, linForm, Prod.fst_add, Prod.snd_add]; ring
  have h1 : |u - ((j + k : ℤ) : ℝ) * δ| ≤ (formWidth cU + formWidth cV + 2) * δ := by
    rw [hsum]; push_cast
    rw [abs_le] at hU hV ⊢; constructor <;> nlinarith [hU.1, hU.2, hV.1, hV.2]
  have := floor_mem_Icc_of_abs_sub_le hδ h1
  rw [Finset.mem_Icc] at this ⊢
  constructor <;> linarith [this.1, this.2]

end Kolmogorov.PointToSet
