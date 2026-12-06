/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionBSG
import EffectiveDimension.Geometry.BourgainProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: Lemma 5.1 on cell sets

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. In the
coordinates `Ψ = (U, V)` of two independent linear forms, a set of squares `Gs` whose indices lie in
`A' × B'` maps into `A'' × B''`, where `A'' = A' + [-W, W]` and `B'' = B' + [-W, W]` are thickened index sets.
Lemma 5.1 (`volume_mul_le_bourgainProj`) applied to `Ψ(E_{Gs}) ⊆ A'' × B''` then gives, with
`|Ψ(E_{Gs})| = |det Ψ| δ² |Gs|` and the cell bounds `|A'' - A''| ≲ δ |A' - A'|`, `|B'' - A''| ≲ δ |B' - A'|`,

`|det Ψ| δ² |Gs| · |A + x A| ≲ δ² |A' - A'| |B' - A'| · |(U + x V)(E_{Gs})|`, `A = ⋃_{k ∈ A'} [kδ, (k+1)δ]`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-- The linear map `z ↦ (linForm cU z, linForm cV z)`. -/
noncomputable def psiL (cU cV : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![cU.1, cU.2; cV.1, cV.2]

theorem psiL_apply (cU cV z : ℝ × ℝ) : psiL cU cV z = (linForm cU z, linForm cV z) := by
  simp [psiL, linForm]

theorem det_psiL (cU cV : ℝ × ℝ) : LinearMap.det (psiL cU cV) = formDet cU cV := by
  rw [psiL, LinearMap.det_toLin, Matrix.det_fin_two_of, formDet]

instance isAddHaarMeasure_volume_prod : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

theorem volume_psiL_image (hδ : 0 < δ) (cU cV : ℝ × ℝ) (G : Finset (ℤ × ℤ)) :
    volume (psiL cU cV '' cellUnion2 δ G) = ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * G.card)) := by
  rw [Measure.addHaar_image_linearMap, det_psiL, volume_cellUnion2 hδ,
    ← ENNReal.ofReal_mul (abs_nonneg _)]

theorem bourgainProj_psiL (cU cV : ℝ × ℝ) (x : ℝ) (z : ℝ × ℝ) :
    bourgainProj x (psiL cU cV z) = linForm (cU + x • cV) z := by
  simp only [psiL_apply, bourgainProj, linForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem cellUnion_mono' {X Y : Finset ℤ} (h : X ⊆ Y) : cellUnion δ X ⊆ cellUnion δ Y :=
  biUnion_subset_biUnion_left fun _ hk => h hk

/-- Differences of cell unions are covered by the cells of the index differences and their shifts. -/
theorem cellUnion_sub_subset (X Y : Finset ℤ) :
    cellUnion δ X - cellUnion δ Y ⊆ cellUnion δ ((X - Y) ∪ (X - Y).image (· - 1)) := by
  classical
  rintro _ ⟨u, hu, v, hv, rfl⟩
  simp only [cellUnion, mem_iUnion] at hu hv
  obtain ⟨j, hj, hu⟩ := hu
  obtain ⟨k, hk, hv⟩ := hv
  simp only [cellIcc, mem_Icc] at hu hv
  have hjk : j - k ∈ X - Y := Finset.sub_mem_sub hj hk
  simp only [cellUnion, mem_iUnion]
  by_cases h : ((j - k : ℤ) : ℝ) * δ ≤ u - v
  · refine ⟨j - k, Finset.mem_union_left _ hjk, ?_⟩
    simp only [cellIcc, mem_Icc]; push_cast at h ⊢; constructor <;> nlinarith
  · push Not at h
    refine ⟨j - k - 1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hjk, rfl⟩), ?_⟩
    simp only [cellIcc, mem_Icc]; push_cast at h ⊢; constructor <;> nlinarith

theorem volume_cellUnion_sub_le (hδ : 0 < δ) (X Y : Finset ℤ) :
    volume (cellUnion δ X - cellUnion δ Y) ≤ ENNReal.ofReal (2 * δ * (X - Y).card) := by
  classical
  refine (measure_mono (cellUnion_sub_subset X Y)).trans ?_
  rw [volume_cellUnion hδ]
  apply ENNReal.ofReal_le_ofReal
  have h1 := Finset.card_union_le (X - Y) ((X - Y).image (· - 1))
  have h2 : ((X - Y).image (· - 1 : ℤ → ℤ)).card ≤ (X - Y).card := Finset.card_image_le
  have : (((X - Y) ∪ (X - Y).image (· - 1)).card : ℝ) ≤ 2 * (X - Y).card := by
    exact_mod_cast h1.trans (by omega)
  nlinarith

/-- The cell width of a form. -/
noncomputable def cellWidth (c : ℝ × ℝ) : ℤ := ⌈2 * formWidth c + 1⌉ + 1

theorem cellWidth_nonneg (c : ℝ × ℝ) : 0 ≤ cellWidth c := by
  unfold cellWidth
  have := Int.ceil_nonneg (by have := formWidth_nonneg c; linarith : (0 : ℝ) ≤ 2 * formWidth c + 1)
  omega

theorem image_cell2_subset_thick (hδ : 0 < δ) (c : ℝ × ℝ) {S : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {A' : Finset ℤ} {a : ℤ × ℤ} (ha : a ∈ meetCells δ (linForm c) S P)
    (hA : meetIdx δ (linForm c) S a ∈ A') :
    linForm c '' cell2 δ a ⊆ cellUnion δ (A' + Finset.Icc (-cellWidth c) (cellWidth c)) := by
  refine (image_cell2_subset hδ c ha).trans (cellUnion_mono' ?_)
  intro i hi
  rw [Finset.mem_Icc] at hi
  have : i = meetIdx δ (linForm c) S a + (i - meetIdx δ (linForm c) S a) := by ring
  rw [this]
  refine Finset.add_mem_add hA (Finset.mem_Icc.2 ⟨?_, ?_⟩) <;> simp only [cellWidth] <;> omega

/-- **Lemma 5.1 on cell sets.** -/
theorem volume_mul_le_cells (hδ : 0 < δ) {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ}
    {P Q Gs : Finset (ℤ × ℤ)} {A' B' : Finset ℤ}
    (hGU : Gs ⊆ meetCells δ (linForm cU) S₁ P) (hGV : Gs ⊆ meetCells δ (linForm cV) S₂ Q)
    (hA : ∀ a ∈ Gs, meetIdx δ (linForm cU) S₁ a ∈ A')
    (hB : ∀ a ∈ Gs, meetIdx δ (linForm cV) S₂ a ∈ B') (x : ℝ) :
    ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
        volume (cellUnion δ A' + x • cellUnion δ A') ≤
      ENNReal.ofReal (2 * δ * ((A' - A').card *
          ((Finset.Icc (-cellWidth cU) (cellWidth cU)).card ^ 2 : ℕ))) *
        ENNReal.ofReal (2 * δ * ((B' - A').card * ((Finset.Icc (-cellWidth cV) (cellWidth cV)).card *
          (Finset.Icc (-cellWidth cU) (cellWidth cU)).card : ℕ))) *
        volume (linForm (cU + x • cV) '' cellUnion2 δ Gs) := by
  classical
  set IU := Finset.Icc (-cellWidth cU) (cellWidth cU)
  set IV := Finset.Icc (-cellWidth cV) (cellWidth cV)
  set A₂ := A' + IU
  set B₂ := B' + IV
  have hG : IsCompact (psiL cU cV '' cellUnion2 δ Gs) :=
    (isCompact_cellUnion2 δ Gs).image (LinearMap.continuous_of_finiteDimensional _)
  have hGAB : psiL cU cV '' cellUnion2 δ Gs ⊆ cellUnion δ A₂ ×ˢ cellUnion δ B₂ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hza⟩ := mem_cellUnion2.1 hz
    rw [psiL_apply]
    exact ⟨image_cell2_subset_thick hδ cU (hGU ha) (hA a ha) ⟨z, hza, rfl⟩,
      image_cell2_subset_thick hδ cV (hGV ha) (hB a ha) ⟨z, hza, rfl⟩⟩
  have h51 := volume_mul_le_bourgainProj x (isCompact_cellUnion δ A₂) (isCompact_cellUnion δ B₂) hG hGAB
  rw [volume_psiL_image hδ, image_image] at h51
  simp only [bourgainProj_psiL] at h51
  have hsub : cellUnion δ A' ⊆ cellUnion δ A₂ := cellUnion_mono' fun k hk => by
    have : k = k + 0 := by ring
    have h0 := cellWidth_nonneg cU
    rw [this]; exact Finset.add_mem_add hk (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hmono : volume (cellUnion δ A' + x • cellUnion δ A') ≤
      volume (cellUnion δ A₂ + x • cellUnion δ A₂) :=
    measure_mono (add_subset_add hsub (smul_set_mono hsub))
  have hAA : volume (cellUnion δ A₂ - cellUnion δ A₂) ≤
      ENNReal.ofReal (2 * δ * ((A' - A').card * (IU.card ^ 2 : ℕ))) := by
    refine (volume_cellUnion_sub_le hδ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : A₂ - A₂ = (A' - A') + (IU - IU) := add_sub_add_comm _ _ _ _
    have h1 : (A₂ - A₂).card ≤ (A' - A').card * (IU.card ^ 2) := by
      rw [e]; refine Finset.card_add_le.trans (Nat.mul_le_mul_left _ ?_)
      rw [sq]; exact Finset.card_sub_le
    have : ((A₂ - A₂).card : ℝ) ≤ (A' - A').card * (IU.card ^ 2 : ℕ) := by exact_mod_cast h1
    nlinarith
  have hBA : volume (cellUnion δ B₂ - cellUnion δ A₂) ≤
      ENNReal.ofReal (2 * δ * ((B' - A').card * (IV.card * IU.card : ℕ))) := by
    refine (volume_cellUnion_sub_le hδ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : B₂ - A₂ = (B' - A') + (IV - IU) := add_sub_add_comm _ _ _ _
    have h1 : (B₂ - A₂).card ≤ (B' - A').card * (IV.card * IU.card) := by
      rw [e]; exact Finset.card_add_le.trans (Nat.mul_le_mul_left _ Finset.card_sub_le)
    have : ((B₂ - A₂).card : ℝ) ≤ (B' - A').card * (IV.card * IU.card : ℕ) := by exact_mod_cast h1
    nlinarith
  calc ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
        volume (cellUnion δ A' + x • cellUnion δ A')
      ≤ ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
        volume (cellUnion δ A₂ + x • cellUnion δ A₂) := by gcongr
    _ ≤ volume (cellUnion δ A₂ - cellUnion δ A₂) * volume (cellUnion δ B₂ - cellUnion δ A₂) *
        volume (linForm (cU + x • cV) '' cellUnion2 δ Gs) := h51
    _ ≤ _ := by gcongr

theorem linForm_neg_mem {c : ℝ × ℝ} {B : Finset ℤ} {z : ℝ × ℝ} (h : linForm c z ∈ cellUnion δ B) :
    linForm (-c) z ∈ cellUnion δ (B.image fun k => -k - 1) := by
  classical
  simp only [cellUnion, mem_iUnion] at h ⊢
  obtain ⟨k, hk, hz⟩ := h
  refine ⟨-k - 1, Finset.mem_image.2 ⟨k, hk, rfl⟩, ?_⟩
  simp only [cellIcc, mem_Icc, linForm, Prod.fst_neg, Prod.snd_neg] at hz ⊢
  push_cast
  constructor <;> nlinarith

/-- **Lemma 5.1 on cell sets, reflected**: the direction `U - xV`, with `|B'' + A''|` in place of
`|B'' - A''|`. -/
theorem volume_mul_le_cells_neg (hδ : 0 < δ) {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ}
    {P Q Gs : Finset (ℤ × ℤ)} {A' B' : Finset ℤ}
    (hGU : Gs ⊆ meetCells δ (linForm cU) S₁ P) (hGV : Gs ⊆ meetCells δ (linForm cV) S₂ Q)
    (hA : ∀ a ∈ Gs, meetIdx δ (linForm cU) S₁ a ∈ A')
    (hB : ∀ a ∈ Gs, meetIdx δ (linForm cV) S₂ a ∈ B') (x : ℝ) :
    ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
        volume (cellUnion δ A' + x • cellUnion δ A') ≤
      ENNReal.ofReal (2 * δ * ((A' - A').card *
          ((Finset.Icc (-cellWidth cU) (cellWidth cU)).card ^ 2 : ℕ))) *
        ENNReal.ofReal (2 * δ * ((A' + B').card * ((Finset.Icc (-cellWidth cU) (cellWidth cU)).card *
          (Finset.Icc (-cellWidth cV) (cellWidth cV)).card : ℕ))) *
        volume (linForm (cU - x • cV) '' cellUnion2 δ Gs) := by
  classical
  set IU := Finset.Icc (-cellWidth cU) (cellWidth cU)
  set IV := Finset.Icc (-cellWidth cV) (cellWidth cV)
  set A₂ := A' + IU
  set B₂ := B' + IV
  set B₃ := B₂.image fun k => -k - 1
  have hG : IsCompact (psiL cU (-cV) '' cellUnion2 δ Gs) :=
    (isCompact_cellUnion2 δ Gs).image (LinearMap.continuous_of_finiteDimensional _)
  have hGAB : psiL cU (-cV) '' cellUnion2 δ Gs ⊆ cellUnion δ A₂ ×ˢ cellUnion δ B₃ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hza⟩ := mem_cellUnion2.1 hz
    rw [psiL_apply]
    exact ⟨image_cell2_subset_thick hδ cU (hGU ha) (hA a ha) ⟨z, hza, rfl⟩,
      linForm_neg_mem (image_cell2_subset_thick hδ cV (hGV ha) (hB a ha) ⟨z, hza, rfl⟩)⟩
  have h51 := volume_mul_le_bourgainProj x (isCompact_cellUnion δ A₂) (isCompact_cellUnion δ B₃) hG hGAB
  rw [volume_psiL_image hδ, image_image] at h51
  simp only [bourgainProj_psiL] at h51
  have hdet : |formDet cU (-cV)| = |formDet cU cV| := by
    rw [← abs_neg]; congr 1; simp only [formDet, Prod.fst_neg, Prod.snd_neg]; ring
  have hlin : cU + x • -cV = cU - x • cV := by rw [smul_neg, ← sub_eq_add_neg]
  rw [hdet, hlin] at h51
  have h0 := cellWidth_nonneg cU
  have hsub : cellUnion δ A' ⊆ cellUnion δ A₂ := cellUnion_mono' fun k hk => by
    have : k = k + 0 := by ring
    rw [this]; exact Finset.add_mem_add hk (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hmono : volume (cellUnion δ A' + x • cellUnion δ A') ≤
      volume (cellUnion δ A₂ + x • cellUnion δ A₂) :=
    measure_mono (add_subset_add hsub (smul_set_mono hsub))
  have hAA : volume (cellUnion δ A₂ - cellUnion δ A₂) ≤
      ENNReal.ofReal (2 * δ * ((A' - A').card * (IU.card ^ 2 : ℕ))) := by
    refine (volume_cellUnion_sub_le hδ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : A₂ - A₂ = (A' - A') + (IU - IU) := add_sub_add_comm _ _ _ _
    have h1 : (A₂ - A₂).card ≤ (A' - A').card * (IU.card ^ 2) := by
      rw [e]; refine Finset.card_add_le.trans (Nat.mul_le_mul_left _ ?_)
      rw [sq]; exact Finset.card_sub_le
    have : ((A₂ - A₂).card : ℝ) ≤ (A' - A').card * (IU.card ^ 2 : ℕ) := by exact_mod_cast h1
    nlinarith
  have hBA : volume (cellUnion δ B₃ - cellUnion δ A₂) ≤
      ENNReal.ofReal (2 * δ * ((A' + B').card * (IU.card * IV.card : ℕ))) := by
    refine (volume_cellUnion_sub_le hδ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : B₃ - A₂ ⊆ (A₂ + B₂).image fun s => -s - 1 := by
      intro y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.1 hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_image.2 ⟨v + k, Finset.add_mem_add hv hk, by ring⟩
    have e : A₂ + B₂ = (A' + B') + (IU + IV) := add_add_add_comm _ _ _ _
    have h1 : (B₃ - A₂).card ≤ (A' + B').card * (IU.card * IV.card) := by
      refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
      rw [e]; exact Finset.card_add_le.trans (Nat.mul_le_mul_left _ Finset.card_add_le)
    have : ((B₃ - A₂).card : ℝ) ≤ (A' + B').card * (IU.card * IV.card : ℕ) := by exact_mod_cast h1
    nlinarith
  calc ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
        volume (cellUnion δ A' + x • cellUnion δ A')
      ≤ ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
        volume (cellUnion δ A₂ + x • cellUnion δ A₂) := by gcongr
    _ ≤ volume (cellUnion δ A₂ - cellUnion δ A₂) * volume (cellUnion δ B₃ - cellUnion δ A₂) *
        volume (linForm (cU - x • cV) '' cellUnion2 δ Gs) := h51
    _ ≤ _ := by gcongr

end Kolmogorov.PointToSet
