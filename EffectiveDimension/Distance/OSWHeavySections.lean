/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripWeights

/-! # Borel selection of heavy pin–target sections -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace Y]

/-- Retain whole target sections whose mass reaches the threshold. -/
def heavyStripSection (ν : Measure Y) (E : Set (X × Y)) (h : ℝ≥0∞) :
    Set (X × Y) :=
  E ∩ Prod.fst ⁻¹' {x | h ≤ stripSectionWeight ν E x}

/-- The heavy part of a measurable strip is measurable. -/
theorem measurableSet_heavyStripSection [MeasurableSpace X] (ν : Measure Y) [SFinite ν]
    {E : Set (X × Y)} (hE : MeasurableSet E) (h : ℝ≥0∞) :
    MeasurableSet (heavyStripSection ν E h) :=
  hE.inter (measurable_fst (measurableSet_le measurable_const
    (measurable_stripSectionWeight ν hE)))

/-- The heavy part of a strip is contained in the strip. -/
theorem heavyStripSection_subset (ν : Measure Y) (E : Set (X × Y)) (h : ℝ≥0∞) :
    heavyStripSection ν E h ⊆ E := inter_subset_left

/-- Sections genuinely kept by the heavy filter retain their entire
mass. The rest are empty. -/
theorem stripSectionWeight_heavyStripSection (ν : Measure Y)
    (E : Set (X × Y)) (h : ℝ≥0∞) (x : X) :
    stripSectionWeight ν (heavyStripSection ν E h) x =
      if h ≤ stripSectionWeight ν E x then stripSectionWeight ν E x else 0 := by
  by_cases hx : h ≤ stripSectionWeight ν E x
  · rw [ite_eq_left hx]
    unfold stripSectionWeight
    congr 1
    ext y
    change ((x,y) ∈ E ∧ h ≤ stripSectionWeight ν E x) ↔ (x,y) ∈ E
    simp [hx]
  · rw [ite_eq_right hx]
    unfold stripSectionWeight
    have hz : Prod.mk x ⁻¹' heavyStripSection ν E h = ∅ := by
      ext y
      change ((x,y) ∈ E ∧ h ≤ stripSectionWeight ν E x) ↔ False
      simp [hx]
    rw [hz, measure_empty]

/-- Every pin section of the heavy part has weight zero or at least the heaviness threshold. -/
theorem stripSectionWeight_heavy_zero_or_ge (ν : Measure Y)
    (E : Set (X × Y)) (h : ℝ≥0∞) (x : X) :
    stripSectionWeight ν (heavyStripSection ν E h) x = 0 ∨
      h ≤ stripSectionWeight ν (heavyStripSection ν E h) x := by
  rw [stripSectionWeight_heavyStripSection]
  split
  · exact Or.inr ‹_›
  · exact Or.inl rfl

/-- Removing the heavy parts of any family of strips leaves every original
strip with target-section mass strictly below the positive threshold.
There is no disjointification or measurable selection of directions. -/
theorem stripSectionWeight_lt_after_remove_heavy
    {ι : Type*} (ν : Measure Y) (E : ι → Set (X × Y)) {h : ℝ≥0∞}
    (hh : 0 < h) (G : Set (X × Y)) (i : ι) (x : X) :
    stripSectionWeight ν ((G \ ⋃ j, heavyStripSection ν (E j) h) ∩ E i) x < h := by
  by_cases hx : h ≤ stripSectionWeight ν (E i) x
  · have hz : Prod.mk x ⁻¹' ((G \ ⋃ j, heavyStripSection ν (E j) h) ∩ E i) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hE : (x,y) ∈ E i := hy.2
      have hHeavy : (x,y) ∈ heavyStripSection ν (E i) h := ⟨hE,hx⟩
      exact hy.1.2 (Set.mem_iUnion.mpr ⟨i,hHeavy⟩)
    unfold stripSectionWeight
    rw [hz,measure_empty]
    exact hh
  · apply lt_of_le_of_lt (measure_mono ?_) (lt_of_not_ge hx)
    exact fun _ hy => hy.2

end Kolmogorov.PointToSet
