/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ChoquetCapacity
import EffectiveDimension.Distance.OrponenExceptionalDimension

/-! Pass from a capacitable pullback on a compact Polish parameter space
to compact inner approximation of planar Hausdorff dimension. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The null-set comparison of a capacity with physical Hausdorff measure
is sufficient. Equality of values and any closedness of the Borel set are
unnecessary. -/
theorem exists_compact_subset_of_choquet_pullback
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {B : Set PlanePoint} (hB : MeasurableSet B)
    (f : X → PlanePoint) (hf : Continuous f) (hrange : B ⊆ range f)
    (v : ℝ≥0) (hv : (v : ℝ≥0∞) < dimH B)
    (c : Set X → ℝ≥0∞) (hc : IsChoquetCapacity c)
    (hzero : ∀ A : Set X, c A = 0 ↔ Measure.hausdorffMeasure (v : ℝ) (f '' A) = 0) :
    ∃ K : Set PlanePoint, K ⊆ B ∧ IsCompact K ∧ (v : ℝ≥0∞) ≤ dimH K := by
  let S := f ⁻¹' B
  have hS : MeasurableSet S := hf.measurable hB
  have hSimage : f '' S = B := by
    exact image_preimage_eq_inter_range.trans (inter_eq_left.mpr hrange)
  have hpos : 0 < c S := by
    have hH : Measure.hausdorffMeasure (v : ℝ) B = ⊤ := hausdorffMeasure_of_lt_dimH hv
    apply pos_iff_ne_zero.mpr
    intro hz
    have hh := (hzero S).mp hz
    rw [hSimage, hH] at hh
    exact (by simp : (⊤ : ℝ≥0∞) ≠ 0) hh
  rw [hS.analyticSet.cap_eq_iSup_isCompact hc] at hpos
  simp only [lt_iSup_iff, exists_prop] at hpos
  obtain ⟨K, hK, hKs, hk⟩ := hpos
  have hHK : Measure.hausdorffMeasure (v : ℝ) (f '' K) ≠ 0 :=
    fun hh => hk.ne' ((hzero K).mpr hh)
  exact ⟨f '' K, image_subset_iff.mpr hKs, hK.image hf, le_dimH_of_hausdorffMeasure_ne_zero hHK⟩

/-- Countably many compact coding maps are sufficient to handle the unbounded
plane. Dimension comparison is needed only on the pullbacks. -/
theorem borelDimCompactApproximation_of_choquet_cover
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X]
    {J : Type*} [Countable J]
    (f : J → X → PlanePoint) (hf : ∀ n, Continuous (f n))
    (hcover : (⋃ n, range (f n)) = univ)
    (hcap : ∀ n (v : ℝ≥0), 0 < v → (v : ℝ≥0∞) < dimH (univ : Set PlanePoint) →
      ∃ c : Set X → ℝ≥0∞, IsChoquetCapacity c ∧
        (∀ A : Set X, c A = 0 ↔ Measure.hausdorffMeasure (v : ℝ) (f n '' A) = 0)) :
    BorelDimCompactApproximation := by
  intro B hB u hu
  obtain ⟨v, huv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hu
  have hvpos : 0 < v := ENNReal.coe_pos.mp (bot_le.trans_lt huv)
  let S (n : J) := B ∩ range (f n)
  have hS : ∀ n, MeasurableSet (S n) := by
    intro n
    exact hB.inter (isCompact_range (hf n)).isClosed.measurableSet
  have hBsplit : B = ⋃ n, S n := by
    change B = ⋃ n, B ∩ range (f n)
    rw [← inter_iUnion, hcover, inter_univ]
  rw [hBsplit, dimH_iUnion, lt_iSup_iff] at hv
  obtain ⟨n, hvn⟩ := hv
  obtain ⟨c, hc, hz⟩ := hcap n v hvpos (hvn.trans_le (dimH_mono (subset_univ _)))
  obtain ⟨K, hKS, hK, hKv⟩ := exists_compact_subset_of_choquet_pullback
    (hS n) (f n) (hf n) inter_subset_right v hvn c hc hz
  exact ⟨K, hKS.trans inter_subset_left, hK, huv.trans_le hKv⟩

end Kolmogorov.PointToSet

