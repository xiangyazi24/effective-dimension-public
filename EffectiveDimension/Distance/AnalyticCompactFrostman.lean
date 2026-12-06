/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.BorelDimCompactApproximation
import EffectiveDimension.Distance.FrostmanExistence

/-! Compact subsets of analytic planar sets via planar address coding and
Choquet capacitability. This does not assert finiteness of the Hausdorff
measure at a fixed extraction exponent. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

private def integerShift (z : ℤ × ℤ) : PlanePoint :=
  !₂[(z.1 : ℝ), (z.2 : ℝ)]

private noncomputable def integerTranslate (z : ℤ × ℤ) (x : Quadtree.Address) : PlanePoint :=
  Quadtree.coded x + integerShift z

private theorem continuous_integerTranslate (z : ℤ × ℤ) :
    Continuous (integerTranslate z) :=
  Quadtree.continuous_coded.add continuous_const

private theorem translatedCover : (⋃ z, range (integerTranslate z)) = univ := by
  apply subset_antisymm (subset_univ _)
  intro p _
  let z : ℤ × ℤ := (⌊p 0⌋, ⌊p 1⌋)
  let y := p - integerShift z
  have hy : ∀ i : Fin 2, y i ∈ Icc 0 1 := by
    intro i
    fin_cases i
    · change p 0 - (⌊p 0⌋ : ℤ) ∈ Icc (0 : ℝ) 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (p 0)]⟩
    · change p 1 - (⌊p 1⌋ : ℤ) ∈ Icc (0 : ℝ) 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (p 1)]⟩
  obtain ⟨x, hx⟩ := Quadtree.exists_coded_eq_of_unit_square hy
  refine mem_iUnion.mpr ⟨z, mem_range.mpr ⟨x, ?_⟩⟩
  rw [integerTranslate, hx]
  exact sub_add_cancel _ _

private theorem polishAddressSpace : PolishSpace Quadtree.Address := by
  let f : Quadtree.Address → (ℕ → ℕ) := fun x n => (x n).1
  have hc : Continuous f := by
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology (f := fun x : Fin 4 => x.1)).comp (continuous_apply n)
  have hi : Function.Injective f := by
    intro x y h
    funext n
    exact Fin.ext (congrFun h n)
  exact (hc.isClosedEmbedding hi).polishSpace

private theorem translate_preserves_measure (z : ℤ × ℤ) (d : ℝ) (hd : 0 ≤ d)
    (A : Set Quadtree.Address) :
    Measure.hausdorffMeasure d (integerTranslate z '' A) =
      Measure.hausdorffMeasure d (Quadtree.coded '' A) := by
  have hi : Isometry (fun x : PlanePoint => x + integerShift z) :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have h := hi.hausdorffMeasure_image (Or.inl hd) (Quadtree.coded '' A)
  rwa [image_image] at h

/-- An analytic planar set of positive Hausdorff measure has a compact
subset of positive Hausdorff measure at the same exponent, via the
dyadic-cover Choquet capacity. No finite-measure conclusion is made. -/
theorem exists_compact_hausdorff_pos_of_analytic {E : Set PlanePoint}
    (hE : AnalyticSet E) {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 2)
    (hpos : 0 < Measure.hausdorffMeasure t E) :
    ∃ K : Set PlanePoint, K ⊆ E ∧ IsCompact K ∧
      0 < Measure.hausdorffMeasure t K := by
  let _ : PolishSpace Quadtree.Address := polishAddressSpace
  let P (z : ℤ × ℤ) := integerTranslate z ⁻¹' E
  have hPu : E = ⋃ z, integerTranslate z '' P z := by
    simp_rw [P, image_preimage_eq_inter_range]
    rw [← inter_iUnion, translatedCover, inter_univ]
  have hpos' : ∃ z, 0 < Measure.hausdorffMeasure t (integerTranslate z '' P z) := by
    apply exists_measure_pos_of_not_measure_iUnion_null
    rw [← hPu]
    exact hpos.ne'
  obtain ⟨z, hz⟩ := hpos'
  have hA : AnalyticSet (P z) := hE.preimage (continuous_integerTranslate z)
  let c := Quadtree.radialWordCapacity t
  have hc : IsChoquetCapacity c := Quadtree.radialWordCapacity_isChoquet ht.le ht₂
  have hzero (A : Set Quadtree.Address) :
      c A = 0 ↔ Measure.hausdorffMeasure t (integerTranslate z '' A) = 0 := by
    rw [translate_preserves_measure z t ht.le A]
    exact Quadtree.radialWordCapacity_zero_iff ht ht₂
  have hcp : 0 < c (P z) := pos_iff_ne_zero.mpr (fun h => hz.ne' ((hzero _).mp h))
  rw [hA.cap_eq_iSup_isCompact hc] at hcp
  simp only [lt_iSup_iff, exists_prop] at hcp
  obtain ⟨L, hL, hLP, hLc⟩ := hcp
  exact ⟨integerTranslate z '' L, image_subset_iff.mpr hLP,
    hL.image (continuous_integerTranslate z), pos_iff_ne_zero.mpr
      (fun h => hLc.ne' ((hzero _).mpr h))⟩

/-- A strict Hausdorff dimension threshold of an analytic planar set is
attained strictly by a compact subset. -/
theorem exists_compact_dimH_gt_of_analytic {E : Set PlanePoint}
    (hE : AnalyticSet E) {t : ℝ≥0} (htE : (t : ℝ≥0∞) < dimH E) :
    ∃ K : Set PlanePoint, K ⊆ E ∧ IsCompact K ∧ (t : ℝ≥0∞) < dimH K := by
  obtain ⟨v, htv, hvE⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp htE
  have hv₀ : 0 < (v : ℝ) := by
    exact_mod_cast ENNReal.coe_pos.mp (bot_le.trans_lt htv)
  have hdim : dimH E ≤ 2 := by
    have hmono := dimH_mono (subset_univ E)
    simpa [Real.dimH_univ_eq_finrank, PlanePoint] using hmono
  have hv₂ : (v : ℝ) ≤ 2 := by
    exact_mod_cast (hvE.trans_le hdim).le
  obtain ⟨K, hKE, hK, hKv⟩ :=
    exists_compact_hausdorff_pos_of_analytic hE hv₀ hv₂
      (by rw [hausdorffMeasure_of_lt_dimH hvE]; exact ENNReal.zero_lt_top)
  exact ⟨K, hKE, hK, htv.trans_le (le_dimH_of_hausdorffMeasure_ne_zero hKv.ne')⟩

/-- An analytic planar source of dimension strictly greater than t contains
a compact subset carrying a nonzero finite t-Frostman measure. -/
theorem exists_compact_frostman_of_analytic {E : Set PlanePoint}
    (hE : AnalyticSet E) {t : ℝ≥0} (ht : 0 < t) (htE : (t : ℝ≥0∞) < dimH E) :
    ∃ K : Set PlanePoint, K ⊆ E ∧ IsCompact K ∧ (t : ℝ≥0∞) < dimH K ∧
      FrostmanMeasureExists K t := by
  obtain ⟨K, hKE, hK, hdim⟩ := exists_compact_dimH_gt_of_analytic hE htE
  exact ⟨K, hKE, hK, hdim, frostmanLemma K hK t ht hdim⟩

end Kolmogorov.PointToSet
