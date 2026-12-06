/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ChoquetHausdorffComparison
import EffectiveDimension.Distance.QuadtreeHausdorffNull

/-! Compact inner approximation of planar Hausdorff dimension, by
Choquet capacitability and quadtree addresses. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

private def squareShift (z : ℤ × ℤ) : PlanePoint :=
  !₂[(z.1 : ℝ), (z.2 : ℝ)]

private noncomputable def translatedCoded (z : ℤ × ℤ) (x : Quadtree.Address) : PlanePoint :=
  Quadtree.coded x + squareShift z

private theorem translate_preserves_hausdorff (z : ℤ × ℤ) (d : ℝ) (hd : 0 ≤ d)
    (A : Set Quadtree.Address) :
    Measure.hausdorffMeasure d (translatedCoded z '' A) =
      Measure.hausdorffMeasure d (Quadtree.coded '' A) := by
  have hi : Isometry (fun x : PlanePoint => x + squareShift z) :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have h := hi.hausdorffMeasure_image (Or.inl hd) (Quadtree.coded '' A)
  rwa [image_image] at h

private theorem iUnion_range_translatedCoded : (⋃ z, range (translatedCoded z)) = univ := by
  apply subset_antisymm (subset_univ _)
  intro p _
  let z : ℤ × ℤ := (⌊p 0⌋, ⌊p 1⌋)
  let y := p - squareShift z
  have hy : ∀ i : Fin 2, y i ∈ Icc 0 1 := by
    intro i
    fin_cases i
    · change p 0 - (⌊p 0⌋ : ℤ) ∈ Icc (0 : ℝ) 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (p 0)]⟩
    · change p 1 - (⌊p 1⌋ : ℤ) ∈ Icc (0 : ℝ) 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (p 1)]⟩
  obtain ⟨x, hx⟩ := Quadtree.exists_coded_eq_of_unit_square hy
  refine mem_iUnion.mpr ⟨z, mem_range.mpr ⟨x, ?_⟩⟩
  rw [translatedCoded, hx]
  exact sub_add_cancel _ _

private theorem polishAddress : PolishSpace Quadtree.Address := by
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

theorem borelDimCompactApproximation : BorelDimCompactApproximation := by
  let _ : PolishSpace Quadtree.Address := polishAddress
  refine borelDimCompactApproximation_of_choquet_cover translatedCoded
    (fun z => Quadtree.continuous_coded.add continuous_const) iUnion_range_translatedCoded ?_
  intro z v hv hdim
  have hv₀ : 0 < (v : ℝ) := by exact_mod_cast hv
  have hdim' : (v : ℝ≥0∞) < 2 := by
    simpa [Real.dimH_univ_eq_finrank, PlanePoint] using hdim
  have hv₂ : (v : ℝ) ≤ 2 := by exact_mod_cast hdim'.le
  refine ⟨Quadtree.radialWordCapacity (v : ℝ),
    Quadtree.radialWordCapacity_isChoquet hv₀.le hv₂, fun A => ?_⟩
  rw [translate_preserves_hausdorff z (v : ℝ) hv₀.le A]
  exact Quadtree.radialWordCapacity_zero_iff hv₀ hv₂

end Kolmogorov.PointToSet

