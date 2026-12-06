/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Euclidean.PointChainGrid

namespace Kolmogorov.PointToSet

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- The canonical signed dyadic cell of a fixed coded word is Borel,
including the half-open boundaries and any unused codes. -/
theorem pinnedGridCode_measurableSet_fiber (r : ℕ) (w : BitString) :
    MeasurableSet {y : PlanePoint |
      rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} := by
  let z (y : PlanePoint) : ℤ × ℤ :=
    (⌊y 0 * (2 : ℝ)^r⌋, ⌊y 1 * (2 : ℝ)^r⌋)
  let decode (ij : ℤ × ℤ) : Fin 2 → ℚ :=
    ![(ij.1 : ℚ) / (2 : ℚ)^r, (ij.2 : ℚ) / (2 : ℚ)^r]
  let S : Set (ℤ × ℤ) := {ij | rationalEuclideanVectorCode 2 (decode ij) = w}
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hfloor : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable' (f := (Int.floor : ℝ → ℤ)) fun (x : ℤ) => by
      simpa only [Int.preimage_floor_singleton] using (measurableSet_Ico (a := (x : ℝ)) (b := (x : ℝ) + 1))
  have hm (i : Fin 2) : Measurable (fun y : PlanePoint => ⌊y i * (2 : ℝ)^r⌋) :=
    hfloor.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.mul_const _)
  have hz : Measurable z := (hm 0).prodMk (hm 1)
  have heq (y : PlanePoint) : decode (z y) = realDyadicGrid y r := by
    funext i
    fin_cases i <;> simp [z, decode, realDyadicGrid, realDyadicFloor]
  have hpre : z ⁻¹' S =
      {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} := by
    ext y
    change (rationalEuclideanVectorCode 2 (decode (z y)) = w) ↔ _
    rw [heq]
    rfl
  rw [← hpre]
  exact hz hS

/-- The canonical grid atoms partition the entire plane, so their
masses sum to the mass of the measure. -/
theorem pinnedGridCode_tsum_fibers (μ : Measure PlanePoint) (r : ℕ) :
    (∑' w : BitString, μ {y : PlanePoint |
      rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w}) = μ univ := by
  let S (w : BitString) := {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w}
  have hU : (⋃ w : BitString, S w) = univ := by
    refine eq_univ_of_forall fun y => ?_
    exact mem_iUnion.mpr ⟨rationalEuclideanVectorCode 2 (realDyadicGrid y r), rfl⟩
  have hD : Pairwise (Disjoint on S) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)
  calc
    _ = μ (⋃ w : BitString, S w) :=
      (measure_iUnion hD (pinnedGridCode_measurableSet_fiber r)).symm
    _ = _ := by rw [hU]

end

end Kolmogorov.PointToSet
