/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Slabs in the direction cube `[1/2, 1]^n`

For `u : Fin (m+1) → ℝ` with `u i ≠ 0`, the set of directions `v ∈ [1/2,1]^(m+1)` with
`|v · u − c| < ε` has Lebesgue measure at most `(2ε/|u i|) · (1/2)^m`. This is the elementary
replacement for the spherical slab estimate in Marstrand's projection theorem used by
O'Regan–Shmerkin–Wang (arXiv:2511.21656), Theorem 1.1, whose proof only needs directions in
`[1/2,1]^n`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- The direction cube `[1/2,1]^n`. -/
def dirCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi univ fun _ => Icc (1 / 2 : ℝ) 1

theorem measurableSet_dirCube (n : ℕ) : MeasurableSet (dirCube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_dirCube (n : ℕ) : volume (dirCube n) = ENNReal.ofReal (1 / 2) ^ n := by
  rw [dirCube, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- One-dimensional slab: `{a : |a·w + b| < ε}` has measure `2ε/|w|`. -/
theorem volume_slab_one (w b ε : ℝ) (hw : w ≠ 0) :
    volume {a : ℝ | |a * w + b| < ε} = ENNReal.ofReal (2 * ε / |w|) := by
  have hset : {a : ℝ | |a * w + b| < ε} = (w * ·) ⁻¹' ((· + b) ⁻¹' Ioo (-ε) ε) := by
    ext a; simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt, mul_comm]
  rw [hset, Real.volume_preimage_mul_left hw, measure_preimage_add_right, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
  congr 1; field_simp; ring

/-- **Cube slab estimate.** -/
theorem volume_dirCube_slab_le {m : ℕ} (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (hu : u i ≠ 0)
    (c ε : ℝ) :
    volume {v : Fin (m + 1) → ℝ | v ∈ dirCube (m + 1) ∧ |∑ j, v j * u j - c| < ε} ≤
      ENNReal.ofReal (2 * ε / |u i|) * ENNReal.ofReal (1 / 2) ^ m := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  set f : (Fin m → ℝ) → ℝ := fun w => ∑ j, w j * u (i.succAbove j) - c with hf
  set S : Set (ℝ × (Fin m → ℝ)) := {p | p.2 ∈ dirCube m ∧ |p.1 * u i + f p.2| < ε} with hS
  have hfm : Measurable f := by
    simp only [hf]
    exact (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _).sub_const _
  have hSm : MeasurableSet S := by
    refine ((measurableSet_dirCube m).preimage measurable_snd).inter ?_
    exact measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_fst.mul_const _).add (hfm.comp measurable_snd))) measurable_const
  have hsub : {v : Fin (m + 1) → ℝ | v ∈ dirCube (m + 1) ∧ |∑ j, v j * u j - c| < ε} ⊆
      e ⁻¹' S := by
    rintro v ⟨hv, hlt⟩
    refine ⟨fun j _ => hv (i.succAbove j) trivial, ?_⟩
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, hf]
    rw [Fin.sum_univ_succAbove _ i] at hlt
    simpa [Fin.removeNth, add_sub_assoc] using hlt
  refine (measure_mono hsub).trans ?_
  rw [hmp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply_symm hSm]
  calc ∫⁻ w, volume ((fun a => (a, w)) ⁻¹' S)
      ≤ ∫⁻ w, (dirCube m).indicator (fun _ => ENNReal.ofReal (2 * ε / |u i|)) w := by
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ dirCube m
        · rw [indicator_of_mem hw, ← volume_slab_one (u i) (f w) ε hu]
          exact measure_mono fun a ha => ha.2
        · rw [indicator_of_notMem hw]
          have : (fun a => (a, w)) ⁻¹' S = ∅ := by
            ext a; simp [hS, hw]
          simp [this]
    _ = ENNReal.ofReal (2 * ε / |u i|) * ENNReal.ofReal (1 / 2) ^ m := by
        rw [lintegral_indicator_const (measurableSet_dirCube m), volume_dirCube]

end Kolmogorov.PointToSet
