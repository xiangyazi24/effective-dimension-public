/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DeltaAdditive
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Collision probability bounds the size of a support

For a probability measure `λ` on `ℝ` concentrated on a bounded set `S`, the `ε`-neighbourhood of
`S` has Lebesgue measure at least `ε / P`, where `P = (λ ⊗ λ){|a − b| < ε}` is the collision
probability at scale `ε`. This is the Cauchy–Schwarz step behind Marstrand's projection theorem
in the form used by O'Regan–Shmerkin–Wang (arXiv:2511.21656), Theorem 2.8.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- The half-open cell `[jε, (j+1)ε)`. -/
def cell (ε : ℝ) (j : ℤ) : Set ℝ := Ico (j * ε) ((j + 1) * ε)

theorem mem_cell_iff {ε : ℝ} (hε : 0 < ε) {a : ℝ} {j : ℤ} :
    a ∈ cell ε j ↔ ⌊a / ε⌋ = j := by
  rw [Int.floor_eq_iff, cell, mem_Ico, le_div_iff₀ hε, div_lt_iff₀ hε]

theorem cell_disjoint {ε : ℝ} (hε : 0 < ε) {j k : ℤ} (hjk : j ≠ k) :
    Disjoint (cell ε j) (cell ε k) := by
  rw [Set.disjoint_left]
  intro a ha hb
  rw [mem_cell_iff hε] at ha hb
  exact hjk (ha.symm.trans hb)

theorem volume_cell (ε : ℝ) (j : ℤ) : volume (cell ε j) = ENNReal.ofReal ε := by
  rw [cell, Real.volume_Ico]; congr 1; ring

theorem cell_subset_cthickening {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} {j : ℤ}
    (hj : j ∈ deltaCells ε S) : cell ε j ⊆ cthickening ε S := by
  obtain ⟨s, hs, rfl⟩ := hj
  intro a ha
  have hsc : s ∈ cell ε ⌊s / ε⌋ := (mem_cell_iff hε).2 rfl
  refine mem_cthickening_of_dist_le a s ε S hs ?_
  rw [Real.dist_eq, abs_le]
  simp only [cell, mem_Ico] at ha hsc
  constructor <;> linarith

/-- **Collision bound.** `ε ≤ |S^{(ε)}| · (λ⊗λ){|a−b| < ε}` for a probability measure
concentrated on a bounded set `S`. -/
theorem ofReal_le_volume_cthickening_mul_collision {lam : Measure ℝ} [IsProbabilityMeasure lam]
    {S : Set ℝ} (hS : Bornology.IsBounded S) (hlamS : lam Sᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε ≤
      volume (cthickening ε S) * (lam.prod lam) {p : ℝ × ℝ | |p.1 - p.2| < ε} := by
  classical
  set J := (deltaCells_finite_of_bounded hε hS).toFinset with hJ
  have hmemJ : ∀ j, j ∈ J ↔ j ∈ deltaCells ε S := fun j => by simp [hJ]
  have hcellm : ∀ j, MeasurableSet (cell ε j) := fun j => measurableSet_Ico
  set P := (lam.prod lam) {p : ℝ × ℝ | |p.1 - p.2| < ε}
  -- mass of the cells
  have hcover : S ⊆ ⋃ j ∈ J, cell ε j := by
    intro s hs
    exact mem_biUnion ((hmemJ _).2 ⟨s, hs, rfl⟩) ((mem_cell_iff hε).2 rfl)
  have hmass : (1 : ℝ≥0∞) ≤ ∑ j ∈ J, lam (cell ε j) := by
    calc (1 : ℝ≥0∞) = lam univ := measure_univ.symm
      _ ≤ lam (⋃ j ∈ J, cell ε j) + lam Sᶜ := by
          refine (measure_mono fun x _ => ?_).trans (measure_union_le _ _)
          by_cases hx : x ∈ S
          · exact Or.inl (hcover hx)
          · exact Or.inr hx
      _ ≤ ∑ j ∈ J, lam (cell ε j) := by rw [hlamS, add_zero]; exact measure_biUnion_finset_le _ _
  -- collision mass of the cells
  have hcoll : ∑ j ∈ J, lam (cell ε j) ^ 2 ≤ P := by
    calc ∑ j ∈ J, lam (cell ε j) ^ 2 = ∑ j ∈ J, (lam.prod lam) (cell ε j ×ˢ cell ε j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Measure.prod_prod, sq]
      _ = (lam.prod lam) (⋃ j ∈ J, cell ε j ×ˢ cell ε j) := by
          rw [measure_biUnion_finset]
          · intro j _ k _ hjk
            exact Set.disjoint_prod.2 (Or.inl (cell_disjoint hε hjk))
          · exact fun j _ => (hcellm j).prod (hcellm j)
      _ ≤ P := by
          refine measure_mono ?_
          intro p hp
          simp only [mem_iUnion, mem_prod] at hp
          obtain ⟨j, _, h1, h2⟩ := hp
          simp only [cell, mem_Ico] at h1 h2
          show |p.1 - p.2| < ε
          rw [abs_lt]; constructor <;> linarith
  -- volume of the cells
  have hvol : (J.card : ℝ≥0∞) * ENNReal.ofReal ε ≤ volume (cthickening ε S) := by
    calc (J.card : ℝ≥0∞) * ENNReal.ofReal ε = ∑ j ∈ J, volume (cell ε j) := by
          simp [volume_cell]
      _ = volume (⋃ j ∈ J, cell ε j) := by
          rw [measure_biUnion_finset]
          · intro j _ k _ hjk; exact cell_disjoint hε hjk
          · exact fun j _ => hcellm j
      _ ≤ volume (cthickening ε S) :=
          measure_mono (iUnion₂_subset fun j hj => cell_subset_cthickening hε ((hmemJ j).1 hj))
  -- Cauchy–Schwarz in real numbers
  have hfin : ∀ j, lam (cell ε j) ≠ ⊤ := fun j => measure_ne_top _ _
  have hreal1 : (1 : ℝ) ≤ ∑ j ∈ J, (lam (cell ε j)).toReal := by
    rw [← ENNReal.toReal_sum fun j _ => hfin j]
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ => hfin j) hmass
    simpa using h
  have hcs := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => (lam (cell ε j)).toReal)
  have hPfin : P ≠ ⊤ := measure_ne_top _ _
  have hcollR : ∑ j ∈ J, (lam (cell ε j)).toReal ^ 2 ≤ P.toReal := by
    have h := ENNReal.toReal_mono hPfin hcoll
    rw [ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top (hfin j)] at h
    simpa [ENNReal.toReal_pow] using h
  have hkey : (1 : ℝ) ≤ J.card * P.toReal := by
    calc (1 : ℝ) ≤ (∑ j ∈ J, (lam (cell ε j)).toReal) ^ 2 := by nlinarith
      _ ≤ J.card * ∑ j ∈ J, (lam (cell ε j)).toReal ^ 2 := hcs
      _ ≤ J.card * P.toReal := by gcongr
  calc ENNReal.ofReal ε ≤ ENNReal.ofReal (J.card * P.toReal * ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith
    _ = (J.card : ℝ≥0∞) * ENNReal.ofReal ε * ENNReal.ofReal P.toReal := by
        rw [mul_comm ((J.card : ℝ) * _) ε, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        ring
    _ ≤ volume (cthickening ε S) * P := by
        gcongr
        exact ENNReal.ofReal_toReal_le

end Kolmogorov.PointToSet
