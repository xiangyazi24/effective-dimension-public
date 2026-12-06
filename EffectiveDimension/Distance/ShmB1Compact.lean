/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmThmB1
import Mathlib.MeasureTheory.Measure.RegularityCompacts

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Shmerkin, Theorem B.1: compact refinement of a Borel graph
without changing the linear small-tube hypothesis. -/
theorem shm_b1_compact_refinement {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (EuclideanSpace ℝ (Fin d))} {G : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (hG : MeasurableSet G)
    (hνB : ν (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hEm : ENNReal.ofReal (1 - ε / 2) ≤ μ E)
    (hGm : ∀ x ∈ E, ENNReal.ofReal (1 - ε / 2) ≤ ν (Prod.mk x ⁻¹' G)) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin d))) (H : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      IsCompact F ∧ IsCompact H ∧ F ⊆ E ∧ H ⊆ G ∧
      H ⊆ F ×ˢ closedBall 0 1 ∧ ENNReal.ofReal (1 - ε) ≤ μ F ∧
      ∀ x ∈ F, ENNReal.ofReal (1 - ε) ≤ ν (Prod.mk x ⁻¹' H) := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let G' := G ∩ (E ×ˢ B)
  have hG' : MeasurableSet G' := hG.inter (hE.prod measurableSet_closedBall)
  have hG'm : ∀ x ∈ E, ENNReal.ofReal (1 - ε / 2) ≤ ν (Prod.mk x ⁻¹' G') := by
    intro x hx
    have heq : Prod.mk x ⁻¹' G' = (Prod.mk x ⁻¹' G) ∩ B := by
      ext y
      simp [G', hx]
    rw [heq, measure_inter_conull hνB]
    exact hGm x hx
  have ha : ENNReal.ofReal (ε ^ 2 / 8) ≠ 0 := by positivity
  obtain ⟨C, hCG, hC, happrox⟩ := hG'.exists_isCompact_lt_add (measure_ne_top (μ.prod ν) G') ha
  have hCm := hC.isClosed.measurableSet
  let D := G' \ C
  have hD : MeasurableSet D := hG'.diff hCm
  have hsum : (μ.prod ν) G' = (μ.prod ν) C + (μ.prod ν) D := by
    have hu : C ∪ D = G' := by
      ext z
      simp only [D, mem_union, mem_sdiff]
      exact ⟨fun h => h.elim (fun hc => hCG hc) And.left, fun h => by
        by_cases hc : z ∈ C
        · exact Or.inl hc
        · exact Or.inr ⟨h, hc⟩⟩
    rw [← hu, measure_union (Set.disjoint_left.2 (fun _ hz hd => hd.2 hz)) hD]
  have hDm : (μ.prod ν) D ≤ ENNReal.ofReal (ε ^ 2 / 8) := by
    rw [hsum] at happrox
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 happrox.le
  let A := {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (ε / 2) ≤ ν (Prod.mk x ⁻¹' D)}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left hD)
  have hMarkov : ENNReal.ofReal (ε / 2) * μ A ≤ ENNReal.ofReal (ε ^ 2 / 8) := by
    refine le_trans ?_ hDm
    rw [Measure.prod_apply hD]
    exact mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hD) _
  have hAm : μ A ≤ ENNReal.ofReal (ε / 4) := by
    have hM := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hM
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_of_mul_le_mul_left _ (show 0 < ε / 2 by positivity))
    convert hM using 1; ring
  let E' := E \ A
  have hE' : MeasurableSet E' := hE.diff hA
  have hE'm : ENNReal.ofReal (1 - 3 * ε / 4) ≤ μ E' := by
    have hu : E ⊆ E' ∪ A := by
      intro x hx
      by_cases ha : x ∈ A
      · exact Or.inr ha
      · exact Or.inl ⟨hx, ha⟩
    have hh := hEm.trans ((measure_mono hu).trans
      ((measure_union_le _ _).trans (add_le_add_right hAm _)))
    apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := ε / 4))).1
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    rw [show 1 - 3 * ε / 4 + ε / 4 = 1 - ε / 2 by ring]
    exact hh
  obtain ⟨F, hFE, hF, hFapprox⟩ := hE'.exists_isCompact_lt_add (measure_ne_top μ E')
    (show ENNReal.ofReal (ε / 4) ≠ 0 by positivity)
  have hFm : ENNReal.ofReal (1 - ε) ≤ μ F := by
    apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := ε / 4))).1
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    rw [show 1 - ε + ε / 4 = 1 - 3 * ε / 4 by ring]
    exact hE'm.trans hFapprox.le
  let H := C ∩ (F ×ˢ B)
  have hH : IsCompact H := hC.inter_right (hF.isClosed.prod isClosed_closedBall)
  refine ⟨F, H, hF, hH, hFE.trans sdiff_subset, ?_, inter_subset_right, hFm, ?_⟩
  · exact inter_subset_left.trans (hCG.trans inter_subset_left)
  · intro x hx
    have hxE := hFE hx
    have hsec : Prod.mk x ⁻¹' H = Prod.mk x ⁻¹' C := by
      ext y
      constructor
      · exact fun hy => hy.1
      · intro hy
        exact ⟨hy, hx, (hCG hy).2.2⟩
    rw [hsec]
    have hsub : Prod.mk x ⁻¹' G' ⊆ (Prod.mk x ⁻¹' C) ∪ (Prod.mk x ⁻¹' D) := by
      intro y hy
      by_cases hc : (x, y) ∈ C
      · exact Or.inl hc
      · exact Or.inr ⟨hy, hc⟩
    have hbad : ν (Prod.mk x ⁻¹' D) ≤ ENNReal.ofReal (ε / 2) :=
      (not_le.1 hxE.2).le
    have hh := (hG'm x hxE.1).trans ((measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add_right hbad _)))
    apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := ε / 2))).1
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    rw [show 1 - ε + ε / 2 = 1 - ε / 2 by ring]
    exact hh

end Kolmogorov.PointToSet
