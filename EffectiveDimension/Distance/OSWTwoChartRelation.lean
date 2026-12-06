/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWPinLineTubeChart

/-! Combining two chart restrictions to obtain one geometric thin-tube relation. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- A uniform residual-tube estimate in the coordinate order `i,j`,
on the actual section of a relation. -/
def oswChartRelationBound (ν : Measure PlanePoint) (S : Set (PlanePoint × PlanePoint))
    (i j : Fin 2) (W : ℝ → ℝ≥0∞) : Prop :=
  ∀ x : PlanePoint, ∀ a w : ℝ, |a| ≤ 1 → 0 < w →
    ν ((Prod.mk x ⁻¹' S) ∩
      (fun y : PlanePoint => (y.ofLp i,y.ofLp j)) ⁻¹'
        oswThroughPinTube (x.ofLp i,x.ofLp j) a w) ≤ W w

/-- Intersect the two survivors: the loss from the original relation is
at most the sum of the two chart losses. The larger direction coordinate
selects which of the two available chart estimates to use, and does not
select a new restricted relation. -/
theorem exists_twoChartThinTubeRelation
    (μ ν : Measure PlanePoint) (E A B : Set (PlanePoint × PlanePoint))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAE : A ⊆ E) (_hBE : B ⊆ E)
    (lossA lossB : ℝ≥0∞)
    (hLossA : (μ.prod ν) (E \ A) ≤ lossA)
    (hLossB : (μ.prod ν) (E \ B) ≤ lossB)
    (WA WB : ℝ → ℝ≥0∞)
    (hHA : oswChartRelationBound ν A 0 1 WA)
    (hVB : oswChartRelationBound ν B 1 0 WB) :
    ∃ S : Set (PlanePoint × PlanePoint), MeasurableSet S ∧ S ⊆ E ∧
      (μ.prod ν) (E \ S) ≤ lossA + lossB ∧
      (μ.prod ν) E ≤ (μ.prod ν) S + (lossA + lossB) ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν ((Prod.mk x ⁻¹' S) ∩ pinLineTube x e r) ≤ max (WA (2*r)) (WB (2*r)) := by
  have hLoss : (μ.prod ν) (E \ (A ∩ B)) ≤ lossA + lossB := by
    have he : E \ (A ∩ B) ⊆ (E \ A) ∪ (E \ B) := by
      intro z hz
      by_cases ha : z ∈ A
      · exact Or.inr ⟨hz.1, fun hb => hz.2 ⟨ha,hb⟩⟩
      · exact Or.inl ⟨hz.1, ha⟩
    exact (measure_mono he).trans ((measure_union_le _ _).trans (add_le_add hLossA hLossB))
  refine ⟨A ∩ B, hA.inter hB, fun _ hz => hAE hz.1, hLoss, ?_, ?_⟩
  · have he : E ⊆ (A ∩ B) ∪ (E \ (A ∩ B)) := by
      intro z hz
      by_cases h : z ∈ A ∩ B
      · exact Or.inl h
      · exact Or.inr ⟨hz,h⟩
    exact (measure_mono he).trans ((measure_union_le _ _).trans (add_le_add le_rfl hLoss))
  · intro x e he r hr
    obtain ⟨a,ha,h | h⟩ := pinLineTube_two_chart_cover x e he
    · have hsub :
          (Prod.mk x ⁻¹' (A ∩ B)) ∩ pinLineTube x e r ⊆
            (Prod.mk x ⁻¹' A) ∩
              (fun y : PlanePoint => (y.ofLp 0,y.ofLp 1)) ⁻¹'
                oswThroughPinTube (x.ofLp 0,x.ofLp 1) a (2*r) := by
        intro y hy
        exact ⟨hy.1.1, h r hy.2⟩
      exact (measure_mono hsub).trans
        ((hHA x a (2*r) ha (by positivity)).trans (le_max_left _ _))
    · have hsub :
          (Prod.mk x ⁻¹' (A ∩ B)) ∩ pinLineTube x e r ⊆
            (Prod.mk x ⁻¹' B) ∩
              (fun y : PlanePoint => (y.ofLp 1,y.ofLp 0)) ⁻¹'
                oswThroughPinTube (x.ofLp 1,x.ofLp 0) a (2*r) := by
        intro y hy
        exact ⟨hy.1.2, h r hy.2⟩
      exact (measure_mono hsub).trans
        ((hVB x a (2*r) ha (by positivity)).trans (le_max_right _ _))

end Kolmogorov.PointToSet
