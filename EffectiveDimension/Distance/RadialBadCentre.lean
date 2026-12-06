/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialMeasure
import Mathlib.Probability.Kernel.RadonNikodym

/-! The exact radial absolute-continuity locus is Borel for a finite
reference measure. The singular part is a measurable kernel. -/

namespace Kolmogorov.PointToSet

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem pinnedRadialDirection_joint_measurable :
    Measurable (fun z : PlanePoint × PlanePoint => pinnedRadialDirection z.1 z.2) := by
  have h : Measurable (fun z : PlanePoint × PlanePoint => z.2 - z.1) :=
    measurable_snd.sub measurable_fst
  exact h.norm.inv.smul h

private noncomputable def radialPinKernel (μ : Measure PlanePoint) [IsFiniteMeasure μ] :
    Kernel PlanePoint PlanePoint where
  toFun := radialPushforward μ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp_rw [radialPushforward_apply hS]
    exact measurable_measure_prodMk_left (ν := μ) (pinnedRadialDirection_joint_measurable hS)

private instance (μ : Measure PlanePoint) [IsFiniteMeasure μ] :
    IsFiniteKernel (radialPinKernel μ) :=
  ⟨μ univ, measure_lt_top _ _, fun x => by
      change radialPushforward μ x univ ≤ _
      rw [radialPushforward_apply MeasurableSet.univ, preimage_univ]⟩

theorem measurableSet_radial_ac (μ σ : Measure PlanePoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    MeasurableSet {x : PlanePoint | radialPushforward μ x ≪ σ} := by
  let κ := radialPinKernel μ
  let η := Kernel.const PlanePoint σ
  have hM : Measurable (fun x => (κ x).singularPart (η x) univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (Kernel.measurable_singularPart κ η)
  have h : {x : PlanePoint | radialPushforward μ x ≪ σ} =
      (fun x => (κ x).singularPart (η x) univ) ⁻¹' {0} := by
    ext x
    change _ ↔ (κ x).singularPart (η x) univ = 0
    rw [Measure.measure_univ_eq_zero, Measure.singularPart_eq_zero]
    rfl
  rw [h]
  exact hM (measurableSet_singleton 0)

/-- This choice of bad set is independent of every energy exponent. -/
def radialBadCentre (μ σ : Measure PlanePoint) : Set PlanePoint :=
  μ.supportᶜ ∩ {x | ¬ radialPushforward μ x ≪ σ}

theorem measurableSet_radialBadCentre (μ σ : Measure PlanePoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] : MeasurableSet (radialBadCentre μ σ) :=
  μ.isClosed_support.measurableSet.compl.inter (measurableSet_radial_ac μ σ).compl

theorem radial_ac_of_not_mem_badCentre_or_support (μ σ : Measure PlanePoint)
    {x : PlanePoint} (hx : x ∉ radialBadCentre μ σ ∪ μ.support) :
    radialPushforward μ x ≪ σ := by
  by_contra hn
  exact hx (Or.inl ⟨fun h => hx (Or.inr h), hn⟩)

end Kolmogorov.PointToSet

