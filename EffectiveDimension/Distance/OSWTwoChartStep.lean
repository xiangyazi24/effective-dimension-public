/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWTwoChartRelation
import EffectiveDimension.Distance.OSWReverseBootstrap

/-! # Convert the two-chart estimates into a reverse bootstrap step -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- If each signed chart improves on the same measurable input relation
at the same exponent, combine the two survivors. Half of the allowed
loss is spent on each chart; angle selection costs only 2^s in the tube bound. -/
theorem exists_oswRelationStripBound_of_chart_steps
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (G A B : Set (PlanePoint × PlanePoint)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAG : A ⊆ G) (hBG : B ⊆ G) {s ε : ℝ} (hε : 0 ≤ ε)
    {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ⊤) (hC₁ : C₁ < ⊤)
    (hLossA : (μ.prod ν) (G \ A) ≤ ENNReal.ofReal (ε/2))
    (hLossB : (μ.prod ν) (G \ B) ≤ ENNReal.ofReal (ε/2))
    (h₀ : oswChartRelationBound ν A 0 1 (fun r => C₀ * ENNReal.ofReal (r^s)))
    (h₁ : oswChartRelationBound ν B 1 0 (fun r => C₁ * ENNReal.ofReal (r^s))) :
    ∃ H ⊆ G, MeasurableSet H ∧ OSWRelationStripBound ν s H ∧
      (μ.prod ν).real G - ε ≤ (μ.prod ν).real H := by
  obtain ⟨H,hHm,hHG,_,hMass,hTube⟩ :=
    exists_twoChartThinTubeRelation μ ν G A B hA hB hAG hBG
      (ENNReal.ofReal (ε/2)) (ENNReal.ofReal (ε/2)) hLossA hLossB _ _ h₀ h₁
  let K := max 1 (max C₀.toReal C₁.toReal)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hK₀ : C₀.toReal ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁ : C₁.toReal ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H,hHG,hHm,⟨K*(2:ℝ)^s,by positivity,?_⟩,?_⟩
  · intro x e he r hr
    refine (hTube x e he r hr).trans (max_le ?_ ?_)
    all_goals
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr.le,
         mul_assoc, ENNReal.ofReal_mul hK.le]
    · rw [← ENNReal.ofReal_toReal hC₀.ne]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK₀) le_rfl
    · rw [← ENNReal.ofReal_toReal hC₁.ne]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK₁) le_rfl
  · rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε/2) (by positivity : 0 ≤ ε/2),
      show ε/2+ε/2 = ε by ring] at hMass
    have htop : (μ.prod ν) H + ENNReal.ofReal ε ≠ ⊤ := by finiteness
    have h := ENNReal.toReal_mono htop hMass
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε] at h
    exact sub_le_iff_le_add.mpr h

end Kolmogorov.PointToSet
