/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.Frostman
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Radial pushforward and its null-set interface for Orponen, Theorem 1.11,
and Stull, Theorem 32 and Lemma 33. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Filter
open scoped ENNReal NNReal

/-- Arc length as an ambient measure concentrated on the unit circle. -/
noncomputable def planarArcLength : Measure PlanePoint :=
  (Measure.hausdorffMeasure 1).restrict (Metric.sphere 0 1)

theorem pinnedRadialDirection_measurable (x : PlanePoint) :
    Measurable (pinnedRadialDirection x) := by
  have h : Measurable (fun y : PlanePoint => y - x) :=
    (continuous_id.sub continuous_const).measurable
  exact h.norm.inv.smul h

theorem pinnedRadialDirection_continuousOn (x : PlanePoint) :
    ContinuousOn (pinnedRadialDirection x) ({x}ᶜ : Set PlanePoint) := by
  have h : Continuous (fun y : PlanePoint => y - x) :=
    continuous_id.sub continuous_const
  have hi := h.norm.continuousOn.inv₀
    (s := ({x}ᶜ : Set PlanePoint))
    (fun y hy => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hy)))
  exact hi.smul h.continuousOn

theorem pinnedRadialDirection_mem_sphere {x y : PlanePoint} (hxy : x ≠ y) :
    pinnedRadialDirection x y ∈ Metric.sphere 0 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using pinnedRadialDirection_unit x y hxy

/-- The radial pushforward in the ambient plane. At the centre the chosen
extension is zero; absence of an atom at the centre removes that value. -/
noncomputable def radialPushforward (μ : Measure PlanePoint) (x : PlanePoint) :
    Measure PlanePoint := μ.map (pinnedRadialDirection x)

theorem radialPushforward_apply {μ : Measure PlanePoint} {x : PlanePoint}
    {S : Set PlanePoint} (hS : MeasurableSet S) :
    radialPushforward μ x S = μ (pinnedRadialDirection x ⁻¹' S) :=
  Measure.map_apply (pinnedRadialDirection_measurable x) hS

theorem radialPushforward_ne_zero_iff {μ : Measure PlanePoint} {x : PlanePoint} :
    radialPushforward μ x ≠ 0 ↔ μ ≠ 0 :=
  Measure.map_ne_zero_iff (pinnedRadialDirection_measurable x).aemeasurable

theorem radialPushforward_sphere_compl {μ : Measure PlanePoint} {x : PlanePoint}
    (hx : μ {x} = 0) : radialPushforward μ x (Metric.sphere 0 1)ᶜ = 0 := by
  rw [radialPushforward_apply Metric.isClosed_sphere.measurableSet.compl]
  refine le_antisymm ((measure_mono ?_).trans_eq hx) bot_le
  intro y hy
  by_contra hn
  exact hy (pinnedRadialDirection_mem_sphere (fun h => hn h.symm))

/-- The preimage-null implication used in Stull, Lemma 33. -/
theorem radial_preimage_measure_zero {μ : Measure PlanePoint} {x : PlanePoint}
    (h : radialPushforward μ x ≪ planarArcLength) {S : Set PlanePoint}
    (hS : MeasurableSet S) (hnull : planarArcLength S = 0) :
    μ (pinnedRadialDirection x ⁻¹' S) = 0 := by
  rw [← radialPushforward_apply hS]
  exact h hnull

/-- If the radial pushforward is absolutely continuous and the original
measure is nonzero and concentrated on K, the radial image has positive
one-dimensional Hausdorff measure. The image need not be assumed Borel. -/
theorem radial_image_has_positive_measure {μ : Measure PlanePoint} {x : PlanePoint}
    {K : Set PlanePoint} (hμ : μ ≠ 0) (hK : μ Kᶜ = 0)
    (h : radialPushforward μ x ≪ planarArcLength) :
    0 < Measure.hausdorffMeasure 1 (pinnedRadialDirection x '' K) := by
  by_contra hn
  have hnull : Measure.hausdorffMeasure 1 (pinnedRadialDirection x '' K) = 0 :=
    le_antisymm (le_of_not_gt hn) bot_le
  let S := toMeasurable planarArcLength (pinnedRadialDirection x '' K)
  have hSA : planarArcLength S = 0 := by
    rw [measure_toMeasurable]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hnull) bot_le
  have hKS : K ⊆ pinnedRadialDirection x ⁻¹' S := by
    intro y hy
    exact subset_toMeasurable _ _ (mem_image_of_mem _ hy)
  have hk : μ K = 0 := le_antisymm ((measure_mono hKS).trans_eq
    (radial_preimage_measure_zero h (measurableSet_toMeasurable _ _) hSA)) bot_le
  have hz : μ univ = 0 := by
    rw [← union_compl_self K]
    exact le_antisymm ((measure_union_le K Kᶜ).trans_eq (by rw [hk, hK, add_zero])) bot_le
  exact hμ (Measure.measure_univ_eq_zero.mp hz)

/-- The planar distance weight of Orponen's weighted radial projection.
A fixed positive normalization constant does not affect null sets. -/
noncomputable def radialDistanceWeight (x y : PlanePoint) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖y - x‖)⁻¹)

private theorem radialDistanceWeight_measurable (x : PlanePoint) :
    Measurable (radialDistanceWeight x) := by
  have h : Measurable (fun y : PlanePoint => y - x) :=
    (continuous_id.sub continuous_const).measurable
  exact ENNReal.measurable_ofReal.comp h.norm.inv

private theorem radialPushforward_mono_ac {μ ν : Measure PlanePoint} {x : PlanePoint}
    (h : μ ≪ ν) : radialPushforward μ x ≪ radialPushforward ν x := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hnull => ?_
  rw [radialPushforward_apply hS] at hnull ⊢
  exact h hnull

/-- Away from an atom at the centre, the radial pushforwards with and without
the inverse-distance weight have the same null sets. This removes the
weight once a weighted projection estimate is available. -/
theorem radialPushforward_withDensity_ac_iff {μ ν : Measure PlanePoint}
    {x : PlanePoint} (hx : μ {x} = 0) :
    radialPushforward (μ.withDensity (radialDistanceWeight x)) x ≪ ν ↔
      radialPushforward μ x ≪ ν := by
  have hpos : ∀ᵐ y ∂μ, radialDistanceWeight x y ≠ 0 := by
    have hne : ∀ᵐ y ∂μ, y ≠ x := by
      rw [ae_iff]
      simpa using hx
    filter_upwards [hne] with y hy
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy)))).ne'
  have h₁ : μ ≪ μ.withDensity (radialDistanceWeight x) :=
    withDensity_absolutelyContinuous' (radialDistanceWeight_measurable x).aemeasurable hpos
  have h₂ := withDensity_absolutelyContinuous μ (radialDistanceWeight x)
  exact ⟨fun h => (radialPushforward_mono_ac h₁).trans h,
    fun h => (radialPushforward_mono_ac h₂).trans h⟩

end Kolmogorov.PointToSet
