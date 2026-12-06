/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleProjectionAngle
import EffectiveDimension.Projections.OptimalOracleCofinalMeasures
import EffectiveDimension.Distance.AnalyticCompactFrostman
import EffectiveDimension.Distance.PinnedFrostmanWitness

/-! # Optimal Hausdorff oracles for analytic planar sets -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology RealInnerProductSpace

/-- A planar analytic set has a cofinal family of support measures:
a subcritical compact Frostman core supplies each rational exponent. -/
theorem analyticPlanar_hasCofinalPointDimensionMeasures (E : Set PlanePoint)
    (hE : AnalyticSet E) : HasCofinalPointDimensionMeasures (euclideanPresentation 2) E := by
  intro q hq hqE
  let t := Real.toNNReal (q : ℝ)
  have htc : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.le
  have ht : 0 < t := by
    exact_mod_cast (show 0 < (t : ℝ) by rw [htc]; exact hq)
  have htE : (t : ℝ≥0∞) < dimH E := hqE
  obtain ⟨K,hKE,hK,_,⟨w⟩⟩ := exists_compact_frostman_of_analytic hE ht htE
  refine ⟨w.measure,w.finite,w.nonzero,?_,?_⟩
  · exact measure_mono_null (Set.compl_subset_compl.mpr hKE) w.supported
  · intro J
    have hd : ∀ᵐ y ∂w.measure, PinnedConditionC3 (t : ℝ) J y :=
      pinnedConditionC3_ae_of_frostman w.growth (by simp) J
    simpa only [PinnedConditionC3, htc] using hd

/-- A nonempty analytic planar set admits an optimal Hausdorff oracle.
Countably many compact Frostman cores and one point mass are coded by
one oracle extending a Hausdorff-achieving oracle. This proves the
planar case of Stull, Lemma 15. -/
theorem exists_optimalHausdorffOracle_of_analytic_planar (E : Set PlanePoint)
    (hE : AnalyticSet E) (hne : E.Nonempty) :
    ∃ B : Set ℕ, OptimalHausdorffOracle (euclideanPresentation 2) E B :=
  exists_optimalHausdorffOracle_euclidean_of_cofinalMeasures 2 E hne
    (analyticPlanar_hasCofinalPointDimensionMeasures E hE)

/-- The planar analytic-set Marstrand theorem for almost every spherical
direction, with no equality of Hausdorff and packing dimensions assumed. -/
theorem lutzStull_projection_dimH_ae_of_analytic_planar (E : Set PlanePoint)
    (hE : AnalyticSet E) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure (1 : ℝ) : Measure PlanePoint).restrict
        (Metric.sphere 0 1),
      dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  by_cases h : E.Nonempty
  · obtain ⟨B,hB⟩ := exists_optimalHausdorffOracle_of_analytic_planar E hE h
    simpa using stullProjection_dimH_ae_of_optimalHausdorffOracle 0 E B hB
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h]

/-- The planar case of the analytic projection theorem (Lutz–Stull,
Theorem 1.1), in Lebesgue angle coordinates on `[0,π]`. -/
theorem lutzStull_projection_dimH_ae_angle_of_analytic_planar (E : Set PlanePoint)
    (hE : AnalyticSet E) :
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Set.Icc 0 Real.pi),
      dimH ((fun z => inner ℝ (stullProjectionAngle θ) z) '' E) = min (dimH E) 1 := by
  by_cases h : E.Nonempty
  · obtain ⟨B,hB⟩ := exists_optimalHausdorffOracle_of_analytic_planar E hE h
    exact stullOptimalOraclesTheorem22 E B hB
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h]

end Kolmogorov.PointToSet
