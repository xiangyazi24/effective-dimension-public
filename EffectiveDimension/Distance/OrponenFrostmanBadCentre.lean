/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenExceptionalDimension
import EffectiveDimension.Distance.OrponenFrostmanEnergy
import EffectiveDimension.Distance.OrponenSeparatedRadialAbsoluteContinuity

/-! Planar radial absolute continuity at the Frostman exponent, conditional
only on the independent compact Frostman/inner approximation facts. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set
open scoped ENNReal NNReal

theorem radialSeparatedFrostmanTest_of_energy
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support)
    (s : ℝ) (hs₁ : 1 < s) (hs₂ : s < 2)
    (hμnt : (∫⁻ z : PlanePoint × PlanePoint,
      (ENNReal.ofReal ‖z.1-z.2‖)^(-s) ∂(μ.prod μ)) < ⊤) :
    RadialSeparatedFrostmanTest μ s := by
  intro ν hνFinite u Cν hβ hν δ hδ hsep
  let μf : FiniteMeasure PlanePoint := ⟨μ, inferInstance⟩
  obtain ⟨R, hnorm⟩ := hcompact.isBounded.exists_norm_le
  have hμsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ max R 0 := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    exact (hnorm y hy).trans (le_max_left _ _)
  obtain ⟨p, hp₁, hp₂, hstrict, hpα⟩ := exists_orponen_trace_parameters s (u : ℝ) hs₁ hs₂ hβ
  have hβpos : 0 < (2 - s) * p := mul_pos (by linarith) (by linarith)
  exact ae_radial_ac_separated_of_finite_energy μf ν (max R 0) (le_max_right _ _)
    hμsupp δ hδ hsep s p hs₁ hs₂ hp₁ hp₂ hstrict hμnt
    (hν.pair_energy_lt_top hβpos hpα)

theorem dimH_radialBadCentre_le_of_finite_energy
    (hApprox : BorelDimCompactApproximation) (hFrostman : FrostmanLemma)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support)
    (s : ℝ) (hs₁ : 1 < s) (hs₂ : s < 2)
    (hμnt : (∫⁻ z : PlanePoint × PlanePoint,
      (ENNReal.ofReal ‖z.1-z.2‖)^(-s) ∂(μ.prod μ)) < ⊤) :
    dimH (radialBadCentre μ planarArcLength) ≤ ENNReal.ofReal (2 - s) :=
  dimH_radialBadCentre_le_of_compact_approx hApprox hFrostman μ s
    (radialSeparatedFrostmanTest_of_energy μ hcompact s hs₁ hs₂ hμnt)

theorem radialSeparatedFrostmanTest_of_growth
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support) {t : ℝ≥0} {C : ℝ}
    (hμ : FrostmanBallBound μ t C) (ht₂ : (t : ℝ) ≤ 2)
    (s : ℝ) (hs₁ : 1 < s) (hst : s < (t : ℝ)) :
    RadialSeparatedFrostmanTest μ s :=
  radialSeparatedFrostmanTest_of_energy μ hcompact s hs₁ (hst.trans_le ht₂)
    (hμ.pair_energy_lt_top (by linarith : 0 < s) hst)

/-- The explicit Borel exceptional set for the Frostman input version.
The analytic core is discharged; compact Frostman existence and compact
inner approximation on Borel sets remain explicit hypotheses. -/
theorem exists_radial_exceptional_of_frostman
    (hApprox : BorelDimCompactApproximation) (hFrostman : FrostmanLemma)
    (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (hcompact : IsCompact μ.support) {t : ℝ≥0} {C : ℝ}
    (hμ : FrostmanBallBound μ t C) (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - (t : ℝ)) ∧
      ∀ x ∉ B ∪ μ.support, radialPushforward μ x ≪ planarArcLength :=
  exists_radial_exceptional_of_separated_tests hApprox hFrostman μ (t : ℝ) ht₁ ht₂
    (radialSeparatedFrostmanTest_of_growth μ hcompact hμ ht₂)

end Kolmogorov.PointToSet

