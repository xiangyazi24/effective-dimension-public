/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialKaufman
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Scalar coordinates on orthogonal lines, the Fourier-slice identity,
and the projected energy used by Orponen, Theorem 1.13. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-- Scalar coordinates for the orthogonal projection onto the line
perpendicular to a unit direction. -/
noncomputable def radialOrthogonalScalar (e y : PlanePoint) : ℝ :=
  ⟪y, radialRightAngle e⟫_ℝ

theorem radialOrthogonalScalar_measurable (e : PlanePoint) :
    Measurable (radialOrthogonalScalar e) :=
  (continuous_id.inner continuous_const).measurable

/-- Fourier slice for finite measures in the characteristic-function
normalization. Substituting frequency −2πξ gives the usual Fourier convention. -/
theorem charFun_radialOrthogonalScalar_map
    (μ : Measure PlanePoint) (e : PlanePoint) (w : ℝ) :
    charFun (μ.map (radialOrthogonalScalar e)) w =
      charFun μ (w • radialRightAngle e) := by
  rw [charFun_apply_real, charFun_apply,
    integral_map (radialOrthogonalScalar_measurable e).aemeasurable (by fun_prop)]
  simp [radialOrthogonalScalar, real_inner_smul_right, mul_comm]

/-- One-dimensional inverse-power energy, including the singular diagonal. -/
noncomputable def scalarInversePowerPairIntegral (β : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ × ℝ, (ENNReal.ofReal |z.1 - z.2|) ^ (-β) ∂(ν.prod ν)

theorem scalarInversePowerPairIntegral_map_orthogonal
    (β : ℝ) (μ : Measure PlanePoint) [IsFiniteMeasure μ] (e : PlanePoint) :
    scalarInversePowerPairIntegral β (μ.map (radialOrthogonalScalar e)) =
      ∫⁻ z : PlanePoint × PlanePoint,
        (ENNReal.ofReal |⟪radialRightAngle e, z.1 - z.2⟫_ℝ|) ^ (-β) ∂(μ.prod μ) := by
  have hm := radialOrthogonalScalar_measurable e
  unfold scalarInversePowerPairIntegral
  rw [Measure.map_prod_map μ μ hm hm]
  have hk : Measurable (fun z : ℝ × ℝ => (ENNReal.ofReal |z.1 - z.2|) ^ (-β)) :=
    ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp
      (continuous_fst.sub continuous_snd).abs.measurable)
  rw [lintegral_map hk (hm.prodMap hm)]
  congr 1
  funext z
  simp [radialOrthogonalScalar, real_inner_comm (radialRightAngle e) _, inner_sub_right]

/-- The Kaufman estimate for the actual projected scalar measures. -/
theorem exists_averaged_projection_pushforward_energy_bound
    (σ : Measure PlanePoint) [IsFiniteMeasure σ]
    (hsphere : σ (Metric.sphere (0 : PlanePoint) 1)ᶜ = 0)
    {α : ℝ≥0} {C β : ℝ} (hσ : FrostmanBallBound σ α C)
    (hβ : 0 < β) (hβα : β < (α : ℝ)) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (ν : Measure PlanePoint) [IsFiniteMeasure ν],
      (∫⁻ e, scalarInversePowerPairIntegral β (ν.map (radialOrthogonalScalar e)) ∂σ) ≤
      A * ∫⁻ z : PlanePoint × PlanePoint,
        (ENNReal.ofReal ‖z.1 - z.2‖) ^ (-β) ∂(ν.prod ν) := by
  obtain ⟨A, hA, h⟩ :=
    exists_averaged_perpendicular_projection_energy_bound σ hsphere hσ hβ hβα
  refine ⟨A, hA, fun ν _ => ?_⟩
  simp_rw [scalarInversePowerPairIntegral_map_orthogonal]
  exact h ν


end Kolmogorov.PointToSet
