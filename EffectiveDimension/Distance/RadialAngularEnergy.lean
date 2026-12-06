/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialAngularDual

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-- The strict angular-dual estimate applied to the actual perpendicular
projected measures. The same constant works for every normalized test
density and every finite measure of pins. -/
theorem exists_angular_dual_projection_energy_bound (p β : ℝ)
    (hp₁ : 1 < p) (hp₂ : p < 2) (hβ : 0 < β) (hstrict : β < 2 - p) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (f : PlanePoint → ℝ≥0∞), Measurable f →
      (∫⁻ e, f e ^ (p / (p - 1)) ∂radialAngularMeasure) ≤ 1 →
      ∀ (ν : Measure PlanePoint) [IsFiniteMeasure ν],
        (∫⁻ e, f e ^ p * scalarInversePowerPairIntegral β (ν.map (radialOrthogonalScalar e))
          ∂radialAngularMeasure) ≤
          A * ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖) ^ (-β) ∂(ν.prod ν) := by
  obtain ⟨A, hA, hbound⟩ := exists_angular_dual_kernel_bound p β hp₁ hp₂ hβ hstrict
  refine ⟨A, hA, ?_⟩
  intro f hf hfq ν _
  simp only [scalarInversePowerPairIntegral_map_orthogonal]
  let k : PlanePoint → (PlanePoint × PlanePoint) → ℝ≥0∞ := fun e z =>
    (ENNReal.ofReal |⟪radialRightAngle e, z.1-z.2⟫_ℝ|) ^ (-β)
  have hk : Measurable (Function.uncurry k) := by
    apply ENNReal.continuous_rpow_const.measurable.comp
    apply ENNReal.measurable_ofReal.comp
    exact ((continuous_radialRightAngle.comp continuous_fst).inner
        ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd))).abs.measurable
  have hkz (e : PlanePoint) : Measurable (k e) := by
    dsimp only [k]
    exact ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp
      (continuous_const.inner (continuous_fst.sub continuous_snd)).abs.measurable)
  have hJ : Measurable (fun z : PlanePoint × (PlanePoint × PlanePoint) => f z.1 ^ p * k z.1 z.2) :=
    (ENNReal.continuous_rpow_const.measurable.comp (hf.comp measurable_fst)).mul hk
  change (∫⁻ e, f e ^ p * ∫⁻ z, k e z ∂(ν.prod ν) ∂radialAngularMeasure) ≤ _
  have heq : (∫⁻ e, f e ^ p * ∫⁻ z, k e z ∂(ν.prod ν) ∂radialAngularMeasure) =
      ∫⁻ e, ∫⁻ z, f e ^ p * k e z ∂(ν.prod ν) ∂radialAngularMeasure :=
    lintegral_congr (fun e => (lintegral_const_mul (f e ^ p) (hkz e)).symm)
  rw [heq, lintegral_lintegral_swap hJ.aemeasurable, ← lintegral_const_mul' _ _ hA.ne]
  exact lintegral_mono fun z => hbound f hf hfq (z.1-z.2)

end Kolmogorov.PointToSet


