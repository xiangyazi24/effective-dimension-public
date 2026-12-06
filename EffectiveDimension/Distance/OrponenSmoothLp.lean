/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProjectedLpTrace
import EffectiveDimension.Distance.ProjectedAngularLp
import EffectiveDimension.Distance.ProjectedFourierDensity
import EffectiveDimension.Distance.RadialFourierEnergy
import EffectiveDimension.Distance.RadialAngularEnergy
import EffectiveDimension.Distance.RadialPolarProjection
import EffectiveDimension.Distance.RadialRayDensity

namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform BoundedContinuousFunction InnerProductSpace RealInnerProductSpace

/-- Integrated smooth radial density bound. The only regularity input is the
actual representative of each scalar marginal and ordinary Fourier integrability. -/
theorem exists_integrated_radialRay_lp_bound (s p : ℝ)
    (hs₁ : 1 < s) (hs₂ : s < 2) (hp₁ : 1 < p) (hp₂ : p < 2)
    (hstrict : (2-s)*p < 2-p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (f : PlanePoint → ℝ≥0∞), Measurable f →
        ∀ (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        μ = (volume : Measure PlanePoint).withDensity f →
        (∀ e : PlanePoint, ‖e‖ = 1 →
          ∃ h : ℝ →ᵇ ℝ, (∀ t : ℝ, 0 ≤ h t) ∧
            (∀ t, ENNReal.ofReal (h t) = radialProjectedDensity e f t) ∧
            Integrable (fun t => (h t : ℂ)) ∧
            Integrable (𝓕 (fun t => (h t : ℂ)))) →
        (∫⁻ x, ∫⁻ e, (radialRayDensity f x e) ^ p ∂radialAngularMeasure ∂ν) ≤
          C * (∫⁻ z : PlanePoint × PlanePoint,
            (ENNReal.ofReal ‖z.1-z.2‖) ^ (-s) ∂(μ.prod μ)) ^ (p/2) *
          (∫⁻ z : PlanePoint × PlanePoint,
            (ENNReal.ofReal ‖z.1-z.2‖) ^ (-((2-s)*p)) ∂(ν.prod ν)) ^ (1/2 : ℝ) := by
  let a : ℝ := 2-s
  let β : ℝ := a*p
  let q : ℝ := p/(p-1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp₁).mpr rfl
  have ha : 0 < a := sub_pos.mpr hs₂
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hβ : 0 < β := mul_pos ha hpq.pos
  obtain ⟨C, hC, hTrace⟩ := exists_projected_lp_trace_bound p q a hpq ha ha₁
  obtain ⟨A, hA, hEnergy⟩ := exists_angular_dual_projection_energy_bound p β hp₁ hp₂ hβ hstrict
  obtain ⟨B, hB, hSpec⟩ := exists_angular_charFun_spectrum_bound s (by linarith) hs₂
  refine ⟨(C * B ^ (1/2 : ℝ) * A ^ (1/(2*p))) ^ p, ?_, ?_⟩
  · apply ENNReal.rpow_lt_top_of_nonneg hpq.nonneg
    exact (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hC (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA.ne)).ne
  intro f hf μ ν _ _ hμ hSmooth
  let J (e : PlanePoint) : ℝ≥0∞ := ∫⁻ ξ : ℝ,
      ENNReal.ofReal (‖charFun μ ((2 * Real.pi * ξ) • radialRightAngle e)‖ ^ 2) *
        (ENNReal.ofReal |ξ|) ^ (s-1)
  let E (e : PlanePoint) := scalarInversePowerPairIntegral β (ν.map (radialOrthogonalScalar e))
  let T (e : PlanePoint) := (∫⁻ x, (radialRayDensity f x e) ^ p ∂ν) ^ (1/p)
  let M := ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-s) ∂(μ.prod μ)
  let N := ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-β) ∂(ν.prod ν)
  have hJ : Measurable J := by
    have hk : Measurable (fun z : PlanePoint × ℝ =>
        ENNReal.ofReal (‖charFun μ ((2 * Real.pi * z.2) • radialRightAngle z.1)‖ ^ 2) *
          (ENNReal.ofReal |z.2|) ^ (s-1)) :=
      (ENNReal.measurable_ofReal.comp ((measurable_charFun.norm.pow_const 2).comp
        (((continuous_const.mul continuous_snd).smul
          (continuous_radialRightAngle.comp continuous_fst)).measurable))).mul
            (ENNReal.continuous_rpow_const.measurable.comp
            (ENNReal.measurable_ofReal.comp continuous_snd.abs.measurable))
    exact hk.lintegral_prod_right'
  have hE : Measurable E := by
    dsimp only [E]
    simp_rw [scalarInversePowerPairIntegral_map_orthogonal]
    have hk : Measurable (fun z : PlanePoint × (PlanePoint × PlanePoint) =>
        (ENNReal.ofReal |⟪radialRightAngle z.1, z.2.1-z.2.2⟫_ℝ|) ^ (-β)) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (ENNReal.measurable_ofReal.comp
          (((continuous_radialRightAngle.comp continuous_fst).inner
          ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).abs.measurable))
    exact hk.lintegral_prod_right'
  have hF : Measurable (fun z : PlanePoint × PlanePoint => (radialRayDensity f z.1 z.2) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_radialRayDensity f hf)
  have hT : Measurable T :=
    ENNReal.continuous_rpow_const.measurable.comp hF.lintegral_prod_left'
  have hm : ∀ᵐ e ∂radialAngularMeasure, ‖e‖ = 1 := by
    rw [ae_iff]
    have heq : {e : PlanePoint | ¬‖e‖ = 1} = (Metric.sphere (0 : PlanePoint) 1)ᶜ := by
      ext e
      simp
    rw [heq]
    exact radialAngularMeasure_sphere_compl
  have hTr : ∀ᵐ e ∂radialAngularMeasure,
      T e ≤ C * J e ^ (1/2 : ℝ) * E e ^ (1/(2*p)) := by
    filter_upwards [hm] with e he
    obtain ⟨h, hnonneg, hden, hint, hfint⟩ := hSmooth e he
    let ρ := ν.map (radialOrthogonalScalar e)
    have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map ν _
    have hSm := hTrace h hnonneg hint hfint ρ
    have hpush : (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h t)) =
        μ.map (radialOrthogonalScalar e) := by
      rw [hμ, radialOrthogonalScalar_map_density e he f hf]
      congr 1
      funext t
      exact hden t
    have hfreq (ξ : ℝ) : ‖(𝓕 (fun t => (h t : ℂ))) ξ‖ₑ ^ (2 : ℕ) =
        ENNReal.ofReal (‖charFun μ ((2 * Real.pi * ξ) • radialRightAngle e)‖^2) := by
      rw [fourier_of_nonnegative_density_eq_charFun h hnonneg ξ, hpush, charFun_radialOrthogonalScalar_map,
        neg_smul, charFun_neg]
      rw [← ofReal_norm, Complex.norm_conj, ENNReal.ofReal_pow (norm_nonneg _)]
    have hj' : (∫⁻ ξ : ℝ, ‖(𝓕 (fun t => (h t : ℂ))) ξ‖ₑ ^ (2 : ℕ) *
        (ENNReal.ofReal |ξ|)^(1-a)) = J e := by
      simp_rw [hfreq, show 1-a = s-1 by dsimp [a]; ring]
      rfl
    rw [hj'] at hSm
    refine le_trans ?_ hSm
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hpq.nonneg)
    have hm' : Measurable (fun t => ENNReal.ofReal (h t)^p) :=
      ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp h.continuous.measurable)
    rw [lintegral_map hm' (radialOrthogonalScalar_measurable e)]
    refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hpq.nonneg
    rw [hden, ← lintegral_throughPin_eq_radialProjectedDensity x e he f hf]
    exact angularRay_le_line x e f
  have hOuter := lintegral_projected_lp_of_angular_controls radialAngularMeasure hpq
    T J E hT hJ hE C (A*N) hC.ne hTr (by
      intro g hg hn
      rw [hpq.conjugate_eq] at hn
      exact hEnergy g hg hn ν)
  have hPower (e : PlanePoint) :
      T e ^ p = ∫⁻ x, (radialRayDensity f x e) ^ p ∂ν := by
    dsimp only [T]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.ne_zero, ENNReal.rpow_one]
  simp_rw [hPower] at hOuter
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine hOuter.trans ?_
  have hSpectral : (∫⁻ e, J e ∂radialAngularMeasure) ≤ B*M := hSpec μ
  apply (ENNReal.rpow_le_rpow
    (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hSpectral (by norm_num : (0:ℝ) ≤ 1/2)))
      le_rfl) hpq.nonneg).trans_eq
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1/2),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1/(2*p)),
    ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← ENNReal.rpow_mul]
  rw [show (1/2 : ℝ)*p = p/2 by ring,
     show 1/(2*p)*p = 1/2 by field_simp [hpq.ne_zero]]
  dsimp only [N,M,β,a]
  ac_rfl
end Kolmogorov.PointToSet
