/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenMollifiedLimit
import EffectiveDimension.Distance.OrponenSmoothLp
import EffectiveDimension.Distance.RieszMollification

namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal Topology FourierTransform BoundedContinuousFunction
/-- Separated singular radial absolute continuity, conditional only on
regularity of a normalized mollifier sequence and the stated energies. -/
theorem ae_radial_ac_of_mollifier_regularity
    (μ : FiniteMeasure PlanePoint) (ν : Measure PlanePoint) [IsFiniteMeasure ν]
    (κ : ℕ → ProbabilityMeasure PlanePoint) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (hrδ : ∀ n, r n ≤ δ)
    (hκ : ∀ n, ∀ᵐ y ∂(κ n : Measure PlanePoint), ‖y‖ ≤ r n)
    (hsep : ∀ᵐ x ∂ν, ∀ᵐ y ∂(μ : Measure PlanePoint), 2*δ ≤ ‖y-x‖)
    (f : ℕ → PlanePoint → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hdens : ∀ n, (μ : Measure PlanePoint) ∗ (κ n : Measure PlanePoint) =
      (volume : Measure PlanePoint).withDensity (f n))
    (hSmooth : ∀ n (e : PlanePoint), ‖e‖ = 1 →
          ∃ h : ℝ →ᵇ ℝ, (∀ t : ℝ, 0 ≤ h t) ∧
            (∀ t, ENNReal.ofReal (h t) = radialProjectedDensity e (f n) t) ∧
            Integrable (fun t => (h t : ℂ)) ∧ Integrable (𝓕 (fun t => (h t : ℂ))))
    (s p : ℝ) (hs₁ : 1 < s) (hs₂ : s < 2) (hp₁ : 1 < p) (hp₂ : p < 2)
    (hstrict : (2-s)*p < 2-p)
    (hμnt : (∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-s)
      ∂((μ : Measure PlanePoint).prod (μ : Measure PlanePoint))) < ⊤)
    (hνnt : (∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-((2-s)*p))
      ∂(ν.prod ν)) < ⊤) :
    ∀ᵐ x ∂ν, radialPushforward (μ : Measure PlanePoint) x ≪ planarArcLength := by
  obtain ⟨C, hC, hcheck⟩ := exists_integrated_radialRay_lp_bound s p hs₁ hs₂ hp₁ hp₂ hstrict
  let M := ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-s)
    ∂((μ : Measure PlanePoint).prod (μ : Measure PlanePoint))
  let N := ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-((2-s)*p)) ∂(ν.prod ν)
  let B := C * M^(p/2) * N^(1/2 : ℝ)
  have hB : B < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμnt.ne))
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hνnt.ne)
  have hq : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp₁).mpr rfl
  refine ae_radial_ac_of_mollified_integrated_bound μ ν κ r hr δ hδ hrδ hκ hsep f hf hdens hq hB ?_
  intro n
  refine (hcheck (f n) (hf n) ((μ : Measure PlanePoint) ∗ (κ n : Measure PlanePoint)) ν
    (hdens n) (hSmooth n)).trans ?_
  have hcon := rieszPairEnergy_conv_le (μ : Measure PlanePoint) (κ n : Measure PlanePoint)
    (s := s) (by linarith) (by simpa [PlanePoint] using hs₂)
  exact mul_le_mul' (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow hcon (by positivity : 0 ≤ p/2))) le_rfl
end Kolmogorov.PointToSet
