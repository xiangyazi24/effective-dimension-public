/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenCompactBump
import EffectiveDimension.Distance.OrponenMollifierRegularity

namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal Topology
/-- Separated radial absolute continuity for a boundedly supported finite
measure of finite s-energy, tested by any finite measure of finite β-energy. -/
theorem ae_radial_ac_separated_of_finite_energy
    (μ : FiniteMeasure PlanePoint) (ν : Measure PlanePoint) [IsFiniteMeasure ν]
    (R : ℝ) (hR : 0 ≤ R) (hμsupp : ∀ᵐ y ∂(μ : Measure PlanePoint), ‖y‖ ≤ R)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ᵐ x ∂ν, ∀ᵐ y ∂(μ : Measure PlanePoint), 2*δ ≤ ‖y-x‖)
    (s p : ℝ) (hs₁ : 1 < s) (hs₂ : s < 2) (hp₁ : 1 < p) (hp₂ : p < 2)
    (hstrict : (2-s)*p < 2-p)
    (hμnt : (∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-s)
      ∂((μ : Measure PlanePoint).prod (μ : Measure PlanePoint))) < ⊤)
    (hνnt : (∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-((2-s)*p))
      ∂(ν.prod ν)) < ⊤) :
    ∀ᵐ x ∂ν, radialPushforward (μ : Measure PlanePoint) x ≪ planarArcLength := by
  classical
  let r (j : ℕ) := δ * (1 / ((j : ℝ)+1))
  have hrj (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrδ (j : ℕ) : r j ≤ δ := by
    dsimp [r]
    nth_rw 2 [← mul_one δ]
    exact mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j])) hδ.le
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hExist (j : ℕ) := exists_prob_bump_marginal_regularity (μ : Measure PlanePoint)
    R hR hμsupp (r j) (hrj j)
  choose κ f hκ hf hdens hSmooth using hExist
  exact ae_radial_ac_of_mollifier_regularity μ ν κ r hr δ hδ hrδ hκ hsep f hf hdens hSmooth
    s p hs₁ hs₂ hp₁ hp₂ hstrict hμnt hνnt
end Kolmogorov.PointToSet
