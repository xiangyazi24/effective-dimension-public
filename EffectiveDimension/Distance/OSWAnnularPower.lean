/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAnnularPairing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform power normalization for the physical-frequency annuli -/

namespace EffectiveDimension

open MeasureTheory Set Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

private theorem annularPower_factor (b l p s u v : ℝ≥0∞) (α β : ℝ) :
    (b*l*s*v^β)^(1/2 : ℝ) * (p*s^2*u^α)^(1/2 : ℝ) =
      (b^(1/2 : ℝ) * (l*p)^(1/2 : ℝ)) *
        s^(3/2 : ℝ) * u^(α/2) * v^(β/2) := by
  have hs : (s^2)^(1/2 : ℝ) = s := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hs' : s^(1/2 : ℝ) * s = s^(3/2 : ℝ) := calc
    _ = s^(1/2 : ℝ) * s^(1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg (1/2) 1 (by norm_num) (by norm_num)]
      norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)),
    hs, ← ENNReal.rpow_mul]
  rw [show α*(1/2) = α/2 by ring, show β*(1/2) = β/2 by ring, ← hs']
  ac_rfl

/-- The annular pairing is bounded by the multiplier amplitude times the
physical power S^(3/2) and the two finite-resolution clamps. The constant
depends on the cutoff and the geometric horizontal support, not on S. -/
theorem lintegral_norm_lineKernelPairing_annulus_le_power
    (m K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S X U dμ dν γμ γν : ℝ} {Dμ Dν B : ℝ≥0∞}
    (hS : 1 ≤ S) (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hμ0 : 0 ≤ γμ) (hμ2 : γμ ≤ 2) (hν0 : 0 ≤ γν) (hν2 : γν ≤ 2)
    (hslopes : ∀ᵐ x ∂ν, |x.1| ≤ U)
    (hK : ∀ ξ : ℝ, X < |ξ| → K ξ = 0)
    (hB : ∀ τ, S ≤ |τ| → ENNReal.ofReal (‖m τ‖^2) ≤ B)
    (hμ : ∀ r : ℝ, dμ ≤ r →
      ((μ.map oswBandPlane).prod (μ.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dμ * (ENNReal.ofReal r)^γμ)
    (hν : ∀ r : ℝ, dν ≤ r →
      ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dν * (ENNReal.ofReal r)^γν) :
    let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
    let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
      ((SchwartzMap.seminorm ℝ 2 0) G))^2)
    let L := ENNReal.ofReal ((2*Real.pi)⁻¹) * 32 * C *
      ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * Dν * ENNReal.ofReal (2*Real.pi)
    let P := ENNReal.ofReal (|(2*Real.pi)⁻¹|^2) *
      ENNReal.ofReal (27*Real.exp 1*Real.pi) * Dμ *
        ENNReal.ofReal ((2*Real.pi*(X+2*U+2))^2)
    (∫⁻ f in lineFrequencyAnnulus S,
      ENNReal.ofReal ‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖) ≤
      (B^(1/2 : ℝ) * (L*P)^(1/2 : ℝ)) * (ENNReal.ofReal S)^(3/2 : ℝ) *
        (ENNReal.ofReal (max dμ S⁻¹))^(γμ/2) * (ENNReal.ofReal (max dν S⁻¹))^(γν/2) := by
  let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
  let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
    ((SchwartzMap.seminorm ℝ 2 0) G))^2)
  let J := ENNReal.ofReal ((2*Real.pi)⁻¹)
  let H := ENNReal.ofReal (64*(27*Real.exp 1*Real.pi))
  let I := ENNReal.ofReal (|(2*Real.pi)⁻¹|^2)
  let O := ENNReal.ofReal (27*Real.exp 1*Real.pi)
  let c := 2*Real.pi
  let R := c*S
  let q := c*(X+2*U+2)
  let Q := c*(X+2*S*U+2*S)
  let L := J*32*C*H*Dν*ENNReal.ofReal c
  let P := I*O*Dμ*ENNReal.ofReal (q^2)
  let e := ENNReal.ofReal S
  let u := ENNReal.ofReal (max dμ S⁻¹)
  let v := ENNReal.ofReal (max dν S⁻¹)
  have hp : 0 < S := by linarith
  have hc : 1 ≤ c := by
    have h := Real.sin_le (show 0 ≤ Real.pi / 2 by positivity)
    rw [Real.sin_pi_div_two] at h
    dsimp [c]
    linarith
  have hc0 : 0 ≤ c := by linarith
  have hR : S ≤ R := by dsimp [R]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) hp.le]
  have hQ : S ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg hc0 hX, mul_nonneg hc0 (mul_nonneg hp.le hU),
      mul_nonneg (sub_nonneg.mpr hc) hp.le]
  have hQq : Q ≤ q*S := by
    dsimp [Q,q]
    nlinarith [mul_nonneg hc0 (mul_nonneg hX (sub_nonneg.mpr hS))]
  have hline :
      J * (B * (32 * C * (H * Dν * ENNReal.ofReal R *
        (ENNReal.ofReal (max dν R⁻¹))^γν))) ≤ B*L*e*v^γν := by
    have hcl : (ENNReal.ofReal (max dν R⁻¹))^γν ≤ v^γν :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (max_le_max le_rfl (inv_anti₀ hp hR))) hν0
    calc
      _ ≤ J * (B * (32 * C * (H * Dν * ENNReal.ofReal R * v^γν))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcl)))
      _ = _ := by
        rw [show ENNReal.ofReal R = ENNReal.ofReal c * e from ENNReal.ofReal_mul hc0]
        change _ = B*(J*32*C*H*Dν*ENNReal.ofReal c)*e*v^γν
        ac_rfl
  have hpoint : I * (O * Dμ * ENNReal.ofReal (Q^2) *
      (ENNReal.ofReal (max dμ Q⁻¹))^γμ) ≤ P*e^2*u^γμ := by
    have hcl : (ENNReal.ofReal (max dμ Q⁻¹))^γμ ≤ u^γμ :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (max_le_max le_rfl (inv_anti₀ hp hQ))) hμ0
    have hq : ENNReal.ofReal (Q^2) ≤ ENNReal.ofReal (q^2)*e^2 := by
      have hq0 : 0 ≤ q := by dsimp [q]; positivity
      rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (sq_nonneg q), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hp.le.trans hQ) hQq 2)
    calc
      _ ≤ I * (O*Dμ * (ENNReal.ofReal (q^2)*e^2) * u^γμ) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hq) hcl)
      _ = _ := by change _ = (I*O*Dμ*ENNReal.ofReal (q^2))*e^2*u^γμ; ac_rfl
  exact (lintegral_norm_lineKernelPairing_annulus_le_atResolution m K μ ν hp hX hU
    hμ0 hμ2 hν0 hν2 hslopes hK hB hμ hν).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow hline (by norm_num))
      (ENNReal.rpow_le_rpow hpoint (by norm_num))).trans_eq
        (annularPower_factor B L P e u v γμ γν))

end EffectiveDimension
