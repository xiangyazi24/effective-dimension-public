/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAnnularPower
import EffectiveDimension.Distance.OSWCompactFrequencySummation

/-! # Compact vertical cutoff and the incidence pairing -/

namespace EffectiveDimension
open MeasureTheory Set Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

/-- The exact kernel pairing vanishes outside the dilation of the multiplier's
frequency support. -/
theorem lineFrequencyPairing_eq_zero_of_cutoff
    (H K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    {δ T : ℝ} (hδ : 0 < δ) (hH : ∀ t, T < |t| → H t = 0)
    {f : ℝ × ℝ} (hf : T/δ < |f.2|) :
    lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f *
      lineKernelPointSpectrum μ f = 0 := by
  rw [lineFrequencyKernel, lineSchwartzDilation_apply, hH, zero_mul, zero_mul]
  rw [abs_mul, abs_of_pos hδ, mul_comm]
  exact (div_lt_iff₀ hδ).mp hf

/-- Below the smaller of the reciprocal resolutions, the two clamps are
exactly the unrestricted power. -/
theorem annularClampPower_eq {S dμ dν γμ γν : ℝ} (hS : 0 < S)
    (hμ : dμ ≤ S⁻¹) (hν : dν ≤ S⁻¹) :
    (ENNReal.ofReal S)^(3/2 : ℝ) *
      (ENNReal.ofReal (max dμ S⁻¹))^(γμ/2) *
      (ENNReal.ofReal (max dν S⁻¹))^(γν/2) =
    ENNReal.ofReal (S^(3/2-γμ/2-γν/2)) := by
  rw [max_eq_right hμ, max_eq_right hν]
  have h (r : ℝ) : (ENNReal.ofReal S)^r = ENNReal.ofReal (S^r) := by
    exact ENNReal.ofReal_rpow_of_pos hS
  rw [h, ENNReal.ofReal_inv_of_pos hS, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, h, h]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hS.le _)),
    ← Real.rpow_add hS, ← Real.rpow_add hS]
  rw [sub_eq_add_neg (3/2 : ℝ), sub_eq_add_neg]

/-- A bound for the clamped annular pairing becomes a pure power on every
occupied band if the compact cutoff lies below both reciprocal resolutions.
This wraps the generic dyadic bound without changing its explicit constant. -/
theorem lintegral_norm_lineFrequencyPairing_le_compactPower
    (H K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ))
    {δ T dμ dν γμ γν : ℝ} (hδ : 0 < δ)
    (hμ : dμ ≤ (T/δ)⁻¹) (hν : dν ≤ (T/δ)⁻¹)
    (hb : 0 < 3/2-γμ/2-γν/2) (hH : ∀ t, T < |t| → H t = 0)
    (C : ℝ≥0∞)
    (hband : ∀ S : ℝ, 1 ≤ S → S ≤ T/δ →
      (∫⁻ f in lineFrequencyAnnulus S, ENNReal.ofReal
        ‖lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f * lineKernelPointSpectrum μ f‖) ≤
        C * ((ENNReal.ofReal S)^(3/2 : ℝ) *
          (ENNReal.ofReal (max dμ S⁻¹))^(γμ/2) *
          (ENNReal.ofReal (max dν S⁻¹))^(γν/2))) :
    let F := fun f : ℝ × ℝ => ENNReal.ofReal
      ‖lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f * lineKernelPointSpectrum μ f‖
    (∫⁻ f, F f) ≤ (∫⁻ f in {f | |f.2| ≤ 1}, F f) +
      C * ENNReal.ofReal (((2 * max 1 (T/δ))^(3/2-γμ/2-γν/2)) /
        ((2:ℝ)^(3/2-γμ/2-γν/2) - 1)) := by
  dsimp only
  refine lintegral_le_low_add_compactPowerGrowth volume Prod.snd measurable_snd _ hb C ?_ ?_
  · intro f hf
    rw [lineFrequencyPairing_eq_zero_of_cutoff H K μ ν hδ hH hf, norm_zero, ENNReal.ofReal_zero]
  · intro k hk
    have hS : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hp : 0 < (2:ℝ)^k := by positivity
    have hi := inv_anti₀ hp hk
    have hh := hband ((2:ℝ)^k) hS hk
    rw [annularClampPower_eq hp (hμ.trans hi) (hν.trans hi)] at hh
    exact hh

/-- Compact multiplier and bounded line slopes yield an explicit full
pairing estimate. The shell constant is fixed before the dilation scale and
resolutions are chosen. The low-band integral is left in its exact form. -/
theorem exists_lineFrequencyPairing_compactPowerBound
    (H K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T X U γμ γν : ℝ} {Dμ Dν : ℝ≥0∞}
    (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hμ0 : 0 ≤ γμ) (hμ2 : γμ ≤ 2) (hν0 : 0 ≤ γν) (hν2 : γν ≤ 2)
    (hslopes : ∀ᵐ x ∂ν, |x.1| ≤ U)
    (hK : ∀ ξ : ℝ, X < |ξ| → K ξ = 0)
    (hH : ∀ t : ℝ, T < |t| → H t = 0) (hb : 0 < 3/2-γμ/2-γν/2) :
    ∃ C : ℝ≥0∞, (Dμ < ⊤ → Dν < ⊤ → C < ⊤) ∧
      ∀ {δ dμ dν : ℝ} (hδ : 0 < δ), dμ ≤ (T/δ)⁻¹ → dν ≤ (T/δ)⁻¹ →
        (∀ r : ℝ, dμ ≤ r → ((μ.map oswBandPlane).prod (μ.map oswBandPlane))
          {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dμ * (ENNReal.ofReal r)^γμ) →
        (∀ r : ℝ, dν ≤ r → ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
          {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dν * (ENNReal.ofReal r)^γν) →
        let F := fun f : ℝ × ℝ => ENNReal.ofReal
          ‖lineFrequencyKernel (lineSchwartzDilation H hδ.ne') K ν f * lineKernelPointSpectrum μ f‖
        (∫⁻ f, F f) ≤ (∫⁻ f in {f | |f.2| ≤ 1}, F f) +
          C * ENNReal.ofReal (((2 * max 1 (T/δ))^(3/2-γμ/2-γν/2)) /
            ((2:ℝ)^(3/2-γμ/2-γν/2) - 1)) := by
  let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
  let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
    ((SchwartzMap.seminorm ℝ 2 0) G))^2)
  let L := ENNReal.ofReal ((2*Real.pi)⁻¹) * 32 * C *
    ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * Dν * ENNReal.ofReal (2*Real.pi)
  let P := ENNReal.ofReal (|(2*Real.pi)⁻¹|^2) *
    ENNReal.ofReal (27*Real.exp 1*Real.pi) * Dμ *
      ENNReal.ofReal ((2*Real.pi*(X+2*U+2))^2)
  let B := ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 H)^2)
  refine ⟨B^(1/2 : ℝ) * (L*P)^(1/2 : ℝ), ?_, ?_⟩
  · intro hμ hν
    have hB : B < ⊤ := ENNReal.ofReal_lt_top
    have hC : C < ⊤ := ENNReal.ofReal_lt_top
    have hL : L < ⊤ := by
      dsimp [L]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)) hC)
        ENNReal.ofReal_lt_top) hν) ENNReal.ofReal_lt_top
    have hP : P < ⊤ := by
      dsimp [P]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hμ) ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top hL hP).ne)
  · intro δ dμ dν hδ hdμ hdν hμ hν
    exact lintegral_norm_lineFrequencyPairing_le_compactPower H K μ ν hδ hdμ hdν hb hH _
      (fun S hS _ => by
        have hm (τ : ℝ) (_ : S ≤ |τ|) :
            ENNReal.ofReal (‖lineSchwartzDilation H hδ.ne' τ‖^2) ≤ B := by
          rw [lineSchwartzDilation_apply]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
            (SchwartzMap.norm_le_seminorm ℝ H _) 2)
        have h := lintegral_norm_lineKernelPairing_annulus_le_power
          (lineSchwartzDilation H hδ.ne') K μ ν hS hX hU hμ0 hμ2 hν0 hν2 hslopes hK hm hμ hν
        change _ ≤ (B^(1/2 : ℝ) * (L*P)^(1/2 : ℝ)) *
          (ENNReal.ofReal S)^(3/2 : ℝ) * (ENNReal.ofReal (max dμ S⁻¹))^(γμ/2) *
          (ENNReal.ofReal (max dν S⁻¹))^(γν/2) at h
        simpa only [mul_assoc] using h)

end EffectiveDimension
