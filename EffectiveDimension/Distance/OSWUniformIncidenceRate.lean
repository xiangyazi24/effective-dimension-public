/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWCompactFrequencyPairing
import EffectiveDimension.Distance.OSWLowFrequency
import EffectiveDimension.Distance.OSWTubeIncidence

/-! # Uniform positive-growth tube-incidence estimate -/

namespace EffectiveDimension

open MeasureTheory Set Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

private theorem seminorm_lineSchwartzDilation_le (H : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : δ ≠ 0) :
    (SchwartzMap.seminorm ℝ 0 0) (lineSchwartzDilation H hδ) ≤
      (SchwartzMap.seminorm ℝ 0 0) H := by
  apply SchwartzMap.seminorm_le_bound ℝ 0 0 _ (apply_nonneg _ _)
  intro x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, lineSchwartzDilation_apply]
  exact SchwartzMap.norm_le_seminorm ℝ H _

private theorem compactPower_mul_scale_le {δ T b : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hb : 0 < b) :
    ENNReal.ofReal δ * ENNReal.ofReal (((2 * max 1 (T/δ))^b) / ((2:ℝ)^b-1)) ≤
      ENNReal.ofReal (((2 * max 1 T)^b) / ((2:ℝ)^b-1)) *
        ENNReal.ofReal (δ^(1-b)) := by
  have hd : 0 < (2:ℝ)^b-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hb)
  have ha : max 1 (T/δ) ≤ max 1 T / δ := by
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_right (max_le
      (by rw [le_div_iff₀ hδ, one_mul]; exact hδ₁.trans (le_max_left _ _))
      (div_le_div_of_nonneg_right (le_max_right _ _) hδ.le)) hδ.le).trans_eq
      (div_mul_cancel₀ _ hδ.ne')
  have hh : (2*max 1 (T/δ))^b ≤ (2*max 1 T/δ)^b := by
    apply Real.rpow_le_rpow (by positivity) _ hb.le
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  rw [← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul (div_nonneg (by positivity) hd.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ δ * ((2*max 1 T/δ)^b / ((2:ℝ)^b-1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hd.le) hδ.le
    _ = _ := by
      rw [Real.div_rpow (by positivity) hδ.le, Real.rpow_sub hδ, Real.rpow_one]
      ring

/-- Compact multiplier and bounded line slopes yield an explicit full
pairing estimate. The shell constant is fixed before the dilation scale and
resolutions are chosen. The low-band integral is left in its exact form. -/
theorem exists_uniform_lineFrequencyPairing_compactPowerBound
    (H K : 𝓢(ℝ, ℂ))
    {T X U γμ γν : ℝ} {Dμ Dν : ℝ≥0∞}
    (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hμ0 : 0 ≤ γμ) (hμ2 : γμ ≤ 2) (hν0 : 0 ≤ γν) (hν2 : γν ≤ 2)
    (hK : ∀ ξ : ℝ, X < |ξ| → K ξ = 0)
    (hH : ∀ t : ℝ, T < |t| → H t = 0) (hb : 0 < 3/2-γμ/2-γν/2) :
    ∃ C : ℝ≥0∞, (Dμ < ⊤ → Dν < ⊤ → C < ⊤) ∧
      ∀ (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        (∀ᵐ x ∂ν, |x.1| ≤ U) →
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
  · intro μ ν _ _ hslopes δ dμ dν hδ hdμ hdν hμ hν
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


/-- For compact positive majorants, the vertical-residual tube incidence
is bounded by the scale power with exponent (γμ+γν−1)/2, when γμ+γν<3 and the two Fourier
resolution floors are no larger than δ/T. -/
theorem exists_uniform_lineTubeEvent_measure_le_rate_of_cutoffs
    (H K : 𝓢(ℝ, ℂ))
    {T X U A γμ γν Mμ Mν : ℝ} {Dμ Dν : ℝ≥0∞} (hDμ : Dμ < ⊤) (hDν : Dν < ⊤)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hMμ : 0 ≤ Mμ) (hμ0 : 0 ≤ γμ) (hμ2 : γμ ≤ 2)
    (hν0 : 0 ≤ γν) (hν2 : γν ≤ 2) (hb : 0 < 3/2-γμ/2-γν/2)
    (hK : ∀ ξ : ℝ, X < |ξ| → K ξ = 0) (hH : ∀ t : ℝ, T < |t| → H t = 0)
    (hKim : ∀ a : ℝ, ((𝓕⁻ K : 𝓢(ℝ, ℂ)) a).im = 0)
    (hKpos : ∀ a : ℝ, 0 ≤ ((𝓕⁻ K : 𝓢(ℝ, ℂ)) a).re)
    (hKone : ∀ a : ℝ, |a| ≤ A → 1 ≤ ((𝓕⁻ K : 𝓢(ℝ, ℂ)) a).re)
    (hHpos : ∀ r : ℝ, 0 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) r).re)
    (hHone : ∀ r : ℝ, |r| ≤ 1 → 1 ≤ ((𝓕⁻ H : 𝓢(ℝ, ℂ)) r).re) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ.real univ ≤ Mμ → ν.real univ ≤ Mν → (∀ᵐ x ∂ν, |x.1| ≤ U) →
      ∀ {δ dμ dν : ℝ}, 0 < δ → δ ≤ 1 →
      dμ ≤ (T/δ)⁻¹ → dν ≤ (T/δ)⁻¹ →
      (∀ r : ℝ, dμ ≤ r → ((μ.map oswBandPlane).prod (μ.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dμ * (ENNReal.ofReal r)^γμ) →
      (∀ r : ℝ, dν ≤ r → ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dν * (ENNReal.ofReal r)^γν) →
      (μ.prod ν) (lineTubeEvent A δ) ≤ C * ENNReal.ofReal (δ^((γμ+γν-1)/2)) := by
  obtain ⟨C, hC, hbig⟩ := exists_uniform_lineFrequencyPairing_compactPowerBound H K
    (Dμ := Dμ) (Dν := Dν) hX hU hμ0 hμ2 hν0 hν2 hK hH hb
  let J := ENNReal.ofReal 2 *
    ENNReal.ofReal (Mμ * (SchwartzMap.seminorm ℝ 0 0) H *
      (Mν * ∫ ξ : ℝ, ‖K ξ‖))
  let b := 3/2-γμ/2-γν/2
  let M := ENNReal.ofReal (((2 * max 1 T)^b) / ((2:ℝ)^b-1))
  refine ⟨J+C*M, ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top (hC hDμ hDν) ENNReal.ofReal_lt_top
  · intro μ ν _ _ hmμ hmν hslopes δ dμ dν hδ hδ₁ hdμ hdν hμ hν
    let m := lineSchwartzDilation H hδ.ne'
    let F := fun f : ℝ × ℝ => ‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖
    have hF : Integrable F := by
      refine (integrable_lineFrequencyKernel m K ν).norm.const_mul (μ.real univ) |>.mono' ?_ ?_
      · exact (((measurable_lineFrequencyKernel m K ν).mul
          (measurable_lineKernelPointSpectrum μ)).norm).aestronglyMeasurable
      · exact ae_of_all _ fun f => by
          change ‖‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_lineKernelPointSpectrum_le_mass μ f) (norm_nonneg _)
    have hlow : (∫⁻ f in {f : ℝ × ℝ | |f.2| ≤ 1}, ENNReal.ofReal (F f)) ≤ J := by
      refine (lintegral_norm_lineFrequencyPairing_lowBand_le m K μ ν (S := 1)).trans ?_
      rw [mul_one]
      apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have hnn : 0 ≤ ∫ ξ : ℝ, ‖K ξ‖ := integral_nonneg fun _ => norm_nonneg _
      exact mul_le_mul
        (mul_le_mul hmμ (seminorm_lineSchwartzDilation_le H hδ.ne') (apply_nonneg _ _) hMμ)
        (mul_le_mul_of_nonneg_right hmν hnn) (mul_nonneg measureReal_nonneg hnn)
        (mul_nonneg hMμ (apply_nonneg _ _))
    have htube := lineTubeEvent_measureReal_le_frequencyPairing H K μ ν hδ
      hKim hKpos hKone hHpos hHone
    have htube' : (μ.prod ν) (lineTubeEvent A δ) ≤ ENNReal.ofReal δ * ∫⁻ f, ENNReal.ofReal (F f) := by
      have h := ENNReal.ofReal_le_ofReal htube
      rw [ofReal_measureReal, ENNReal.ofReal_mul hδ.le,
        ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun f => norm_nonneg _)] at h
      exact h
    have hgrowth := hbig μ ν hslopes hδ hdμ hdν hμ hν
    have hδpow : ENNReal.ofReal δ ≤ ENNReal.ofReal (δ^(1-b)) :=
      ENNReal.ofReal_le_ofReal (by
        calc
          δ = δ^(1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ δ^(1-b) := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by dsimp [b]; linarith))
    calc
      _ ≤ ENNReal.ofReal δ * (J + C * ENNReal.ofReal (((2 * max 1 (T/δ))^b) / ((2:ℝ)^b-1))) :=
        htube'.trans (mul_le_mul' le_rfl (hgrowth.trans (add_le_add hlow le_rfl)))
      _ ≤ (J+C*M) * ENNReal.ofReal (δ^(1-b)) := by
        rw [mul_add, add_mul, mul_comm (ENNReal.ofReal δ) J,
          mul_left_comm (ENNReal.ofReal δ) C, mul_assoc C]
        exact add_le_add (mul_le_mul' le_rfl hδpow)
          (mul_le_mul' le_rfl (compactPower_mul_scale_le hδ hδ₁ hb))
      _ = _ := by
        have he : 1-b = (γμ+γν-1)/2 := by dsimp [b]; ring
        rw [he]

/-- Choose the compact frequency cutoffs using the horizontal window and
the unit residual interval. The estimate is uniform in the dilation and
resolution parameters once those cutoffs have been chosen. -/
theorem exists_uniform_lineTubeEvent_measure_le_rate
    {U A γμ γν Mμ Mν : ℝ} {Dμ Dν : ℝ≥0∞} (hDμ : Dμ < ⊤) (hDν : Dν < ⊤)
    (hU : 0 ≤ U) (hMμ : 0 ≤ Mμ) (hμ0 : 0 ≤ γμ) (hμ2 : γμ ≤ 2)
    (hν0 : 0 ≤ γν) (hν2 : γν ≤ 2) (hb : 0 < 3/2-γμ/2-γν/2)
    :
    ∃ T : ℝ, 0 < T ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ.real univ ≤ Mμ → ν.real univ ≤ Mν → (∀ᵐ x ∂ν, |x.1| ≤ U) →
      ∀ {δ dμ dν : ℝ}, 0 < δ → δ ≤ 1 →
      dμ ≤ (T/δ)⁻¹ → dν ≤ (T/δ)⁻¹ →
      (∀ r : ℝ, dμ ≤ r → ((μ.map oswBandPlane).prod (μ.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dμ * (ENNReal.ofReal r)^γμ) →
      (∀ r : ℝ, dν ≤ r → ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dν * (ENNReal.ofReal r)^γν) →
      (μ.prod ν) (lineTubeEvent A δ) ≤ C * ENNReal.ofReal (δ^((γμ+γν-1)/2)) := by
  obtain ⟨H, T, hT, hH, _, hHpos, hHone⟩ := exists_bandlimited_interval_majorant 1
  obtain ⟨K, X, hX, hK, hKim, hKpos, hKone⟩ := exists_bandlimited_interval_majorant A
  exact ⟨T, hT, exists_uniform_lineTubeEvent_measure_le_rate_of_cutoffs H K hDμ hDν
    hX.le hU hMμ hμ0 hμ2 hν0 hν2 hb (fun ξ h => hK ξ h.le) (fun t h => hH t h.le)
    hKim hKpos hKone hHpos hHone⟩

end EffectiveDimension
