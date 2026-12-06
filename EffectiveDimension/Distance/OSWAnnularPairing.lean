/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWPhysicalAnnulus
import EffectiveDimension.Distance.OSWPointSpectrum
import EffectiveDimension.Distance.OSWFrequencyCauchySchwarz

/-! # Frequency pairing on the translated kernel's annular support -/

namespace EffectiveDimension

open MeasureTheory Set Metric Kolmogorov.PointToSet
open scoped ENNReal SchwartzMap FourierTransform

/-- Annulus in the physical vertical frequency coordinate. -/
def lineFrequencyAnnulus (S : ℝ) : Set (ℝ × ℝ) :=
  {f | S ≤ |f.2| ∧ |f.2| ≤ 2*S}

private theorem measurableSet_lineFrequencyAnnulus (S : ℝ) :
    MeasurableSet (lineFrequencyAnnulus S) :=
  (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd)).inter
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)

/-- The finite frequency box of the annular kernel. -/
def lineFrequencyAnnulusBox (S X U : ℝ) : Set (ℝ × ℝ) :=
  lineFrequencyAnnulus S ∩ {f | |f.1| ≤ X+2*S*U}

private theorem measurableSet_lineFrequencyAnnulusBox (S X U : ℝ) :
    MeasurableSet (lineFrequencyAnnulusBox S X U) :=
  (measurableSet_lineFrequencyAnnulus S).inter
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)

/-- The translated kernel vanishes outside the horizontal box on the
annulus, provided the line slopes and the horizontal cutoff are bounded. -/
theorem lineFrequencyKernel_eq_zero_of_annulusBox
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) {S X U : ℝ}
    (hν : ∀ᵐ x ∂ν, |x.1| ≤ U)
    (hK : ∀ ξ : ℝ, X < |ξ| → K ξ = 0)
    {f : ℝ × ℝ} (hf : f ∈ lineFrequencyAnnulus S)
    (hbox : f ∉ lineFrequencyAnnulusBox S X U) :
    lineFrequencyKernel m K ν f = 0 := by
  have hout : X+2*S*U < |f.1| := lt_of_not_ge (fun h => hbox ⟨hf,h⟩)
  unfold lineFrequencyKernel
  have hz : (∫ x : ℝ × ℝ, K (f.1-f.2*x.1) * lineFrequencyPhase f.2 x.2 ∂ν) = 0 := by
    rw [← integral_zero (G := ℂ) (α := ℝ × ℝ) (μ := ν)]
    apply integral_congr_ae
    filter_upwards [hν] with x hx
    have hy : |f.2*x.1| ≤ 2*S*U := by
      rw [abs_mul]
      exact mul_le_mul hf.2 hx (abs_nonneg _) ((abs_nonneg _).trans hf.2)
    have ht := abs_add_le (f.1-f.2*x.1) (f.2*x.1)
    rw [sub_add_cancel] at ht
    rw [hK _ (by linarith), zero_mul]
  rw [hz, mul_zero]

private theorem norm_oswBandPlane_le (f : ℝ × ℝ) :
    ‖oswBandPlane f‖ ≤ |f.1|+|f.2| := by
  have hs : ‖oswBandPlane f‖^2 = |f.1|^2+|f.2|^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two]
    rfl
  nlinarith [norm_nonneg (oswBandPlane f), abs_nonneg f.1, abs_nonneg f.2,
    mul_nonneg (abs_nonneg f.1) (abs_nonneg f.2)]

/-- The support box fits inside the Euclidean characteristic-function ball. -/
theorem lineFrequencyAnnulusBox_subset_chartBall (S X U : ℝ) :
    lineFrequencyAnnulusBox S X U ⊆
      (fun f => (2*Real.pi) • oswBandPlane f) ⁻¹'
        closedBall 0 (2*Real.pi*(X+2*S*U+2*S)) := by
  intro f hf
  change dist ((2*Real.pi) • oswBandPlane f) 0 ≤ 2*Real.pi*(X+2*S*U+2*S)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_left ((norm_oswBandPlane_le f).trans (add_le_add hf.2 hf.1.2))
    (by positivity)

/-- The pairing on the whole vertical annulus obeys Cauchy–Schwarz using
line energy on the annulus and point energy only on the chart ball. -/
theorem lintegral_norm_lineKernelPairing_annulus_le_energies
    (m K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S X U : ℝ} (hν : ∀ᵐ x ∂ν, |x.1| ≤ U)
    (hK : ∀ ξ : ℝ, X < |ξ| → K ξ = 0) :
    (∫⁻ f : ℝ × ℝ in lineFrequencyAnnulus S,
      ENNReal.ofReal ‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖) ≤
      (∫⁻ τ : ℝ in {τ | S ≤ |τ| ∧ |τ| ≤ 2*S}, ∫⁻ ξ : ℝ,
        ENNReal.ofReal (‖lineFrequencyKernel m K ν (ξ,τ)‖^2))^(1/2 : ℝ) *
      (∫⁻ f : ℝ × ℝ in (fun f => (2*Real.pi) • oswBandPlane f) ⁻¹'
        closedBall 0 (2*Real.pi*(X+2*S*U+2*S)),
        ENNReal.ofReal (‖lineKernelPointSpectrum μ f‖^2))^(1/2 : ℝ) := by
  let T := lineFrequencyAnnulus S
  let W := lineFrequencyAnnulusBox S X U
  let G := lineFrequencyKernel m K ν
  let P := lineKernelPointSpectrum μ
  have hG : Measurable G := measurable_lineFrequencyKernel m K ν
  have hP : Measurable P := by
    unfold P
    rw [show lineKernelPointSpectrum μ = fun f =>
      charFun (μ.map oswBandPlane) ((2*Real.pi) • oswBandPlane f) from
        funext (lineKernelPointSpectrum_eq_charFun μ)]
    exact measurable_charFun.comp ((by fun_prop :
      Continuous (fun z : PlanePoint => (2*Real.pi) • z)).measurable.comp oswBandPlane.measurable)
  have henergy :
      (∫⁻ f in T, ENNReal.ofReal (‖G f‖^2)) =
        ∫⁻ τ : ℝ in {τ | S ≤ |τ| ∧ |τ| ≤ 2*S}, ∫⁻ ξ : ℝ,
          ENNReal.ofReal (‖G (ξ,τ)‖^2) := by
    have hT : T = (univ : Set ℝ) ×ˢ {τ | S ≤ |τ| ∧ |τ| ≤ 2*S} := by
      ext f
      simp [T, lineFrequencyAnnulus]
    rw [hT, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact lintegral_prod_symm' _ (hG.norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ f in W, ENNReal.ofReal ‖G f * P f‖ := by
      rw [← lintegral_indicator (measurableSet_lineFrequencyAnnulus S),
        ← lintegral_indicator (measurableSet_lineFrequencyAnnulusBox S X U)]
      apply lintegral_congr
      intro f
      by_cases hf : f ∈ W
      · have hfT : f ∈ T := hf.1
        rw [indicator_of_mem hfT, indicator_of_mem hf]
      · rw [indicator_of_notMem hf]
        by_cases ht : f ∈ T
        · rw [indicator_of_mem ht, lineFrequencyKernel_eq_zero_of_annulusBox m K ν hν hK ht hf]
          simp
        · rw [indicator_of_notMem ht]
    _ ≤ _ := by
      refine (lintegral_norm_frequencyPairing_le W G P hG hP).trans (mul_le_mul' ?_ ?_)
      · rw [← henergy]
        exact ENNReal.rpow_le_rpow (lintegral_mono_set inter_subset_left) (by norm_num)
      · exact ENNReal.rpow_le_rpow
          (lintegral_mono_set (lineFrequencyAnnulusBox_subset_chartBall S X U)) (by norm_num)

/-- Actual annular kernel pairing with both pair correlations clamped at
their specified resolutions. The point ball radius includes the translation
of the horizontal support across the annulus. -/
theorem lintegral_norm_lineKernelPairing_annulus_le_atResolution
    (m K : 𝓢(ℝ, ℂ)) (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S X U dμ dν γμ γν : ℝ} {Dμ Dν B : ℝ≥0∞}
    (hS : 0 < S) (hX : 0 ≤ X) (hU : 0 ≤ U)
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
    let R := 2*Real.pi*S
    let Q := 2*Real.pi*(X+2*S*U+2*S)
    let G : 𝓢(ℝ, ℂ) := 𝓕⁻ K
    let C := ENNReal.ofReal ((max ((SchwartzMap.seminorm ℝ 0 0) G)
      ((SchwartzMap.seminorm ℝ 2 0) G))^2)
    (∫⁻ f : ℝ × ℝ in lineFrequencyAnnulus S,
      ENNReal.ofReal ‖lineFrequencyKernel m K ν f * lineKernelPointSpectrum μ f‖) ≤
      (ENNReal.ofReal ((2*Real.pi)⁻¹) * (B * (32 * C *
        (ENNReal.ofReal (64*(27*Real.exp 1*Real.pi)) * Dν *
          ENNReal.ofReal R * (ENNReal.ofReal (max dν R⁻¹))^γν))))^(1/2 : ℝ) *
      (ENNReal.ofReal (|(2*Real.pi)⁻¹|^2) *
        (ENNReal.ofReal (27*Real.exp 1*Real.pi) * Dμ * ENNReal.ofReal (Q^2) *
          (ENNReal.ofReal (max dμ Q⁻¹))^γμ))^(1/2 : ℝ) := by
  dsimp only
  refine (lintegral_norm_lineKernelPairing_annulus_le_energies m K μ ν hslopes hK).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  · exact lintegral_sq_norm_lineFrequencyKernel_physicalAnnulus_le_atResolution
      m K ν hν0 hν2 hS hB hν
  · exact lintegral_lineKernelPointSpectrum_sq_onBall_le_atResolution
      μ hμ0 hμ2 (by positivity) hμ

end EffectiveDimension
