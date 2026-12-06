/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWVerticalMultiplier
import EffectiveDimension.Distance.OSWSlopeBand
import EffectiveDimension.Distance.OSWFourierPairBound

/-! # Slope-coordinate Fourier densities -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric EffectiveDimension
open scoped ENNReal NNReal SchwartzMap

/-- The scaled multiplier of a planar spectrum in slope coordinates.
The order of the arguments is slope, then vertical frequency. -/
noncomputable def oswFourierDensity
    (H : 𝓢(ℝ, ℂ)) (φ : PlanePoint → ℂ) (δ a t : ℝ) : ℂ :=
  fourierMultiplierDensity H (fun p => φ (oswBandPlane (p.2 * p.1, p.2))) δ a t

private theorem oswFourierDensity_energy_factor
    (H : 𝓢(ℝ, ℂ)) (φ : PlanePoint → ℂ) (δ a t : ℝ) :
    ENNReal.ofReal (‖oswFourierDensity H φ δ a t‖^2) =
      ENNReal.ofReal (‖H (δ*t)‖^2) *
        ENNReal.ofReal (‖φ (oswBandPlane (t*a,t))‖^2) :=
  fourierMultiplierDensity_energy_factor H
    (fun p => φ (oswBandPlane (p.2 * p.1, p.2))) δ a t

private theorem lintegral_weighted_prod_le
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F)
    (W T : Set ℝ) (hT : MeasurableSet T) (b : ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (hb : ∀ t ∈ T, b t ≤ B) :
    (∫⁻ t : ℝ in T, ∫⁻ a : ℝ in W, b t * F (a,t)) ≤
      B * ∫⁻ t : ℝ in T, ∫⁻ a : ℝ in W, F (a,t) := by
  calc
    _ ≤ ∫⁻ t : ℝ in T, ∫⁻ a : ℝ in W, B * F (a,t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT] with t ht
      exact lintegral_mono fun a => mul_le_mul' (hb t ht) (le_refl (F (a,t)))
    _ = _ := by
      have h_eq (t : ℝ) : (∫⁻ a : ℝ in W, B * F (a,t)) =
          B * ∫⁻ a : ℝ in W, F (a,t) := by
        exact lintegral_const_mul B (hF.comp (measurable_id.prodMk measurable_const))
      simp only [h_eq]
      exact lintegral_const_mul B (hF.lintegral_prod_left' (μ := volume.restrict W))

private theorem measurable_oswPlanarEnergy (φ : PlanePoint → ℂ) (hφ : Measurable φ) :
    Measurable (fun z => ENNReal.ofReal (‖φ z‖^2)) := by
  exact (hφ.norm.pow_const 2).ennreal_ofReal

private theorem measurable_oswChartEnergy (F : PlanePoint → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ => F (oswBandPlane (p.2*p.1,p.2))) := by
  apply hF.comp
  apply oswBandPlane.measurable.comp
  exact (measurable_snd.mul measurable_fst).prodMk measurable_snd

/-- A uniform squared multiplier bound on one vertical-frequency
annulus factors out before applying the slope-chart estimate. -/
theorem lintegral_oswFourierDensity_annulus_le
    (H : 𝓢(ℝ, ℂ)) (φ : PlanePoint → ℂ) (hφ : Measurable φ)
    {δ A R : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (B : ℝ≥0∞)
    (hB : ∀ t : ℝ, R ≤ |t| → ENNReal.ofReal (‖H (δ*t)‖^2) ≤ B) :
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R}, ∫⁻ a : ℝ in Icc (-A) A,
      ENNReal.ofReal (‖oswFourierDensity H φ δ a t‖ ^ 2)) ≤
      B * ((ENNReal.ofReal R)⁻¹ * ∫⁻ z : PlanePoint in ball 0 (4*(A+1)*R),
        ENNReal.ofReal (‖φ z‖^2)) := by
  let T : Set ℝ := {t | R ≤ |t| ∧ |t| ≤ 2*R}
  let F : PlanePoint → ℝ≥0∞ := fun z => ENNReal.ofReal (‖φ z‖^2)
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hF : Measurable F := measurable_oswPlanarEnergy φ hφ
  simp only [oswFourierDensity_energy_factor]
  exact (lintegral_weighted_prod_le _ (measurable_oswChartEnergy F hF)
    (Icc (-A) A) T hT _ B (fun t ht => hB t ht.1)).trans
      (mul_le_mul' le_rfl (lintegral_oswSlopeBand_le F hF hR hA))

/-- A single nonzero frequency annulus satisfies both the Schwartz tail
bound and the chart's inverse-frequency loss. -/
theorem lintegral_oswFourierDensity_annulus_schwartz_le
    (H : 𝓢(ℝ, ℂ)) (φ : PlanePoint → ℂ) (hφ : Measurable φ)
    (k : ℕ) {δ A R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hA : 0 ≤ A) :
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R}, ∫⁻ a : ℝ in Icc (-A) A,
      ENNReal.ofReal (‖oswFourierDensity H φ δ a t‖ ^ 2)) ≤
      ENNReal.ofReal (((SchwartzMap.seminorm ℝ k 0) H / (δ*R)^k)^2) *
        ((ENNReal.ofReal R)⁻¹ * ∫⁻ z : PlanePoint in ball 0 (4*(A+1)*R),
          ENNReal.ofReal (‖φ z‖^2)) := by
  apply lintegral_oswFourierDensity_annulus_le H φ hφ hR hA
  intro t ht
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (fourierMultiplierDensity_multiplier_bound H k hδ hR ht) _)

/-- A characteristic-function spectrum with finite-scale pair
concentration gives a weighted annular estimate in slope coordinates. -/
theorem lintegral_oswFourierDensity_annulus_of_pairCorrelation
    (H : 𝓢(ℝ, ℂ)) (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    (k : ℕ) {D : ℝ≥0∞} {δ d A R γ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hA : 0 ≤ A)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hd : d ≤ (4*(A+1)*R)⁻¹)
    (hcor : ∀ r : ℝ, d ≤ r →
      (μ.prod μ) {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤
        D * (ENNReal.ofReal r)^γ) :
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R}, ∫⁻ a : ℝ in Icc (-A) A,
      ENNReal.ofReal (‖oswFourierDensity H (charFun μ) δ a t‖ ^ 2)) ≤
      ENNReal.ofReal (((SchwartzMap.seminorm ℝ k 0) H / (δ*R)^k)^2) *
        ((ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal (27*Real.exp 1*Real.pi) * D *
          ENNReal.ofReal (4*(A+1)*R)^(2-γ))) := by
  refine (lintegral_oswFourierDensity_annulus_schwartz_le H (charFun μ)
    measurable_charFun k hδ hR hA).trans ?_
  apply mul_le_mul' le_rfl
  apply mul_le_mul' le_rfl
  refine (lintegral_mono_set ball_subset_closedBall).trans ?_
  exact planar_lintegral_charFun_sq_closedBall_le_of_pairCorrelation μ hγ hγ₂
    (by positivity) hd hcor

end Kolmogorov.PointToSet
