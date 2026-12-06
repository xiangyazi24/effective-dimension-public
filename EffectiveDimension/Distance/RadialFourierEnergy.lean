/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialFourierPolar
import EffectiveDimension.Distance.RieszFourierEnergy

namespace Kolmogorov.PointToSet
open MeasureTheory Set
open scoped ENNReal
/-- The full angular spectral mass is bounded by the actual planar Riesz energy. -/
theorem exists_angular_charFun_spectrum_bound (s : ℝ) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (μ : Measure PlanePoint) [IsFiniteMeasure μ],
      (∫⁻ e, ∫⁻ ξ : ℝ,
        ENNReal.ofReal (‖charFun μ ((2 * Real.pi * ξ) • radialRightAngle e)‖ ^ 2) *
          (ENNReal.ofReal |ξ|) ^ (s-1) ∂(volume : Measure ℝ) ∂radialAngularMeasure) ≤
        B * ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖) ^ (-s) ∂(μ.prod μ) := by
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let C := ENNReal.ofReal (Real.pi ^ (2/2 : ℝ) * Real.Gamma (s/2) * 4^(s/2))
  let D := ENNReal.ofReal (Real.Gamma ((2-s)/2))
  let M := (ENNReal.ofReal k) ^ (-s)
  have hD : 0 < D := ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hs₂)))
  have hDtop : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : M < ⊤ := by
    dsimp only [M]
    rw [ENNReal.ofReal_rpow_of_pos hk]
    exact ENNReal.ofReal_lt_top
  refine ⟨2 * (D⁻¹ * C * M), ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hD) ENNReal.ofReal_lt_top) hM), ?_⟩
  intro μ _
  let d : PlanePoint → PlanePoint := fun x => k • x
  have hdm : Measurable d := by dsimp only [d]; fun_prop
  let μ' := μ.map d
  have : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μ d
  let G : PlanePoint → ℝ≥0∞ := fun w => ENNReal.ofReal (‖charFun μ' w‖^2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_charFun.norm.pow_const 2)
  have heven (w : PlanePoint) : G (-w) = G w := by simp [G, charFun_neg]
  have hh := lintegral_angular_perpendicular_spectrum G hG heven s
  have hchar (e : PlanePoint) (ξ : ℝ) :
      G (ξ • radialRightAngle e) = ENNReal.ofReal (‖charFun μ ((k*ξ) • radialRightAngle e)‖^2) := by
    dsimp only [G,μ',d]
    rw [charFun_map_smul, smul_smul]
  simp_rw [hchar] at hh
  rw [hh]
  have hscale :
      (∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-s) ∂(μ'.prod μ')) =
        M * ∫⁻ z : PlanePoint × PlanePoint, (ENNReal.ofReal ‖z.1-z.2‖)^(-s) ∂(μ.prod μ) := by
    have hm : Measurable (fun z : PlanePoint × PlanePoint => (ENNReal.ofReal ‖z.1-z.2‖)^(-s)) :=
      ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp
        (continuous_fst.sub continuous_snd).norm.measurable)
    unfold μ'
    rw [Measure.map_prod_map μ μ hdm hdm, lintegral_map hm (hdm.prodMap hdm),
      ← lintegral_const_mul' _ _ hM.ne]
    apply lintegral_congr
    intro z
    dsimp only [d, Prod.map]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk, ENNReal.ofReal_mul hk.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  have hdim : Module.finrank ℝ PlanePoint = 2 := by simp [PlanePoint]
  have hidentity := rieszPairEnergy_charFun_identity μ' s hs (by simpa [hdim] using hs₂)
  rw [hdim, hscale] at hidentity
  change C * (M * _) = D * (∫⁻ w, G w * (ENNReal.ofReal ‖w‖) ^ (s-2)) at hidentity
  have eq := congrArg (fun w : ℝ≥0∞ => D⁻¹ * w) hidentity
  change _ = D⁻¹ * (D * _) at eq
  rw [← mul_assoc D⁻¹ D, ENNReal.inv_mul_cancel hD.ne' hDtop, one_mul] at eq
  rw [← eq]
  exact le_of_eq (by ac_rfl)
end Kolmogorov.PointToSet
