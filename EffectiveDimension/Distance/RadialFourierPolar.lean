/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import EffectiveDimension.Distance.RadialDirectionStrip
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Kolmogorov.PointToSet
open Filter Set MeasureTheory
open scoped ENNReal NNReal
private noncomputable def pairPlane : (ℝ × ℝ) ≃ᵐ PlanePoint :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
private theorem pairPlane_preserving : MeasurePreserving pairPlane volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
private theorem pairPlane_polar (r θ : ℝ) :
    pairPlane (polarCoord.symm (r, θ)) = r • angularDirection θ := by
  ext i
  fin_cases i <;> rfl
private noncomputable def rightAngleLinear : PlanePoint →ₗ[ℝ] PlanePoint where
  toFun := radialRightAngle
  map_add' u v := by
    ext i
    fin_cases i <;> simp [radialRightAngle, PiLp.add_apply, add_comm]
  map_smul' a u := by
    ext i
    fin_cases i <;> simp [radialRightAngle, PiLp.smul_apply]
private noncomputable def rightAngleIso : PlanePoint ≃ₗᵢ[ℝ] PlanePoint :=
  LinearIsometryEquiv.ofSurjective
    ⟨rightAngleLinear, norm_radialRightAngle⟩ (by
      intro y
      refine ⟨-radialRightAngle y, ?_⟩
      change radialRightAngle (-radialRightAngle y) = y
      ext i
      fin_cases i <;> simp [radialRightAngle, PiLp.neg_apply])
private theorem rightAngle_preserving : MeasurePreserving radialRightAngle volume volume :=
  rightAngleIso.measurePreserving
private theorem lintegral_even_eq_two_mul_pos (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (he : ∀ x, F (-x) = F x) :
    (∫⁻ x : ℝ, F x) = 2 * ∫⁻ x in Ioi (0 : ℝ), F x := by
  have hu : Ioi (0 : ℝ) ∪ Iio 0 = ({0} : Set ℝ)ᶜ := by ext x; simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]; exact (or_comm.trans ne_iff_lt_or_gt.symm)
  have hd : Disjoint (Ioi (0 : ℝ)) (Iio 0) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge (le_of_lt (mem_Ioi.mp h₁))) (mem_Iio.mp h₂)
  have hv : (volume : Measure ℝ).restrict (Ioi 0 ∪ Iio 0) = volume := by
    rw [hu, Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    simp
  have hmp : ((volume : Measure ℝ).restrict (Ioi 0)).map (fun x => -x) = volume.restrict (Iio 0) := by
    have hneg : Measure.map (fun x : ℝ => -x) volume = volume :=
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.map_eq
    have hm : Measurable (fun x : ℝ => -x) := continuous_neg.measurable
    have heq : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    rw [← heq, ← Measure.restrict_map hm measurableSet_Iio, hneg]
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ) ∪ Iio 0, F x := by rw [hv]
    _ = (∫⁻ x in Ioi (0 : ℝ), F x) + ∫⁻ x in Iio (0 : ℝ), F x :=
      lintegral_union measurableSet_Iio hd
    _ = _ := by rw [← hmp, lintegral_map hF continuous_neg.measurable]; simp only [he, two_mul]

/-- The full-turn parametrization of both signs of a perpendicular line
covers planar spectral space twice, with the ordinary polar Jacobian. -/
theorem lintegral_angular_perpendicular_spectrum
    (G : PlanePoint → ℝ≥0∞) (hG : Measurable G) (hg : ∀ w, G (-w) = G w) (s : ℝ) :
    (∫⁻ e, ∫⁻ ξ : ℝ, G (ξ • radialRightAngle e) * (ENNReal.ofReal |ξ|) ^ (s-1) ∂(volume : Measure ℝ)
        ∂radialAngularMeasure) =
      2 * ∫⁻ w : PlanePoint, G w * (ENNReal.ofReal ‖w‖) ^ (s-2) := by
  let K : PlanePoint → ℝ≥0∞ := fun w => G w * (ENNReal.ofReal ‖w‖) ^ (s-2)
  have hK : Measurable K := hG.mul (ENNReal.continuous_rpow_const.measurable.comp
    (ENNReal.measurable_ofReal.comp continuous_norm.measurable))
  let F : PlanePoint → ℝ → ℝ≥0∞ := fun e ξ =>
    G (ξ • radialRightAngle e) * (ENNReal.ofReal |ξ|) ^ (s-1)
  have hF : Measurable (Function.uncurry F) := by
    apply Measurable.mul
    · exact hG.comp (measurable_snd.smul (continuous_radialRightAngle.measurable.comp measurable_fst))
    · exact ENNReal.continuous_rpow_const.measurable.comp
        (ENNReal.measurable_ofReal.comp (continuous_abs.comp continuous_snd).measurable)
  have hFsec (e : PlanePoint) : Measurable (F e) := by
    exact (hG.comp (measurable_id.smul measurable_const)).mul
      (ENNReal.continuous_rpow_const.measurable.comp
        (ENNReal.measurable_ofReal.comp continuous_abs.measurable))
  have hFm : Measurable (fun e => ∫⁻ ξ : ℝ, F e ξ) := hF.lintegral_prod_right'
  change (∫⁻ e, ∫⁻ ξ : ℝ, F e ξ ∂(volume : Measure ℝ) ∂radialAngularMeasure) = _
  rw [radialAngularMeasure, lintegral_map hFm continuous_angularDirection.measurable]
  have heven (e : PlanePoint) : ∀ ξ, F e (-ξ) = F e ξ := by
    intro ξ
    simp [F, neg_smul, hg]
  have hsplit : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ξ : ℝ, F (angularDirection θ) ξ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, 2 * ∫⁻ ξ in Ioi (0 : ℝ), F (angularDirection θ) ξ :=
    lintegral_congr fun θ => lintegral_even_eq_two_mul_pos _ (hFsec _) (heven _)
  rw [hsplit, lintegral_const_mul' _ _ (by simp)]
  congr 1
  change _ = ∫⁻ w, K w
  rw [← rightAngle_preserving.lintegral_comp hK]
  have hm : Measurable (fun w => K (radialRightAngle w)) := hK.comp continuous_radialRightAngle.measurable
  rw [← pairPlane_preserving.lintegral_comp hm, ← lintegral_comp_polarCoord_symm]
  have hpoint : (∫⁻ z : ℝ × ℝ in polarCoord.target,
      ENNReal.ofReal z.1 • K (radialRightAngle (pairPlane (polarCoord.symm z)))) =
      ∫⁻ z : ℝ × ℝ in polarCoord.target, F (angularDirection z.2) z.1 := by
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    dsimp only
    rw [pairPlane_polar, smul_eq_mul]
    change ENNReal.ofReal r * (G (radialRightAngle (r • angularDirection θ)) *
      (ENNReal.ofReal ‖radialRightAngle (r • angularDirection θ)‖) ^ (s-2)) = _
    rw [norm_radialRightAngle, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      norm_angularDirection, mul_one]
    have hcomm : radialRightAngle (r • angularDirection θ) = r • radialRightAngle (angularDirection θ) :=
      rightAngleLinear.map_smul r _
    rw [hcomm, mul_left_comm]
    nth_rw 1 [← ENNReal.rpow_one (ENNReal.ofReal r)]
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    change _ = G (r • radialRightAngle (angularDirection θ)) * (ENNReal.ofReal |r|) ^ (s-1)
    rw [abs_of_pos hr, show 1 + (s-2) = s-1 by ring]
  rw [hpoint, polarCoord_target]
  change _ = ∫⁻ z : ℝ × ℝ in _, _ ∂(volume : Measure ℝ).prod (volume : Measure ℝ)
  rw [← Measure.prod_restrict]
  symm
  apply lintegral_prod_symm'
  exact hF.comp ((continuous_angularDirection.measurable.comp measurable_snd).prodMk measurable_fst)
end Kolmogorov.PointToSet
