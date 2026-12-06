/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # One-sided slope chart bounds for annular Radon estimates -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric
open scoped ENNReal NNReal

/-- Coordinates for the planar slope chart, identifying the pair of real
coordinates with the Euclidean plane by a Borel equivalence. -/
noncomputable def oswBandPlane : (ℝ × ℝ) ≃ᵐ PlanePoint :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem oswBandPlane_preserving : MeasurePreserving oswBandPlane volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

private theorem oswBandPlane_norm_le (u t : ℝ) :
    ‖oswBandPlane (u,t)‖ ≤ |u|+|t| := by
  have hsq : ‖oswBandPlane (u,t)‖^2 = |u|^2+|t|^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two]
    change |u|^2 + |t|^2 = _
    rfl
  nlinarith [norm_nonneg (oswBandPlane (u,t)), abs_nonneg u, abs_nonneg t,
    mul_nonneg (abs_nonneg u) (abs_nonneg t)]

private theorem oswSlopeSubstitution (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    {t : ℝ} (ht : t ≠ 0) :
    (∫⁻ a : ℝ, F (t*a)) = ENNReal.ofReal |t⁻¹| * ∫⁻ u : ℝ, F u := by
  calc
    _ = ∫⁻ u, F u ∂Measure.map (fun a : ℝ => t • a) volume := by
      have hm : Measurable (fun a : ℝ => t • a) :=
        (show Continuous (fun a : ℝ => t * a) from continuous_const.mul continuous_id).measurable
      simpa only [smul_eq_mul] using (lintegral_map hF hm).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume ht, lintegral_smul_measure]
      simp only [Module.finrank_self, pow_one, smul_eq_mul]

/-- In a bounded slope window, the pullback of a nonnegative planar
spectral density by (a,t) ↦ (ta,t) on the band R≤|t|≤2R has integral
at most R⁻¹ times its mass in the corresponding enlarged frequency
ball. This separate estimate is used away from the zero-frequency band. -/
theorem lintegral_oswSlopeBand_le
    (F : PlanePoint → ℝ≥0∞) (hF : Measurable F)
    {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) :
    (∫⁻ t : ℝ in {t | R ≤ |t| ∧ |t| ≤ 2*R},
      ∫⁻ a : ℝ in Icc (-A) A, F (oswBandPlane (t*a,t))) ≤
      (ENNReal.ofReal R)⁻¹ * ∫⁻ z : PlanePoint in ball 0 (4*(A+1)*R), F z := by
  let T : Set ℝ := {t | R ≤ |t| ∧ |t| ≤ 2*R}
  let U : Set ℝ := Icc (-(2*A*R)) (2*A*R)
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hU : MeasurableSet U := measurableSet_Icc
  have hJ : Measurable (fun p : ℝ × ℝ => F (oswBandPlane p)) :=
    hF.comp oswBandPlane.measurable
  have hi (t : ℝ) (ht : t ∈ T) :
      (∫⁻ a : ℝ in Icc (-A) A, F (oswBandPlane (t*a,t))) ≤
        (ENNReal.ofReal R)⁻¹ * ∫⁻ u : ℝ in U, F (oswBandPlane (u,t)) := by
    have htR : R ≤ |t| := ht.1
    have htB : |t| ≤ 2*R := ht.2
    have ht0 : t ≠ 0 := abs_pos.mp (hR.trans_le htR)
    let J : ℝ → ℝ≥0∞ := U.indicator (fun u => F (oswBandPlane (u,t)))
    have hJm : Measurable J := (hJ.comp (measurable_id.prodMk measurable_const)).indicator hU
    have hpre : ∀ a ∈ Icc (-A) A, t*a ∈ U := by
      intro a ha
      apply abs_le.mp ?_
      rw [abs_mul]
      calc
        |t| * |a| ≤ (2*R)*A := mul_le_mul htB (abs_le.mpr ha) (abs_nonneg a) (by positivity)
        _ = 2*A*R := by ring
    calc
      _ = ∫⁻ a : ℝ in Icc (-A) A, J (t*a) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro a ha
        exact (indicator_of_mem (hpre a ha) (fun u => F (oswBandPlane (u,t)))).symm
      _ ≤ ∫⁻ a : ℝ, J (t*a) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal |t⁻¹| * ∫⁻ u : ℝ in U, F (oswBandPlane (u,t)) := by
        rw [oswSlopeSubstitution J hJm ht0]
        congr 1
        exact lintegral_indicator hU (fun u => F (oswBandPlane (u,t)))
      _ ≤ _ := by
        apply mul_le_mul' ?_ le_rfl
        rw [abs_inv, ← ENNReal.ofReal_inv_of_pos hR]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hR htR)
  calc
    _ ≤ ∫⁻ t in T, (ENNReal.ofReal R)⁻¹ * ∫⁻ u : ℝ in U, F (oswBandPlane (u,t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT] with t ht
      exact hi t ht
    _ = (ENNReal.ofReal R)⁻¹ * ∫⁻ p : ℝ × ℝ in U ×ˢ T, F (oswBandPlane p) := by
      rw [lintegral_const_mul _ ((hJ.lintegral_prod_left' (μ := volume.restrict U)))]
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact congrArg _ (lintegral_prod_symm _ hJ.aemeasurable).symm
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      let C := ball (0 : PlanePoint) (4*(A+1)*R)
      have hC : MeasurableSet C := isOpen_ball.measurableSet
      have hUC : U ×ˢ T ⊆ oswBandPlane ⁻¹' C := by
        rintro ⟨u,t⟩ hp
        have hu : |u| ≤ 2*A*R := abs_le.mpr hp.1
        have ht : |t| ≤ 2*R := hp.2.2
        change dist (oswBandPlane (u,t)) 0 < 4*(A+1)*R
        rw [dist_zero_right]
        have h := oswBandPlane_norm_le u t
        nlinarith [mul_nonneg hA hR.le]
      refine (lintegral_mono_set hUC).trans_eq ?_
      rw [← lintegral_indicator (oswBandPlane.measurable hC)]
      calc
        _ = ∫⁻ p : ℝ × ℝ, C.indicator F (oswBandPlane p) := by
          apply lintegral_congr
          intro p
          by_cases hp : oswBandPlane p ∈ C
          · exact (indicator_of_mem hp _).trans (indicator_of_mem hp _).symm
          · exact (indicator_of_notMem hp _).trans (indicator_of_notMem hp _).symm
        _ = ∫⁻ z : PlanePoint in C, F z := by
          rw [oswBandPlane_preserving.lintegral_comp (hF.indicator hC), lintegral_indicator hC]

end Kolmogorov.PointToSet
