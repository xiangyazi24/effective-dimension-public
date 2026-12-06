/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProjectedFourierDensity
import EffectiveDimension.Distance.RadialPolarProjection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal Topology FourierTransform BoundedContinuousFunction InnerProductSpace RealInnerProductSpace NNReal

private theorem norm_frame_sq {e : PlanePoint} (he : ‖e‖ = 1) (r t : ℝ) :
    ‖r • e + t • radialRightAngle e‖ ^ (2 : ℕ) = r^2 + t^2 := by
  have hz : ⟪e, radialRightAngle e⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, radialRightAngle, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hz,
    norm_smul, norm_smul, norm_radialRightAngle, he]
  simp [Real.norm_eq_abs, sq_abs]

/-- A bounded continuous compactly supported density with quadratic
characteristic-function decay has the required scalar Fourier regularity. -/
theorem projected_fourier_regularity_of_charFun_decay
    (f : PlanePoint →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (R : ℝ) (hR : 0 < R)
    (hSupp : ∀ x, R ≤ ‖x‖ → f x = 0)
    (μ : Measure PlanePoint) (hμ : μ = (volume : Measure PlanePoint).withDensity
        (fun x => ENNReal.ofReal (f x)))
    (A : ℝ) (_hA : 0 ≤ A) (hDecay : ∀ w, ‖charFun μ w‖ ≤ A * (1 + ‖w‖^2)⁻¹)
    (e : PlanePoint) (he : ‖e‖ = 1) :
    ∃ h : ℝ →ᵇ ℝ, (∀ t : ℝ, 0 ≤ h t) ∧
      (∀ t, ENNReal.ofReal (h t) = radialProjectedDensity e (fun x => ENNReal.ofReal (f x)) t) ∧
      Integrable (fun t => (h t : ℂ)) ∧ Integrable (𝓕 (fun t => (h t : ℂ))) := by
  let F (t r : ℝ) := f (r • e + t • radialRightAngle e)
  have hFcont (t : ℝ) : Continuous (F t) := by dsimp [F]; fun_prop
  have hFsub (t : ℝ) {r : ℝ} (hr : r ∉ Ioc (-R) R) : F t r = 0 := by
    apply hSupp
    have hr' : R ≤ |r| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hr
      rcases hr with hh | hh
      · exact (le_neg_of_le_neg hh).trans (neg_le_abs r)
      · exact hh.le.trans (le_abs_self r)
    have h2 := norm_frame_sq he r t
    rw [← sq_abs r] at h2
    nlinarith [abs_nonneg r, norm_nonneg (r • e + t • radialRightAngle e), sq_nonneg t,
      mul_nonneg (sub_nonneg.mpr hr') (by positivity : 0 ≤ |r|+R)]
  have hFtZero (r t : ℝ) (ht : R ≤ |t|) : F t r = 0 := by
    apply hSupp
    have h2 := norm_frame_sq he r t
    nth_rw 1 [← sq_abs t] at h2
    nlinarith [abs_nonneg t, norm_nonneg (r • e + t • radialRightAngle e), sq_nonneg r,
      mul_nonneg (sub_nonneg.mpr ht) (by positivity : 0 ≤ |t|+R)]
  have hFi (t : ℝ) : Integrable (F t) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := Ioc (-R) R) (f := F t) ?_).mp
    · exact Integrable.of_bound (hFcont t).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun r => f.norm_coe_le_norm _)
    · intro x hx
      by_contra hn
      exact hx (hFsub t hn)
  let H : ℝ → ℝ := fun t => ∫ r : ℝ, F t r
  have hHi (t : ℝ) : H t = ∫ r in -R..R, F t r := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => hFsub t)).symm
  have hHcont : Continuous H := by
    simp_rw [show H = (fun t => ∫ r in -R..R, F t r) from funext hHi]
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => ‖f‖)
    · exact fun t => (hFcont t).aestronglyMeasurable
    · exact fun _ => Filter.Eventually.of_forall fun _ _ => f.norm_coe_le_norm _
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun r _ => ?_
      dsimp [F]
      fun_prop
  have hHbound (t : ℝ) : ‖H t‖ ≤ (2*R) * ‖f‖ := by
    have hMeas : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (-R) R)) :=
      inferInstance
    change ‖∫ r, F t r‖ ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => hFsub t)]
    apply (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      f.norm_coe_le_norm _)).trans_eq
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  let h : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup H hHcont _ hHbound
  have hnon (t : ℝ) : 0 ≤ h t := integral_nonneg fun r => hf _
  have hden (t : ℝ) : ENNReal.ofReal (h t) =
      radialProjectedDensity e (fun x => ENNReal.ofReal (f x)) t :=
    ofReal_integral_eq_lintegral_ofReal (hFi t) (Filter.Eventually.of_forall fun r => hf _)
  have hCcont : Continuous (fun t => (h t : ℂ)) :=
    Complex.continuous_ofReal.comp h.continuous
  have hCC : HasCompactSupport (fun t => (h t : ℂ)) := by
    apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hn
    have ha : R ≤ |t| := by
      simp only [mem_Icc, not_and_or, not_le] at hn
      rcases hn with h₁ | h₂
      · exact (le_of_lt (lt_neg_of_lt_neg h₁)).trans (neg_le_abs _)
      · exact h₂.le.trans (le_abs_self _)
    apply ht
    change (↑(∫ r, F t r) : ℂ) = 0
    simp [hFtZero _ _ ha]
  refine ⟨h, hnon, hden, hCcont.integrable_of_hasCompactSupport hCC, ?_⟩
  have hpush : ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h t))) =
        μ.map (radialOrthogonalScalar e) := by
    rw [hμ, radialOrthogonalScalar_map_density e he _
      (show Measurable (fun x => ENNReal.ofReal (f x)) from
        ENNReal.measurable_ofReal.comp f.continuous.measurable)]
    congr 1
    funext t
    exact hden t
  have hFreq (ξ : ℝ) :
      (𝓕 (fun t => (h t : ℂ))) ξ = charFun μ ((-(2 * Real.pi * ξ)) • radialRightAngle e) := by
    rw [fourier_of_nonnegative_density_eq_charFun h hnon ξ, hpush,
      charFun_radialOrthogonalScalar_map]
  have hp (ξ : ℝ) : ‖(-(2 * Real.pi * ξ)) • radialRightAngle e‖^2 = (2 * Real.pi * ξ)^2 := by
    rw [norm_smul, norm_radialRightAngle, he, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
  have hμfin : IsFiniteMeasure μ := by
    rw [hμ]
    have hfc : HasCompactSupport (f : PlanePoint → ℝ) := by
      apply (isCompact_closedBall (0 : PlanePoint) R).of_isClosed_subset isClosed_closure
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      by_contra hn
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hn
      exact hx (hSupp x hn.le)
    exact isFiniteMeasure_withDensity_ofReal (f.continuous.integrable_of_hasCompactSupport hfc).2
  have hmeas : Measurable (𝓕 (fun t => (h t : ℂ))) := by
    rw [show (𝓕 (fun t => (h t : ℂ))) = _ from funext hFreq]
    exact measurable_charFun.comp (by fun_prop)
  have hb : Integrable (fun ξ : ℝ => A * (1+(2*Real.pi*ξ)^2)⁻¹) := by
    have hh := (integrable_inv_one_add_mul_sq (b := 2*Real.pi) (by positivity)).const_mul A
    convert hh using 1
  refine hb.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [hFreq]
  simpa only [hp] using hDecay ((-(2*Real.pi*ξ)) • radialRightAngle e)
end Kolmogorov.PointToSet
