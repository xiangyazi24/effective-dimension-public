/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import EffectiveDimension.Distance.RadialFourierSlice

/-! Relating the oriented radial ray to the density of the actual
perpendicular marginal. All identities hold for arbitrary Borel densities. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

private theorem inner_coords (u v : PlanePoint) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private theorem norm_sq_coords (v : PlanePoint) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private theorem unit_frame_decompose (e : PlanePoint) (he : ‖e‖ = 1) (x : PlanePoint) :
    ⟪x,e⟫_ℝ • e + ⟪x,radialRightAngle e⟫_ℝ • radialRightAngle e = x := by
  have hn := norm_sq_coords e
  rw [he, one_pow] at hn
  have h0 := congrArg (fun a : ℝ => x 0 * a) hn
  have h1 := congrArg (fun a : ℝ => x 1 * a) hn
  ext i
  fin_cases i <;>
    simp [inner_coords, radialRightAngle, PiLp.add_apply, PiLp.smul_apply] <;>
    dsimp at h0 h1 <;> nlinarith only [h0,h1]

private theorem unit_frame_orthonormal (e : PlanePoint) (he : ‖e‖ = 1) :
    Orthonormal ℝ (![e, radialRightAngle e] : Fin 2 → PlanePoint) := by
  have hn := norm_sq_coords e
  rw [he, one_pow] at hn
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [inner_coords, radialRightAngle] <;> first
      | exact Or.inl he
      | exact Or.inl ((norm_radialRightAngle e).trans he)
      | ring

private noncomputable def unitFrame (e : PlanePoint) (he : ‖e‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ PlanePoint := by
  let v : Fin 2 → PlanePoint := ![e, radialRightAngle e]
  apply OrthonormalBasis.mk (v := v) (unit_frame_orthonormal e he)
  intro x _
  rw [← unit_frame_decompose e he x]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem unitFrame_apply (e : PlanePoint) (he : ‖e‖ = 1) (i : Fin 2) :
    unitFrame e he i = (![e, radialRightAngle e] : Fin 2 → PlanePoint) i := by
  simp [unitFrame]

private noncomputable def frameParam (e : PlanePoint) (he : ‖e‖ = 1) :
    (ℝ × ℝ) → PlanePoint := fun p =>
  (unitFrame e he).repr.symm (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
    (MeasurableEquiv.finTwoArrow.symm p))

private theorem frameParam_preserving (e : PlanePoint) (he : ‖e‖ = 1) :
    MeasurePreserving (frameParam e he) volume volume :=
  (unitFrame e he).measurePreserving_repr_symm.comp
    ((PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow))

private theorem frameParam_apply (e : PlanePoint) (he : ‖e‖ = 1) (r t : ℝ) :
    frameParam e he (r,t) = r • e + t • radialRightAngle e := by
  unfold frameParam
  rw [← (unitFrame e he).sum_repr_symm, Fin.sum_univ_two]
  simp only [unitFrame_apply]
  rfl

private theorem radialScalar_frameParam (e : PlanePoint) (he : ‖e‖ = 1) (r t : ℝ) :
    radialOrthogonalScalar e (frameParam e he (r,t)) = t := by
  unfold radialOrthogonalScalar
  rw [real_inner_comm]
  rw [← show unitFrame e he 1 = radialRightAngle e from unitFrame_apply e he 1,
    ← (unitFrame e he).repr_apply_apply]
  unfold frameParam
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The integral of a Borel density over the line at perpendicular scalar offset `t`. -/
noncomputable def radialProjectedDensity (e : PlanePoint) (f : PlanePoint → ℝ≥0∞) (t : ℝ) :
    ℝ≥0∞ := ∫⁻ r : ℝ, f (r • e + t • radialRightAngle e)

theorem radialProjectedDensity_measurable (e : PlanePoint) (f : PlanePoint → ℝ≥0∞)
    (hf : Measurable f) : Measurable (radialProjectedDensity e f) := by
  exact (hf.comp ((measurable_fst.smul measurable_const).add
    (measurable_snd.smul measurable_const))).lintegral_prod_left'

/-- Lebesgue density formula for the scalar orthogonal pushforward. -/
theorem radialOrthogonalScalar_map_density
    (e : PlanePoint) (he : ‖e‖ = 1) (f : PlanePoint → ℝ≥0∞) (hf : Measurable f) :
    ((volume : Measure PlanePoint).withDensity f).map (radialOrthogonalScalar e) =
      (volume : Measure ℝ).withDensity (radialProjectedDensity e f) := by
  ext S hS
  classical
  let g : ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ t, g t ∂_) = ∫⁻ t, g t ∂_
  rw [lintegral_map hg (radialOrthogonalScalar_measurable e)]
  have hg' : Measurable (fun y => g (radialOrthogonalScalar e y)) :=
    hg.comp (radialOrthogonalScalar_measurable e)
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg',
      lintegral_withDensity_eq_lintegral_mul _ (radialProjectedDensity_measurable e f hf) hg]
  have hk : Measurable (fun y => f y * g (radialOrthogonalScalar e y)) := hf.mul hg'
  change (∫⁻ y, f y * g (radialOrthogonalScalar e y)) = _
  rw [← (frameParam_preserving e he).lintegral_comp hk]
  change (∫⁻ p : ℝ × ℝ, f (frameParam e he p) * g (radialOrthogonalScalar e (frameParam e he p))
    ∂(volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  have hkp : Measurable (fun p => f (frameParam e he p) * g (radialOrthogonalScalar e (frameParam e he p))) :=
    hk.comp (frameParam_preserving e he).measurable
  rw [lintegral_prod_symm' _ hkp]
  congr 1
  funext t
  simp_rw [radialScalar_frameParam, frameParam_apply]
  have hmt : Measurable (fun r : ℝ => f (r • e + t • radialRightAngle e)) :=
    hf.comp ((measurable_id.smul measurable_const).add measurable_const)
  rw [lintegral_mul_const _ hmt]
  rfl

/-- The line through a pin equals the orthogonal marginal density at that pin's
scalar projection (translation along the line does not change the measure). -/
theorem lintegral_throughPin_eq_radialProjectedDensity (x e : PlanePoint) (he : ‖e‖ = 1)
    (f : PlanePoint → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r : ℝ, f (x + r • e)) = radialProjectedDensity e f (radialOrthogonalScalar e x) := by
  unfold radialProjectedDensity
  let t := radialOrthogonalScalar e x
  let a := ⟪x,e⟫_ℝ
  have hm : Measurable (fun r : ℝ => f (r • e + t • radialRightAngle e)) :=
    hf.comp ((measurable_id.smul measurable_const).add measurable_const)
  change _ = ∫⁻ r : ℝ, f (r • e + t • radialRightAngle e)
  rw [← (measurePreserving_add_left (volume : Measure ℝ) a).lintegral_comp hm]
  apply lintegral_congr
  intro r
  congr 1
  rw [← unit_frame_decompose e he x, add_smul]
  change a • e + t • radialRightAngle e + r • e = (a • e + r • e) + t • radialRightAngle e
  ac_rfl

/-- The weighted radial integral tested against a nonnegative Borel
function is bounded by the density of the actual orthogonal marginal at the pin.
No equality between a single oriented ray and the full marginal is asserted. -/
theorem lintegral_weightedRadialPushforward_le_projectedDensity
    (x : PlanePoint) (f : PlanePoint → ℝ≥0∞) (hf : Measurable f)
    (g : PlanePoint → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ e, g e ∂radialPushforward ((volume : Measure PlanePoint).withDensity f
        |>.withDensity (radialDistanceWeight x)) x) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (angularDirection θ) *
        radialProjectedDensity (angularDirection θ) f
          (radialOrthogonalScalar (angularDirection θ) x) := by
  refine (lintegral_weightedRadialPushforward_le_angular_line x f hf g hg).trans_eq ?_
  apply lintegral_congr
  intro θ
  have hm : Measurable (fun r : ℝ => f (x + r • angularDirection θ)) :=
    hf.comp (measurable_const.add (measurable_id.smul measurable_const))
  rw [lintegral_const_mul _ hm,
      lintegral_throughPin_eq_radialProjectedDensity x _ (norm_angularDirection θ) f hf]

end Kolmogorov.PointToSet


