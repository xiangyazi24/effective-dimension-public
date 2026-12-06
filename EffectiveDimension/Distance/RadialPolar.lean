/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialMeasure
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The oriented polar identity for a planar density. The polar Jacobian
cancels the inverse-distance weight, leaving one, not both, rays. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The unit direction at angle `θ`. -/
noncomputable def angularDirection (θ : ℝ) : PlanePoint :=
  !₂[Real.cos θ, Real.sin θ]

private noncomputable def planePair : (ℝ × ℝ) ≃ᵐ PlanePoint :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem planePair_preserving : MeasurePreserving planePair volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

theorem continuous_angularDirection : Continuous angularDirection := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem norm_angularDirection (θ : ℝ) : ‖angularDirection θ‖ = 1 := by
  have hsq : ‖angularDirection θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [angularDirection, Fin.sum_univ_two, Real.norm_eq_abs]
  nlinarith [norm_nonneg (angularDirection θ)]

private theorem planePair_polar (r θ : ℝ) :
    planePair ((polarCoord).symm (r, θ)) = r • angularDirection θ := by
  ext i
  fin_cases i <;> rfl

private theorem direction_radialRay (x : PlanePoint) (θ r : ℝ) (hr : 0 < r) :
    pinnedRadialDirection x (x + r • angularDirection θ) = angularDirection θ := by
  rw [pinnedRadialDirection, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      norm_angularDirection, mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Angular test-function form of the inverse-distance weighted pushforward.
The inner integral is over the positive ray starting at `x`. -/
theorem lintegral_weightedRadialPushforward_eq_angular
    (x : PlanePoint) (f : PlanePoint → ℝ≥0∞) (hf : Measurable f)
    (g : PlanePoint → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e, g e ∂radialPushforward ((volume : Measure PlanePoint).withDensity f
        |>.withDensity (radialDistanceWeight x)) x =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r in Ioi (0 : ℝ), g (angularDirection θ) * f (x + r • angularDirection θ) := by
  have hw : Measurable (radialDistanceWeight x) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).measurable.norm.inv)
  let k : PlanePoint → ℝ≥0∞ := fun y =>
    f y * (radialDistanceWeight x y * g (pinnedRadialDirection x y))
  have hk : Measurable k := hf.mul (hw.mul (show Measurable (fun y => g (pinnedRadialDirection x y)) from hg.comp (pinnedRadialDirection_measurable x)))
  rw [radialPushforward, lintegral_map hg (pinnedRadialDirection_measurable x),
      lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun y => g (pinnedRadialDirection x y)) from hg.comp (pinnedRadialDirection_measurable x)),
      lintegral_withDensity_eq_lintegral_mul _ hf (hw.mul (show Measurable (fun y => g (pinnedRadialDirection x y)) from hg.comp (pinnedRadialDirection_measurable x)))]
  change (∫⁻ y, k y) = _
  rw [← (measurePreserving_add_left (volume : Measure PlanePoint) x).lintegral_comp hk]
  have hc : Measurable (fun y : PlanePoint => k (x + y)) := hk.comp (measurable_const.add measurable_id)
  rw [← planePair_preserving.lintegral_comp hc]
  rw [← lintegral_comp_polarCoord_symm]
  have hchange :
      (∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 • k (x + planePair ((polarCoord).symm p))) =
      ∫⁻ p : ℝ × ℝ in polarCoord.target,
        g (angularDirection p.2) * f (x + p.1 • angularDirection p.2) := by
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    dsimp only
    rw [planePair_polar, smul_eq_mul]
    dsimp only [k]
    rw [direction_radialRay x θ r hr]
    have he : radialDistanceWeight x (x + r • angularDirection θ) =
        (ENNReal.ofReal r)⁻¹ := by
      rw [radialDistanceWeight, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, norm_angularDirection, mul_one, ENNReal.ofReal_inv_of_pos hr]
    rw [he, ← mul_assoc, mul_comm (ENNReal.ofReal r) (f _), mul_assoc, ← mul_assoc (ENNReal.ofReal r),
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
        one_mul, mul_comm]
  rw [hchange, polarCoord_target]
  change (∫⁻ p : ℝ × ℝ in _, _ ∂(volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [← Measure.prod_restrict, lintegral_prod_symm]
  exact ((hg.comp continuous_angularDirection.measurable).comp measurable_snd).mul
    (hf.comp (measurable_const.add
      (measurable_fst.smul (continuous_angularDirection.measurable.comp measurable_snd))))
    |>.aemeasurable

/-- The oriented ray density never exceeds the full line integral.
The line includes the reverse ray, so equality is not asserted. -/
theorem angularRay_le_line (x e : PlanePoint) (f : PlanePoint → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), f (x + r • e)) ≤ ∫⁻ r : ℝ, f (x + r • e) :=
  lintegral_mono' Measure.restrict_le_self (le_refl _)

/-- The weighted radial pushforward is dominated in angular tests by the
line integral through the pin, whose offset is its perpendicular projection. -/
theorem lintegral_weightedRadialPushforward_le_angular_line
    (x : PlanePoint) (f : PlanePoint → ℝ≥0∞) (hf : Measurable f)
    (g : PlanePoint → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e, g e ∂radialPushforward ((volume : Measure PlanePoint).withDensity f
        |>.withDensity (radialDistanceWeight x)) x ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r : ℝ, g (angularDirection θ) * f (x + r • angularDirection θ) := by
  rw [lintegral_weightedRadialPushforward_eq_angular x f hf g hg]
  exact lintegral_mono fun _ => lintegral_mono' Measure.restrict_le_self (le_refl _)

private theorem angularDistSq (a b : ℝ) :
    dist (angularDirection a) (angularDirection b) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [angularDirection, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hc : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    calc
      Real.cos (a - b) = Real.cos (2 * ((a - b) / 2)) := by congr 1; ring
      _ = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
        rw [Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq ((a-b)/2)]
  rw [Real.cos_sub] at hc
  nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

theorem angularDist_lower {a b : ℝ} (hab : |a - b| ≤ Real.pi) :
    dist a b ≤ (Real.pi / 2) * dist (angularDirection a) (angularDirection b) := by
  have harg : |a - b| / 2 ≤ Real.pi / 2 := by linarith
  have hs := Real.mul_le_sin (x := |a - b| / 2) (by positivity) harg
  have habs : Real.sin (|a - b| / 2) = |Real.sin ((a - b) / 2)| := by
    rcases le_or_gt 0 (a-b) with h | h
    · rw [abs_of_nonneg h] at harg
      rw [abs_of_nonneg h, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
    · rw [abs_of_neg h, neg_div, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(a-b) / 2) (by linarith)
        (by rw [abs_of_neg h] at harg; linarith)
      rwa [neg_div, Real.sin_neg, neg_nonneg] at this
  rw [habs] at hs
  have hdist : dist (angularDirection a) (angularDirection b) =
      2 * |Real.sin ((a-b) / 2)| := by
    have hh := angularDistSq a b
    rw [← sq_abs (Real.sin ((a-b) / 2))] at hh
    nlinarith [dist_nonneg (x := angularDirection a) (y := angularDirection b),
      abs_nonneg (Real.sin ((a-b)/2))]
  rw [Real.dist_eq, hdist]
  have hh : |a - b| / Real.pi ≤ |Real.sin ((a-b) / 2)| := by
    convert hs using 1
    ring
  have hh' := (div_le_iff₀ Real.pi_pos).mp hh
  nlinarith

private theorem angularPreimage_null_of_hausdorff_null
    {S : Set PlanePoint} (hS : Measure.hausdorffMeasure 1 S = 0)
    (I : Set ℝ) (hI : ∀ a ∈ I, ∀ b ∈ I, |a-b| ≤ Real.pi) :
    volume ((angularDirection ⁻¹' S) ∩ I) = 0 := by
  let φ : I → PlanePoint := fun a => angularDirection a.1
  let K : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
  have ha : AntilipschitzWith K φ := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    exact angularDist_lower (hI a a.2 b b.2)
  let A : Set I := φ ⁻¹' S
  have hm : Measure.hausdorffMeasure 1 (φ '' A) = 0 :=
    le_antisymm ((measure_mono (image_preimage_subset φ S)).trans_eq hS) bot_le
  have hA : Measure.hausdorffMeasure 1 A = 0 := by
    apply le_antisymm _ bot_le
    simpa [hm] using ha.le_hausdorffMeasure_image (d := 1) (by norm_num) A
  have hEq : Subtype.val '' A = (angularDirection ⁻¹' S) ∩ I := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨hb, b.property⟩
    · rintro ⟨ha, hai⟩
      exact ⟨⟨a, hai⟩, ha, rfl⟩
  rw [← hausdorffMeasure_real, ← hEq,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num))]
  exact hA

/-- Angular Lebesgue measure on a full turn, pushed to directions.
Its endpoint omission changes no mass. -/
noncomputable def radialAngularMeasure : Measure PlanePoint :=
  (volume.restrict (Ioo (-Real.pi) Real.pi)).map angularDirection

/-- The angular reference measure is absolutely continuous with respect to the
Hausdorff arc-length convention used in the pinned-distance development. -/
theorem radialAngularMeasure_ac_arcLength : radialAngularMeasure ≪ planarArcLength := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hs => ?_
  rw [planarArcLength, Measure.restrict_apply hS] at hs
  rw [radialAngularMeasure, Measure.map_apply continuous_angularDirection.measurable hS,
      Measure.restrict_apply (continuous_angularDirection.measurable hS)]
  let S' := S ∩ Metric.sphere (0 : PlanePoint) 1
  have hpre : angularDirection ⁻¹' S = angularDirection ⁻¹' S' := by
    ext θ
    simp [S', norm_angularDirection]
  rw [hpre]
  have hneg := angularPreimage_null_of_hausdorff_null hs (Ioc (-Real.pi) 0) (by
    intro a ha b hb
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have hpos := angularPreimage_null_of_hausdorff_null hs (Ioo 0 Real.pi) (by
    intro a ha b hb
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have heq : Ioc (-Real.pi) 0 ∪ Ioo 0 Real.pi = Ioo (-Real.pi) Real.pi := by
    ext θ
    simp only [mem_union, mem_Ioc, mem_Ioo]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], h'⟩
    · intro h
      rcases le_or_gt θ 0 with hh | hh
      · exact Or.inl ⟨h.1, hh⟩
      · exact Or.inr ⟨hh, h.2⟩
  rw [← heq, inter_union_distrib_left]
  exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hneg, hpos, add_zero])) bot_le

/-- Borel planar densities have weighted radial pushforwards absolutely
continuous with respect to Hausdorff arc length, for every pin. -/
theorem weightedRadial_density_ac_arcLength
    (x : PlanePoint) (f : PlanePoint → ℝ≥0∞) (hf : Measurable f) :
    radialPushforward ((volume : Measure PlanePoint).withDensity f
        |>.withDensity (radialDistanceWeight x)) x ≪ planarArcLength := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun S hS hs => ?_
  let g : PlanePoint → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hzero : radialAngularMeasure S = 0 := radialAngularMeasure_ac_arcLength hs
  rw [radialAngularMeasure, Measure.map_apply continuous_angularDirection.measurable hS] at hzero
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), angularDirection θ ∉ S := by
    rw [ae_iff]
    simp only [not_not]; change (volume.restrict (Ioo (-Real.pi) Real.pi)) (angularDirection ⁻¹' S) = 0
    exact hzero
  have hg0 : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), g (angularDirection θ) = 0 :=
    hae.mono fun θ hθ => indicator_of_notMem hθ _
  rw [← lintegral_indicator_one hS]
  change (∫⁻ e, g e ∂_) = 0
  rw [lintegral_weightedRadialPushforward_eq_angular x f hf g hg]
  rw [lintegral_congr_ae (g := fun _ => 0) (hg0.mono fun θ hθ => by simp [hθ]),
    lintegral_zero]

end Kolmogorov.PointToSet


