/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

namespace Kolmogorov.PointToSet
open Set MeasureTheory Complex
open scoped ENNReal FourierTransform SchwartzMap ContDiff InnerProductSpace RealInnerProductSpace
/-- Compact smooth nonnegative densities have quadratic characteristic decay. -/
theorem exists_charFun_decay_of_smooth_density
    (f : PlanePoint → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : PlanePoint,
      ‖charFun ((volume : Measure PlanePoint).withDensity (fun x => ENNReal.ofReal (f x))) w‖
        ≤ A * (1+‖w‖^2)⁻¹ := by
  let fc : PlanePoint → ℂ := fun x => f x
  have hcc : HasCompactSupport fc := by
    apply HasCompactSupport.of_support_subset_isCompact (K := tsupport f) hc
    intro x hx
    apply subset_tsupport
    exact fun hz => hx (by simp [fc,hz])
  have hfc : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp hf
  let F : 𝓢(PlanePoint, ℂ) := hcc.toSchwartzMap hfc
  let G : 𝓢(PlanePoint, ℂ) := 𝓕 F
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let C := SchwartzMap.seminorm ℝ 0 0 G
  let D := SchwartzMap.seminorm ℝ 2 0 G
  refine ⟨C+k^2*D, by positivity, ?_⟩
  intro w
  let u := (-k⁻¹) • w
  have heq : charFun ((volume : Measure PlanePoint).withDensity (fun x => ENNReal.ofReal (f x))) w =
      G u := by
    change charFun ((volume : Measure PlanePoint).withDensity (fun x => ENNReal.ofReal (f x))) w =
      (𝓕 F) u
    rw [SchwartzMap.fourier_coe]
    change _ = (𝓕 fc) u
    rw [charFun_apply, Real.fourier_eq']
    have hm : Measurable (fun x => Real.toNNReal (f x)) := hf.continuous.measurable.real_toNNReal
    change (∫ x : PlanePoint, _ ∂(volume : Measure PlanePoint).withDensity
      (fun x => ↑(Real.toNNReal (f x)))) = _
    rw [integral_withDensity_eq_integral_smul hm]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.toNNReal_of_nonneg (hn x), Algebra.smul_def]
    change (f x : ℂ) * Complex.exp ((↑⟪x,w⟫_ℝ : ℂ) * I) =
      Complex.exp ((↑(-2*Real.pi*⟪x,u⟫_ℝ) : ℂ) * I) * (f x : ℂ)
    rw [mul_comm (f x : ℂ), show -2*Real.pi*⟪x,u⟫_ℝ = ⟪x,w⟫_ℝ by
      rw [real_inner_smul_right]
      rw [show -2*Real.pi = -k by simp [k]]
      field_simp [hk.ne']]
  have hc0 : ‖G u‖ ≤ C := by
    simpa [C] using SchwartzMap.le_seminorm ℝ 0 0 G u
  have hc2 : ‖u‖^2 * ‖G u‖ ≤ D := by
    simpa [D] using SchwartzMap.le_seminorm ℝ 2 0 G u
  have hkNorm : ‖w‖^2 = k^2 * ‖u‖^2 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hk)]
    field_simp [hk.ne']
  rw [heq, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+‖w‖^2)).mpr
  rw [hkNorm, mul_add, mul_one]
  calc
    _ = ‖G u‖ + k^2 * (‖u‖^2 * ‖G u‖) := by ring
    _ ≤ _ := add_le_add hc0 (mul_le_mul_of_nonneg_left hc2 (sq_nonneg _))
end Kolmogorov.PointToSet
