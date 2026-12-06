/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RieszGaussianPairing
import EffectiveDimension.Distance.RieszGaussianMellin

/-! The Riesz-energy Fourier identity, using the characteristic-function
frequency convention exp(i⟨x,ξ⟩). Values are extended nonnegative reals. -/
namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem ofReal_sq_rpow (r q : ℝ) (hr : 0 ≤ r) :
    (ENNReal.ofReal (r^2)) ^ q = (ENNReal.ofReal r) ^ (2*q) := by
  rw [pow_two, ENNReal.ofReal_mul hr, ← pow_two,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- For `0 < s < d`, the spatial inverse-s-power pair energy and the
characteristic-function spectral energy coincide up to explicit positive
Gamma factors. No finite-energy hypothesis or omitted diagonal is needed. -/
theorem rieszPairEnergy_charFun_identity (μ : Measure V) [IsFiniteMeasure μ]
    (s : ℝ) (hs : 0 < s) (hsd : s < (Module.finrank ℝ V : ℝ)) :
    ENNReal.ofReal (Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.Gamma (s/2) * 4^(s/2)) *
      (∫⁻ p : V × V, (ENNReal.ofReal ‖p.1-p.2‖) ^ (-s) ∂(μ.prod μ)) =
    ENNReal.ofReal (Real.Gamma (((Module.finrank ℝ V : ℝ) - s)/2)) *
      (∫⁻ ξ : V, ENNReal.ofReal (‖charFun μ ξ‖ ^ 2) *
        (ENNReal.ofReal ‖ξ‖) ^ (s - (Module.finrank ℝ V : ℝ))) := by
  let d : ℝ := Module.finrank ℝ V
  let a : ℝ := (d-s)/2
  let c : ℝ := s/2
  have ha : 0 < a := half_pos (sub_pos.mpr hsd)
  have hc : 0 < c := half_pos hs
  have hdf : a - 1 - d/2 = -c - 1 := by dsimp [a,c]; ring
  have hsp : 2 * (-a) = s-d := by dsimp [a]; ring
  have hcp : 2 * (-c) = -s := by dsimp [c]; ring
  let N : Measure ℝ := volume.restrict (Ioi 0)
  let P := μ.prod μ
  let L : ℝ → (V × V) → ℝ≥0∞ := fun t p =>
    ENNReal.ofReal (t ^ (-c - 1) * Real.exp (-((‖p.1-p.2‖^2 / 4) / t)))
  let R : ℝ → V → ℝ≥0∞ := fun t ξ =>
    ENNReal.ofReal (‖charFun μ ξ‖ ^ 2) *
      ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(‖ξ‖^2 * t)))
  have hL : Measurable (Function.uncurry L) := by
    dsimp [L, Function.uncurry]
    fun_prop
  have hR : Measurable (Function.uncurry R) := by
    dsimp [R, Function.uncurry]
    fun_prop
  have hRsec (ξ : V) : Measurable (fun t => ENNReal.ofReal
          (t ^ (a - 1) * Real.exp (-(‖ξ‖^2 * t)))) := by fun_prop
  have hRint :
      (∫⁻ t, ∫⁻ ξ, R t ξ ∂(volume : Measure V) ∂N) =
        ENNReal.ofReal (Real.Gamma a) *
          (∫⁻ ξ : V, ENNReal.ofReal (‖charFun μ ξ‖ ^ 2) *
              (ENNReal.ofReal ‖ξ‖) ^ (s-d)) := by
    rw [lintegral_lintegral_swap hR.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro ξ
    unfold R
    rw [lintegral_const_mul _ (hRsec ξ)]
    change ENNReal.ofReal (‖charFun μ ξ‖ ^ 2) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(‖ξ‖ ^ 2 * t)))) = _
    rw [lintegral_gaussian_mellin a _ ha (sq_nonneg _), ofReal_sq_rpow _ _ (norm_nonneg ξ), hsp]
    ac_rfl
  have hLint :
      (∫⁻ t, ∫⁻ p, L t p ∂P ∂N) =
        ENNReal.ofReal (Real.Gamma c * 4^c) *
          (∫⁻ p : V × V, (ENNReal.ofReal ‖p.1-p.2‖) ^ (-s) ∂P) := by
    rw [lintegral_lintegral_swap hL.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro p
    change (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (-c - 1) * Real.exp (-((‖p.1-p.2‖ ^ 2 / 4) / t)))) = _
    rw [lintegral_gaussian_mellin_inv c _ hc (by positivity)]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ofReal_sq_rpow _ _ (norm_nonneg _), hcp, ENNReal.ofReal_rpow_of_pos (by norm_num : 0 < (4 : ℝ)⁻¹),
      Real.inv_rpow (by norm_num : 0 ≤ (4 : ℝ)), Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)),
      inv_inv, ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hc).le]
    ac_rfl
  have hE : ENNReal.ofReal (Real.pi ^ (d/2)) *
      (∫⁻ t, ∫⁻ p, L t p ∂P ∂N) = ∫⁻ t, ∫⁻ ξ, R t ξ ∂(volume : Measure V) ∂N := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have htp : 0 < t := ht
    let T := ENNReal.ofReal (t ^ (a - 1))
    let B := ENNReal.ofReal ((Real.pi / t) ^ (d/2))
    have hB : T * B = ENNReal.ofReal (Real.pi ^ (d/2)) * ENNReal.ofReal (t ^ (-c-1)) := by
      dsimp only [T,B]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg htp.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
      congr 1
      rw [Real.div_rpow Real.pi_pos.le htp.le, div_eq_mul_inv,
        ← Real.rpow_neg htp.le, ← mul_assoc, mul_comm (t ^ (a-1)),
        mul_assoc, ← Real.rpow_add htp, ← sub_eq_add_neg, hdf]
    have hLp : (∫⁻ p, L t p ∂P) =
        ENNReal.ofReal (t ^ (-c-1)) *
          ∫⁻ p : V × V, ENNReal.ofReal (Real.exp (-‖p.1-p.2‖^2 / (4*t))) ∂P := by
      have hm : Measurable (fun p : V × V =>
          ENNReal.ofReal (Real.exp (-‖p.1-p.2‖^2 / (4*t)))) := by fun_prop
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro p
      dsimp only [L]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg htp.le _)]
      congr 3
      ring_nf
    have hRp : (∫⁻ ξ, R t ξ ∂(volume : Measure V)) =
        T * (∫⁻ ξ : V, ENNReal.ofReal (Real.exp (-t * ‖ξ‖^2) * ‖charFun μ ξ‖^2)) := by
      have hm : Measurable (fun ξ : V =>
          ENNReal.ofReal (Real.exp (-t * ‖ξ‖^2) * ‖charFun μ ξ‖^2)) := by fun_prop
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro ξ
      dsimp only [R,T]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (Real.rpow_nonneg htp.le _)]
      congr 1
      rw [mul_comm (‖ξ‖^2) t]
      ring_nf
    dsimp only
    rw [hLp, hRp, ← lintegral_gaussian_pair_energy μ t htp, ← mul_assoc, ← hB, mul_assoc]
  rw [hLint, hRint, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)] at hE
  simpa only [a,c,d,P,mul_assoc] using hE

end Kolmogorov.PointToSet

