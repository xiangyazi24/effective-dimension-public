/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWLineSpectrum

/-!
# The high-frequency mass of a tube family

Ren–Wang, arXiv:2308.08819v3, proof of Proposition 2.6, the bound `∫ |f^h|² ≲ S δ |T|` (text l. 300–318). For the
Gaussian tube family `ν = rwTubes δ Tset` (slopes `T.1 δ` with `|T.1 δ| ≤ 1`, intercepts `T.2 δ`) and the weight
`W = e^{-δ²|ξ|²/4} - e^{-(δ²/4 + ρ²)|ξ|²}`:

  `∫ W |ν̂|² ≤ 16 π² (40 + 120 ρ/δ) |Tset| / δ`  (`integral_highweight_rwTubes_le`).

The proof: Cauchy–Schwarz over slopes (`norm_charFun_rwTubes_sq_le`), the direction count (`direction_sum_le`), the
Gaussian integral in `ξ₀`, and for each slope the Gaussian pair identity on `ℝ` for the intercepts, which lie on `δℤ`
(`sum_exp_neg_sq_int_le`).
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Complex Finset
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

/-- Coordinates `(s, t) ↦ (s, t)` on the Euclidean plane. -/
def rwPlane : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem rwPlane_preserving : MeasurePreserving rwPlane volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

@[simp] theorem rwPlane_zero (p : ℝ × ℝ) : rwPlane p 0 = p.1 := rfl
@[simp] theorem rwPlane_one (p : ℝ × ℝ) : rwPlane p 1 = p.2 := rfl

theorem norm_sq_euclidean_two (ξ : EuclideanSpace ℝ (Fin 2)) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The intercept measure of one slope class. -/
def rwInterceptMeas (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) : Measure ℝ :=
  ∑ T ∈ Tset.filter (fun T => T.1 = k), Measure.dirac ((T.2 : ℝ) * δ)

instance (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) : IsFiniteMeasure (rwInterceptMeas δ Tset k) := by
  unfold rwInterceptMeas; infer_instance

theorem charFun_rwInterceptMeas (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) (t : ℝ) :
    charFun (rwInterceptMeas δ Tset k) t = rwInterceptSum δ Tset k t := by
  rw [charFun_apply, rwInterceptMeas, integral_finsetSum_measure]
  · refine sum_congr rfl fun T _ => ?_
    rw [integral_dirac]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  · intro T _
    exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])

/-- The intercept pair sum: `∫∫ e^{-|x-y|²/δ²} dα dα ≤ 4 |row|`. -/
theorem lintegral_pair_rwInterceptMeas_le {δ : ℝ} (hδ : 0 < δ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (δ ^ 2 / 4))))
        ∂((rwInterceptMeas δ Tset k).prod (rwInterceptMeas δ Tset k)) ≤
      ENNReal.ofReal (4 * (Tset.filter (fun T => T.1 = k)).card) := by
  set R := Tset.filter (fun T => T.1 = k)
  rw [lintegral_prod _ (by fun_prop)]
  simp only [rwInterceptMeas, lintegral_finsetSum_measure, lintegral_dirac]
  have hrow : ∀ T ∈ R, ∑ T' ∈ R, ENNReal.ofReal (Real.exp (-‖(T.2 : ℝ) * δ - T'.2 * δ‖ ^ 2 /
      (4 * (δ ^ 2 / 4)))) ≤ ENNReal.ofReal 4 := by
    intro T _
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hinj : Set.InjOn (fun T' : ℤ × ℤ => T'.2 - T.2) R := by
      intro a ha b hb hab
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp hb).2
      simp only at hab
      exact Prod.ext (h1.trans h2.symm) (by omega)
    calc ∑ T' ∈ R, Real.exp (-‖(T.2 : ℝ) * δ - T'.2 * δ‖ ^ 2 / (4 * (δ ^ 2 / 4)))
        = ∑ j ∈ R.image (fun T' : ℤ × ℤ => T'.2 - T.2), Real.exp (-((j : ℝ) ^ 2)) := by
          rw [sum_image hinj]
          refine sum_congr rfl fun T' _ => ?_
          congr 1
          rw [Real.norm_eq_abs, sq_abs]
          push_cast
          field_simp
          ring
      _ ≤ 4 := sum_exp_neg_sq_int_le _
  calc ∑ T ∈ R, ∑ T' ∈ R, ENNReal.ofReal (Real.exp (-‖(T.2 : ℝ) * δ - T'.2 * δ‖ ^ 2 /
        (4 * (δ ^ 2 / 4)))) ≤ ∑ _T ∈ R, ENNReal.ofReal 4 := sum_le_sum hrow
    _ = ENNReal.ofReal (4 * R.card) := by
        rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]

/-- The Gaussian integral of one slope class in `ξ₁`. -/
theorem lintegral_intercept_le {δ : ℝ} (hδ : 0 < δ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(δ ^ 2 / 4) * t ^ 2) * ‖rwInterceptSum δ Tset k t‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.sqrt Real.pi / δ * (4 * (Tset.filter (fun T => T.1 = k)).card)) := by
  have hb : 0 < δ ^ 2 / 4 := by positivity
  have h := lintegral_gaussian_pair_energy (rwInterceptMeas δ Tset k) (δ ^ 2 / 4) hb
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    charFun_rwInterceptMeas] at h
  rw [← h]
  have hc : (Real.pi / (δ ^ 2 / 4)) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi / δ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ hb.le, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
      Real.sqrt_sq hδ.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
  rw [hc, ENNReal.ofReal_mul (by positivity)]
  gcongr
  have := lintegral_pair_rwInterceptMeas_le hδ Tset k
  simpa only [Real.norm_eq_abs, sq_abs] using this

theorem continuous_rwInterceptSum (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) :
    Continuous (rwInterceptSum δ Tset k) := by
  unfold rwInterceptSum; fun_prop

/-- `∫ e^{-s²/4} ds = 2 √π`, in any translate. -/
theorem lintegral_exp_neg_sq_div_four_add (c : ℝ) :
    ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-((s + c) ^ 2 / 4))) = ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2 / 4)))) c
  refine h.trans ?_
  have e : ∀ x : ℝ, Real.exp (-(x ^ 2 / 4)) = Real.exp (-(1 / 4) * x ^ 2) := fun x => by ring_nf
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_gaussian]
  congr 1
  rw [show Real.pi / (1 / 4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- **Pointwise bound.** Cauchy–Schwarz over the slopes and the direction count. -/
theorem highweight_pointwise {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ)
    {Tset : Finset (ℤ × ℤ)} (hK : ∀ T ∈ Tset, |(T.1 : ℝ) * δ| ≤ 1) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (Real.exp (-(δ ^ 2 / 4) * ‖ξ‖ ^ 2) - Real.exp (-(δ ^ 2 / 4 + ρ ^ 2) * ‖ξ‖ ^ 2)) *
        ‖charFun (rwTubes δ Tset) ξ‖ ^ 2 ≤
      Real.pi * (40 + 120 * (ρ / δ)) * ∑ k ∈ Tset.image Prod.fst,
        Real.exp (-(δ ^ 2 / 4) * ξ 1 ^ 2) * rwSlopeWeight δ k ξ *
          ‖rwInterceptSum δ Tset k (ξ 1)‖ ^ 2 := by
  set K := Tset.image Prod.fst
  have hK' : ∀ k ∈ K, |(k : ℝ) * δ| ≤ 1 := by
    intro k hk
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hk
    exact hK T hT
  have hn := norm_sq_euclidean_two ξ
  set b := δ ^ 2 / 4
  have hb : 0 ≤ b := by positivity
  set F := 1 - Real.exp (-(ρ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2)))
  have hF : 0 ≤ F := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : (0:ℝ) ≤ ρ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2)))
    simp only [F]; linarith
  set E1 := Real.exp (-b * ‖ξ‖ ^ 2)
  set E2 := Real.exp (-b * ξ 1 ^ 2)
  have hW : E1 - Real.exp (-(b + ρ ^ 2) * ‖ξ‖ ^ 2) = E1 * F := by
    simp only [E1, F, mul_sub, mul_one, ← Real.exp_add, hn]
    congr 2; ring
  set S := ∑ k ∈ K, rwSlopeWeight δ k ξ
  set Q := ∑ k ∈ K, rwSlopeWeight δ k ξ * ‖rwInterceptSum δ Tset k (ξ 1)‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hdir : F * S ≤ 40 + 120 * (ρ / δ) := direction_sum_le hδ hδ1 hρ K hK' (ξ 0) (ξ 1)
  have hcs := norm_charFun_rwTubes_sq_le δ Tset ξ
  have he : E1 ≤ E2 := Real.exp_le_exp.mpr (by rw [hn]; nlinarith [sq_nonneg (ξ 0)])
  have hsum : ∑ k ∈ K, E2 * rwSlopeWeight δ k ξ * ‖rwInterceptSum δ Tset k (ξ 1)‖ ^ 2 = E2 * Q := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hW, hsum]
  calc E1 * F * ‖charFun (rwTubes δ Tset) ξ‖ ^ 2 ≤ E1 * F * (Real.pi * (S * Q)) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.exp_pos _).le hF)
    _ = Real.pi * Q * (E1 * (F * S)) := by ring
    _ ≤ Real.pi * Q * (E2 * (40 + 120 * (ρ / δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hdir (mul_nonneg hF hS) (Real.exp_pos _).le)
          (mul_nonneg Real.pi_pos.le hQ)
    _ = Real.pi * (40 + 120 * (ρ / δ)) * (E2 * Q) := by ring

/-- One slope class, integrated over the plane. -/
theorem lintegral_slope_class_le {δ : ℝ} (hδ : 0 < δ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(δ ^ 2 / 4) * p.2 ^ 2) *
        Real.exp (-((p.1 + (k : ℝ) * δ * p.2) ^ 2 / 4)) * ‖rwInterceptSum δ Tset k p.2‖ ^ 2) ≤
      ENNReal.ofReal (16 * Real.pi / δ * (Tset.filter (fun T => T.1 = k)).card) := by
  have hD := continuous_rwInterceptSum δ Tset k
  rw [Measure.volume_eq_prod, lintegral_prod_symm _
    ((Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable)]
  have hin : ∀ t : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-(δ ^ 2 / 4) * t ^ 2) *
      Real.exp (-((s + (k : ℝ) * δ * t) ^ 2 / 4)) * ‖rwInterceptSum δ Tset k t‖ ^ 2) =
      ENNReal.ofReal (Real.exp (-(δ ^ 2 / 4) * t ^ 2) * ‖rwInterceptSum δ Tset k t‖ ^ 2) *
        ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
    intro t
    rw [← lintegral_exp_neg_sq_div_four_add ((k : ℝ) * δ * t), ← lintegral_const_mul _
      ((Continuous.measurable (by fun_prop)).ennreal_ofReal)]
    refine lintegral_congr fun s => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp only [hin]
  rw [lintegral_mul_const _ ((Continuous.measurable (by fun_prop)).ennreal_ofReal)]
  calc _ ≤ ENNReal.ofReal (2 * Real.sqrt Real.pi / δ * (4 * (Tset.filter (fun T => T.1 = k)).card)) *
        ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
        gcongr; exact lintegral_intercept_le hδ Tset k
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have := Real.mul_self_sqrt Real.pi_pos.le
        field_simp
        linear_combination (16 * ((Tset.filter (fun T => T.1 = k)).card : ℝ)) * this

/-- **The high-frequency bound for tubes** (Ren–Wang, proof of Proposition 2.6). -/
theorem integral_highweight_rwTubes_le {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ)
    {Tset : Finset (ℤ × ℤ)} (hK : ∀ T ∈ Tset, |(T.1 : ℝ) * δ| ≤ 1) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        (Real.exp (-(δ ^ 2 / 4) * ‖ξ‖ ^ 2) - Real.exp (-(δ ^ 2 / 4 + ρ ^ 2) * ‖ξ‖ ^ 2)) *
          ‖charFun (rwTubes δ Tset) ξ‖ ^ 2 ≤
      Real.pi * (40 + 120 * (ρ / δ)) * (16 * Real.pi / δ * Tset.card) := by
  set K := Tset.image Prod.fst
  set C := Real.pi * (40 + 120 * (ρ / δ))
  have hC : 0 ≤ C := by positivity
  have hW0 : ∀ ξ : EuclideanSpace ℝ (Fin 2), 0 ≤
      (Real.exp (-(δ ^ 2 / 4) * ‖ξ‖ ^ 2) - Real.exp (-(δ ^ 2 / 4 + ρ ^ 2) * ‖ξ‖ ^ 2)) *
        ‖charFun (rwTubes δ Tset) ξ‖ ^ 2 := fun ξ => by
    refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (sq_nonneg _)
    nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ρ]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW0) (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← rwPlane_preserving.lintegral_comp_emb rwPlane.measurableEmbedding]
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal
      ((Real.exp (-(δ ^ 2 / 4) * ‖rwPlane p‖ ^ 2) - Real.exp (-(δ ^ 2 / 4 + ρ ^ 2) * ‖rwPlane p‖ ^ 2)) *
        ‖charFun (rwTubes δ Tset) (rwPlane p)‖ ^ 2) ≤
      ENNReal.ofReal C * ∑ k ∈ K, ENNReal.ofReal (Real.exp (-(δ ^ 2 / 4) * p.2 ^ 2) *
        Real.exp (-((p.1 + (k : ℝ) * δ * p.2) ^ 2 / 4)) * ‖rwInterceptSum δ Tset k p.2‖ ^ 2) := by
    intro p
    have h := highweight_pointwise hδ hδ1 hρ hK (rwPlane p)
    simp only [rwSlopeWeight, rwPlane_zero, rwPlane_one] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
      (Continuous.measurable (by have := continuous_rwInterceptSum δ Tset k; fun_prop)).ennreal_ofReal),
    lintegral_finsetSum _ fun k _ =>
      (Continuous.measurable (by have := continuous_rwInterceptSum δ Tset k; fun_prop)).ennreal_ofReal]
  calc ENNReal.ofReal C * ∑ k ∈ K, _ ≤ ENNReal.ofReal C *
        ∑ k ∈ K, ENNReal.ofReal (16 * Real.pi / δ * (Tset.filter (fun T => T.1 = k)).card) := by
        gcongr with k _; exact lintegral_slope_class_le hδ Tset k
    _ = ENNReal.ofReal (C * (16 * Real.pi / δ * Tset.card)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul hC, ← mul_sum,
          card_eq_sum_card_image Prod.fst Tset]
        push_cast; rfl

end

end Kolmogorov.PointToSet
