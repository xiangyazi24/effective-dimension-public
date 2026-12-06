/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Small-scale heavy-strip contradiction -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- A strictly better power wins over any finite constant and fixed
positive dilation once the scale is sufficiently small. -/
theorem exists_scale_rpow_mul_lt
    {C : ℝ≥0∞} (hC : C < ⊤) {L e s : ℝ} (hL : 0 < L) (hes : s < e) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      C * ENNReal.ofReal ((L*r)^e) < ENNReal.ofReal (r^s) := by
  let P := C * ENNReal.ofReal (L^e)
  have hP : P < ⊤ := ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  let b := e-s
  have hb : 0 < b := sub_pos.mpr hes
  let u := (P.toReal+1)⁻¹
  have hu : 0 < u := inv_pos.mpr (by positivity)
  let r₀ := u^(b⁻¹)
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hu _
  refine ⟨r₀,hr₀,?_⟩
  intro r hr hsmall
  have hsmall' := Real.rpow_lt_rpow hr.le hsmall hb
  have hroot : r₀^b = u := by
    dsimp only [r₀]
    rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  rw [hroot] at hsmall'
  have hPu : P.toReal*u < 1 := by
    dsimp [u]
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : 0 < P.toReal+1), one_mul]
    linarith
  have hpr : P.toReal * r^b < 1 :=
    (mul_le_mul_of_nonneg_left hsmall'.le ENNReal.toReal_nonneg).trans_lt hPu
  have he : r^e = r^b * r^s := by
    rw [← Real.rpow_add hr]
    congr 1
    dsimp [b]
    ring
  rw [Real.mul_rpow hL.le hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), ← mul_assoc]
  change P * ENNReal.ofReal (r^e) < _
  rw [← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hr _)).2
  rw [he, ← mul_assoc]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hpr (Real.rpow_pos_of_pos hr s)

/-- If heavy-section incidence has lower exponent σ+η times the strip mass,
a spectral upper bound of exponent e > σ+2η forces mass below r^η.
The small-scale threshold is uniform in the incidence and strip mass. -/
theorem exists_scale_stripMass_lt
    {C : ℝ≥0∞} (hC : C < ⊤) {L σ η e : ℝ} (hL : 0 < L) (he : σ+2*η < e) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ K mass incidence : ℝ≥0∞, 1 ≤ K →
        K * ENNReal.ofReal (r^(σ+η)) * mass ≤ incidence →
        incidence ≤ C * ENNReal.ofReal ((L*r)^e) →
        mass < ENNReal.ofReal (r^η) := by
  obtain ⟨r₀,hr₀,hscale⟩ := exists_scale_rpow_mul_lt hC hL he
  refine ⟨r₀,hr₀,?_⟩
  intro r hr hsmall K mass incidence hK hl hu
  by_contra! hm
  have hpow : ENNReal.ofReal (r^(σ+η)) * ENNReal.ofReal (r^η) =
      ENNReal.ofReal (r^(σ+2*η)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
    congr 2
    ring
  have h1 : ENNReal.ofReal (r^(σ+2*η)) ≤
      K * ENNReal.ofReal (r^(σ+η)) * mass := by
    rw [← hpow]
    refine mul_le_mul' ?_ hm
    exact (one_mul _).symm.le.trans (mul_le_mul' hK le_rfl)
  exact (not_lt_of_ge (h1.trans (hl.trans hu))) (hscale r hr hsmall)

end Kolmogorov.PointToSet
