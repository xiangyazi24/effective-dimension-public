/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

namespace Kolmogorov.PointToSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalization is stable at a nonzero reference vector. The approximant
need not have any prescribed lower norm (only nonzero norm). -/
theorem normalize_sub_le {v d : E} (hv : v ≠ 0) (hd : d ≠ 0) :
    ‖‖v‖⁻¹ • v - ‖d‖⁻¹ • d‖ ≤ 2 * ‖v-d‖ / ‖d‖ := by
  have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hD : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hratio : (‖v‖⁻¹ - ‖d‖⁻¹) * ‖v‖ = (‖d‖-‖v‖)/‖d‖ := by
    field_simp
  have h₁ : ‖‖v‖⁻¹ • v - ‖d‖⁻¹ • v‖ = |‖d‖-‖v‖| / ‖d‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖v‖⁻¹ - ‖d‖⁻¹) * ‖v‖| := by rw [abs_mul, abs_of_pos hV]
      _ = _ := by rw [hratio, abs_div, abs_of_pos hD]
  have h₂ : ‖‖d‖⁻¹ • v - ‖d‖⁻¹ • d‖ = ‖v-d‖/‖d‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD), div_eq_inv_mul]
  calc
    _ ≤ ‖‖v‖⁻¹ • v - ‖d‖⁻¹ • v‖ + ‖‖d‖⁻¹ • v - ‖d‖⁻¹ • d‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = |‖d‖-‖v‖| / ‖d‖ + ‖v-d‖/‖d‖ := by rw [h₁, h₂]
    _ ≤ ‖v-d‖ / ‖d‖ + ‖v-d‖/‖d‖ := by
      gcongr
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    _ = _ := by ring

/-- An endpoint error radius transfers to the normalized difference. A
separation of at least twice the radius guarantees a nonzero approximant. -/
theorem normalizedDisplacement_error {w z w' z' : E} {δ s : ℝ}
    (hδ : 0 < δ) (hsep : 2*δ ≤ s) (hdata : s ≤ ‖w-z‖)
    (hw : ‖w'-w‖ < δ) (hz : ‖z'-z‖ < δ) :
    w'-z' ≠ 0 ∧
      ‖‖w'-z'‖⁻¹ • (w'-z') - ‖w-z‖⁻¹ • (w-z)‖ < 4*δ/s := by
  have hs : 0 < s := (by positivity : 0 < 2*δ).trans_le hsep
  have hD : 0 < ‖w-z‖ := hs.trans_le hdata
  have hdiff : ‖(w'-z')-(w-z)‖ < 2*δ := by
    rw [show (w'-z')-(w-z) = (w'-w)-(z'-z) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hne : w'-z' ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at hdiff
    exact (not_lt_of_ge (hsep.trans hdata)) hdiff
  refine ⟨hne, (normalize_sub_le hne (norm_pos_iff.mp hD)).trans_lt ?_⟩
  calc
    2 * ‖(w'-z')-(w-z)‖ / ‖w-z‖ < (4*δ) / ‖w-z‖ :=
      (div_lt_div_iff_of_pos_right hD).2 (by linarith)
    _ ≤ 4*δ/s := div_le_div_of_nonneg_left (by positivity) hs hdata

/-- For separation at least 2⁻ᵗ and t ≤ r, endpoints at precision r+1
give normalized displacement error strictly below 2·2⁻⁽ʳ⁻ᵗ⁾. -/
theorem normalizedDisplacement_dyadic {w z w' z' : E} {r t : ℕ}
    (htr : t ≤ r) (hdata : (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖)
    (hw : ‖w'-w‖ < (2 : ℝ)^(-((r+1 : ℕ) : ℤ)))
    (hz : ‖z'-z‖ < (2 : ℝ)^(-((r+1 : ℕ) : ℤ))) :
    w'-z' ≠ 0 ∧ ‖‖w'-z'‖⁻¹ • (w'-z') - ‖w-z‖⁻¹ • (w-z)‖ <
      2 * (2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
  let δ : ℝ := (2 : ℝ)^(-((r+1 : ℕ) : ℤ))
  let s : ℝ := (2 : ℝ)^(-(t : ℤ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsep : 2*δ ≤ s := by
    dsimp [δ, s]
    calc
      _ = (2 : ℝ) ^ (1 + -((r : ℤ)+1)) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hfactor : 4*δ/s = 2 * (2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
    dsimp [δ, s]
    have hn : (2 : ℝ) ≠ 0 := by norm_num
    rw [mul_div_assoc, ← zpow_sub₀ hn, show
      -((r : ℤ)+1) - -(t : ℤ) = -1 + -((r-t : ℕ) : ℤ) by omega,
      zpow_add₀ hn]
    norm_num [zpow_neg, ← mul_assoc]
  simpa only [hfactor] using normalizedDisplacement_error hδ hsep hdata hw hz

end Kolmogorov.PointToSet
