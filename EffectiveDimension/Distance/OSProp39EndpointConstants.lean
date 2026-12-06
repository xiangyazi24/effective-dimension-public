/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.MetricEnergy

/-!
# Orponen–Shmerkin, Proposition 3.9: the endpoint exponent

The dyadic-annulus constant at the subcritical exponent
`κ = s - s/(n+1)` is at most a constant depending on `s` times `n`.
At scale `δ = 2⁻ⁿ` this choice costs at most a factor two in `δ^{-κ}`.
-/

open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- Orponen–Shmerkin, Proposition 3.9: moving the exponent below `s` by the
reciprocal of the dyadic scale parameter incurs an energy constant of order
`n` and at most a factor two in the projected count. -/
theorem os39_endpoint_exponent {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∃ κ : ℝ,
      0 < κ ∧ κ < s ∧ (energyConst κ s).toReal ≤ A * n ∧
      ((1 / 2 : ℝ) ^ n) ^ (-s) ≤ 2 * ((1 / 2 : ℝ) ^ n) ^ (-κ) := by
  let d := s * Real.log 2
  have hd : 0 < d := mul_pos hs (Real.log_pos (by norm_num))
  refine ⟨4 * (1 + d) / d, by positivity, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) + 1 := by linarith
  let κ := s - s / ((n : ℝ) + 1)
  let x := d / ((n : ℝ) + 1)
  have hx : 0 < x := div_pos hd hnpos
  have hκ : 0 < κ := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hnpos).2
    nlinarith [mul_pos hs (show (0 : ℝ) < n by linarith)]
  have hκs : κ < s := sub_lt_self _ (div_pos hs hnpos)
  have hq : (2 : ℝ) ^ (κ - s) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [κ, x, d]
    ring
  have hq1 : (2 : ℝ) ^ (κ - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqE : ENNReal.ofReal ((2 : ℝ) ^ (κ - s)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1.le
  have hq_bound : (2 : ℝ) ^ (κ - s) ≤ 1 / (1 + x) := by
    rw [hq, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  have hI : (1 - (2 : ℝ) ^ (κ - s))⁻¹ ≤ (1 + x) / x := by
    rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hq1) hx]
    have hb := (le_div_iff₀ (show 0 < 1 + x by linarith)).1 hq_bound
    linarith
  have hx_le : x ≤ d := by
    apply (div_le_iff₀ hnpos).2
    nlinarith [mul_nonneg hd.le (show (0 : ℝ) ≤ n by linarith)]
  have h2κ : (2 : ℝ) ^ κ ≤ 2 := by
    calc (2 : ℝ) ^ κ ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 := Real.rpow_one _
  refine ⟨κ, hκ, hκs, ?_, ?_⟩
  · calc
      (energyConst κ s).toReal = (2 : ℝ) ^ κ * (1 - (2 : ℝ) ^ (κ - s))⁻¹ := by
        rw [energyConst, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_sub_of_le hqE ENNReal.one_ne_top, ENNReal.toReal_one,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      _ ≤ 2 * ((1 + x) / x) := mul_le_mul h2κ hI (by positivity) (by norm_num)
      _ = 2 * (1 + x) * ((n : ℝ) + 1) / d := by
        dsimp [x]
        field_simp [hd.ne', hnpos.ne']
      _ ≤ 2 * (1 + d) * (2 * (n : ℝ)) / d := by
        gcongr
        linarith
      _ = 4 * (1 + d) / d * n := by ring
  · have hδ : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hgap : (n : ℝ) * (s - κ) ≤ 1 := by
      have he : (n : ℝ) * (s - κ) = s * n / ((n : ℝ) + 1) := by
        dsimp [κ]
        ring
      rw [he, div_le_iff₀ hnpos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (show (0 : ℝ) ≤ n by linarith)]
    have he : -(n : ℝ) * (-s) = -(n : ℝ) * (-κ) + (n : ℝ) * (s - κ) := by ring
    simp only [hδ, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hfac : (2 : ℝ) ^ ((n : ℝ) * (s - κ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((n : ℝ) * (s - κ)) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
        _ = 2 := Real.rpow_one _
    calc _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (-κ)) * 2 :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = _ := mul_comm _ _

end Kolmogorov.PointToSet
