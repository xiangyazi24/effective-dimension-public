/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separation parameters in the line enumeration inequality

For Lutz–Stull, arXiv:1612.00143v3, Lemma 6, a rational-slope
competitor controls the large-separation regime. When the separation
parameter is small, the logarithmic error is paid by the saving in
the description of a hit.
-/

namespace Kolmogorov.PointToSet

private theorem lineEnumeration_rate_product (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    min 2 (min (2 * ε) (η + ε)) * (1 - η + ε) ≤ 4 * ε := by
  let m := min 2 (min (2 * ε) (η + ε))
  change m * _ ≤ _
  have hm0 : 0 ≤ m := le_min (by norm_num) (le_min (by positivity) (by positivity))
  have hm2 : m ≤ 2 := min_le_left _ _
  have hmε : m ≤ 2 * ε := (min_le_right _ _).trans (min_le_left _ _)
  have hms : m ≤ η + ε := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hs : 1 ≤ η + ε
  · nlinarith only [mul_nonneg hm0 (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr hm2) hε]
  · have hs' : 0 ≤ 1 - (η + ε) := by linarith only [hs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmε) hs',
      mul_nonneg (sub_nonneg.mpr hms) hε, hε]

/-- Combine a bound from the number of compatible descriptions with the
complexity of one fixed incident competitor at logarithmic distance at most
two. The logarithmic allowance is independent of the separation parameter. -/
theorem lineEnumeration_rate_bound {D r ε η δ t E B : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 < δ) (ht : t ≤ 2)
    (hB : 0 ≤ B)
    (hcost : D ≤ min 2 (min (2 * ε) (η + ε)) * r + E)
    (hcomp : δ * (r - t) ≤ (1 - η + ε) * r + B) :
    D ≤ (4 * ε / δ) * r + E + 2 * B + 4 := by
  let m := min 2 (min (2 * ε) (η + ε))
  have hm0 : 0 ≤ m := le_min (by norm_num) (le_min (by positivity) (by positivity))
  have hm2 : m ≤ 2 := min_le_left _ _
  have hmε : m ≤ 2 * ε := (min_le_right _ _).trans (min_le_left _ _)
  change D ≤ m * r + E at hcost
  by_cases hδ₁ : δ ≤ 1
  · have hm : m ≤ 4 * ε / δ := (le_div_iff₀ hδ).mpr (by
      nlinarith only [hmε, mul_nonneg hm0 (sub_nonneg.mpr hδ₁), hε])
    linarith only [hcost, mul_le_mul_of_nonneg_right hm hr, hB]
  · have hδ' : 1 ≤ δ := le_of_lt (lt_of_not_ge hδ₁)
    have hp : m * (1 - η + ε) ≤ 4 * ε := lineEnumeration_rate_product ε η hε hη
    have haux : m * (r - t) ≤ (4 * ε * r + 2 * B) / δ := by
      apply (le_div_iff₀ hδ).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hcomp hm0,
        mul_le_mul_of_nonneg_right hp hr, mul_le_mul_of_nonneg_right hm2 hB]
    have ht' : m * t ≤ 4 := by nlinarith only [mul_le_mul_of_nonneg_left ht hm0, hm2]
    have hB' : (2 * B) / δ ≤ 2 * B := (div_le_iff₀ hδ).mpr (by
      nlinarith only [mul_nonneg hB (sub_nonneg.mpr hδ')])
    rw [add_div, mul_div_right_comm (4 * ε) r δ] at haux
    linarith only [haux, hB', ht', hcost]

/-- A bound on the enumeration index may be combined with the parameter
budget, the ambient two-dimensional bound and the compression saving. -/
theorem lineEnumeration_rate_minimum {D K logN r ε η E c d : ℝ}
    (hE : 0 ≤ E) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdesc : D ≤ logN + E) (hindex : logN ≤ K + c)
    (hamb : K ≤ 2 * r + d) (hparam : K ≤ (η + ε) * r)
    (hcompressed : logN ≤ 2 * ε * r + E) :
    D ≤ min 2 (min (2 * ε) (η + ε)) * r + (2 * E + c + d) := by
  rcases le_total 2 (min (2 * ε) (η + ε)) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    rcases le_total (2 * ε) (η + ε) with hε | hη
    · rw [min_eq_left hε]
      linarith
    · rw [min_eq_right hη]
      linarith

end Kolmogorov.PointToSet
