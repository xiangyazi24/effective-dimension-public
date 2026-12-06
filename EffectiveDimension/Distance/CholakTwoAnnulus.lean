/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-annulus inversion in coordinates aligned with the centres

The centres are `(0, 0)` and `(h, 0)`, with `h > 0`. Squared radii
at both centres fix the longitudinal coordinate by subtraction. If
the reference point has transverse magnitude at least `τ > 0`, then
the two signed possibilities for the other transverse coordinate
lie in two explicitly bounded intervals related by reflection.

This is the scalar quantitative geometry needed after a pair of
separated centres is available. It does not assert the existence of
those centres, the cardinality/decoding step, or the printed Theorem 3.
It accepts squared-radius bands, so it makes no claim about converting
arbitrary radius tolerances without a bound on the radii.
-/

namespace Kolmogorov.PointToSet.Cholak

private theorem abs_sub_le_sum_abs (a b : ℝ) :
    |a - b| ≤ |a| + |b| := by
  apply abs_le.mpr
  constructor
  · linarith only [neg_abs_le a, le_abs_self b]
  · linarith only [le_abs_self a, neg_abs_le b]

/-- The difference between the two longitudinal coordinates, and the
difference between the absolute transverse coordinates. The bounds
are left in multiplicative form so the quantitative separation
factors are visible. -/
theorem aligned_two_annulus_inverse
    {h τ M E s t s' t' : ℝ}
    (hh : 0 < h) (hE : 0 ≤ E)
    (hs : |s| ≤ M) (hs' : |s'| ≤ M) (ht : τ ≤ |t|)
    (hleft : |(s ^ 2 + t ^ 2) - (s' ^ 2 + t' ^ 2)| ≤ E)
    (hright : |((s - h) ^ 2 + t ^ 2) - ((s' - h) ^ 2 + t' ^ 2)| ≤ E) :
    h * |s - s'| ≤ E ∧
      (h * τ) * |(|t| - |t'|)| ≤ (h + 2 * M) * E := by
  let L : ℝ := (s ^ 2 + t ^ 2) - (s' ^ 2 + t' ^ 2)
  let R : ℝ := ((s - h) ^ 2 + t ^ 2) - ((s' - h) ^ 2 + t' ^ 2)
  change |L| ≤ E at hleft
  change |R| ≤ E at hright
  have hLR : L - R = (2 * h) * (s - s') := by
    dsimp [L, R]
    ring
  have h2h : 0 ≤ (2 : ℝ) * h := mul_nonneg (by norm_num) hh.le
  have hfactor : |L - R| = (2 * h) * |s - s'| := by
    rw [hLR, abs_mul, abs_of_nonneg h2h]
  have hlong : h * |s - s'| ≤ E := by
    have hb : |L - R| ≤ E + E :=
      (abs_sub_le_sum_abs L R).trans (add_le_add hleft hright)
    rw [hfactor] at hb
    nlinarith only [hb]
  have hsum : |s + s'| ≤ 2 * M := by
    have hb : |s + s'| ≤ |s| + |s'| := abs_add_le s s'
    linarith only [hb, hs, hs']
  have htrans_sq :
      h * |t ^ 2 - t' ^ 2| ≤ (h + 2 * M) * E := by
    have heq : t ^ 2 - t' ^ 2 = L - (s ^ 2 - s' ^ 2) := by
      dsimp [L]
      ring
    have hsq : |s ^ 2 - s' ^ 2| = |s - s'| * |s + s'| := by
      rw [← abs_mul]
      congr 1
      ring
    calc
      h * |t ^ 2 - t' ^ 2| ≤ h * (|L| + |s ^ 2 - s' ^ 2|) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_sum_abs L _) hh.le
      _ ≤ h * (E + |s ^ 2 - s' ^ 2|) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft le_rfl) hh.le
      _ = h * E + (h * |s - s'|) * |s + s'| := by rw [hsq]; ring
      _ ≤ h * E + E * (2 * M) := by
        exact add_le_add le_rfl (mul_le_mul hlong hsum (abs_nonneg _) hE)
      _ = (h + 2 * M) * E := by ring
  have habs_factor : (|t| + |t'|) * |(|t| - |t'|)| = |t ^ 2 - t' ^ 2| := by
    calc
      _ = |(|t| + |t'|) * (|t| - |t'|)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg t) (abs_nonneg t'))]
      _ = |(|t|) ^ 2 - (|t'|) ^ 2| := by
        congr 1
        ring
      _ = |t ^ 2 - t' ^ 2| := by simp only [sq_abs]
  have ht_sum : τ ≤ |t| + |t'| :=
    ht.trans (le_add_of_nonneg_right (abs_nonneg t'))
  refine ⟨hlong, ?_⟩
  calc
    (h * τ) * |(|t| - |t'|)| = h * (τ * |(|t| - |t'|)|) := by ring
    _ ≤ h * ((|t| + |t'|) * |(|t| - |t'|)|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_sum (abs_nonneg _)) hh.le
    _ = h * |t ^ 2 - t' ^ 2| := by rw [habs_factor]
    _ ≤ (h + 2 * M) * E := htrans_sq

private theorem exists_reflected_abs_diff (t t' : ℝ) :
    ∃ u : ℝ, (u = t' ∨ u = -t') ∧ |t - u| = |(|t| - |t'|)| := by
  by_cases ht : 0 ≤ t
  · by_cases ht' : 0 ≤ t'
    · exact ⟨t', Or.inl rfl, by rw [abs_of_nonneg ht, abs_of_nonneg ht']⟩
    · exact ⟨-t', Or.inr rfl, by rw [abs_of_nonneg ht, abs_of_neg (lt_of_not_ge ht')]⟩
  · have htn : t < 0 := lt_of_not_ge ht
    by_cases ht' : 0 ≤ t'
    · refine ⟨-t', Or.inr rfl, ?_⟩
      rw [abs_of_neg htn, abs_of_nonneg ht']
      rw [show -t - t' = -(t - -t') by ring, abs_neg]
    · refine ⟨t', Or.inl rfl, ?_⟩
      rw [abs_of_neg htn, abs_of_neg (lt_of_not_ge ht')]
      rw [show -t - -t' = -(t - t') by ring, abs_neg]

/-- Two points lying in the same pair of squared-radius bands.
After reflecting the candidate across the baseline if necessary,
the longitudinal and transverse errors have explicit bounds. -/
theorem aligned_two_annulus_of_common_bands
    {h τ M ε s t s' t' p q : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hs : |s| ≤ M) (hs' : |s'| ≤ M) (ht : τ ≤ |t|)
    (hleft : |s ^ 2 + t ^ 2 - p| ≤ ε)
    (hleft' : |s' ^ 2 + t' ^ 2 - p| ≤ ε)
    (hright : |(s - h) ^ 2 + t ^ 2 - q| ≤ ε)
    (hright' : |(s' - h) ^ 2 + t' ^ 2 - q| ≤ ε) :
    |s - s'| ≤ (2 * ε) / h ∧
      ∃ u : ℝ, (u = t' ∨ u = -t') ∧
        |t - u| ≤ ((h + 2 * M) * (2 * ε)) / (h * τ) := by
  have hL : |(s ^ 2 + t ^ 2) - (s' ^ 2 + t' ^ 2)| ≤ 2 * ε := by
    rw [show (s ^ 2 + t ^ 2) - (s' ^ 2 + t' ^ 2) =
      (s ^ 2 + t ^ 2 - p) - (s' ^ 2 + t' ^ 2 - p) by ring]
    exact (abs_sub_le_sum_abs _ _).trans (by linarith only [hleft, hleft'])
  have hR : |((s - h) ^ 2 + t ^ 2) - ((s' - h) ^ 2 + t' ^ 2)| ≤ 2 * ε := by
    rw [show ((s - h) ^ 2 + t ^ 2) - ((s' - h) ^ 2 + t' ^ 2) =
      ((s - h) ^ 2 + t ^ 2 - q) - ((s' - h) ^ 2 + t' ^ 2 - q) by ring]
    exact (abs_sub_le_sum_abs _ _).trans (by linarith only [hright, hright'])
  obtain ⟨hlong, htrans⟩ :=
    aligned_two_annulus_inverse hh (mul_nonneg (by norm_num) hε) hs hs' ht hL hR
  obtain ⟨u, hu, hm⟩ := exists_reflected_abs_diff t t'
  refine ⟨(le_div_iff₀ hh).mpr ?_, u, hu, (le_div_iff₀ (mul_pos hh hτ)).mpr ?_⟩
  · exact (mul_comm _ _).le.trans hlong
  · rw [hm]
    exact (mul_comm _ _).le.trans htrans

end Kolmogorov.PointToSet.Cholak
