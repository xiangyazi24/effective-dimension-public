/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowGraphNormalize
import EffectiveDimension.Projections.FixedWindowUnit

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- The fixed-window graph form of Csörnyei–Stull,
arXiv:2508.18228v4, Theorem 3.7, equation (14).
For a fixed incident graph pair, an all-level lower point rate
with logarithmic deficit and an eventual mixed conditional line rate
on the original fractional window imply the incidence gain with
absolute loss `12*eps*n`. The fixed rational chart and the strictly
smaller internal line rate are chosen before the precision; all
logarithmic chart and unit-square errors are absorbed in the eventual
threshold. The cutoff fraction remains exactly eps throughout. -/
theorem lineIncidence_precision_T37_fixedWindow_graph
    (A : Set ℕ) (x ell : PlanePoint)
    (hi : x 1 = ell 0*x 0+ell 1)
    {s t eps : ℝ} (hs : 0 < s) (ht : 0 < t) (ht2 : t ≤ 2)
    (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hdim : ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
      t*(m : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius m) : ℝ) + D*windowLog m)
    (hwin : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      eps*(n : ℝ) ≤ (m : ℝ) → m ≤ n →
      s*(m : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ell x m n : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N,
      (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ell x n n : ℝ) +
        (phi t s-12*eps)*(n : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A ell
        (dyadicRadius n) : ℝ) := by
  obtain ⟨D,hD,hPoint⟩ := hdim
  obtain ⟨Nwin,hWindow⟩ := hwin
  obtain ⟨X,L,B,hB,hX,hL,hXL,hPointChart,hCondChart,hLineChart⟩ :=
    fw_fixed_graph_normalize A x ell hi
  -- Reduce only the rate, not the cutoff of the window.
  let d : ℝ := min (s/2) (eps/4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdS : d ≤ s/2 := min_le_left _ _
  have hdE : d ≤ eps/4 := min_le_right _ _
  have hs' : 0 < s-d := by
    linarith only [hs,hdS]
  have hRate : phi t s - eps/4 ≤ renWangExponent (s-d) t := by
    change renWangExponent s t - eps/4 ≤ renWangExponent (s-d) t
    exact renWangExponent_perturb (s := s) (t := t)
      (r := s-d) (t' := t) (ε := eps)
      (by linarith only [hdE]) (by linarith only [heps]) heps
  -- The normalized point deficit is fixed before the unit theorem.
  have hDB : 0 ≤ D+B := add_nonneg hD hB
  obtain ⟨c,hc,Nunit,hUnit⟩ :=
    fw_unit_fixedWindow A (s-d) t eps (D+B)
      hs' ht ht2 heps heps1 hDB
  obtain ⟨Nrate,hRateLog⟩ :=
    eventually_log_add_le B 0 (d*eps) hB (mul_pos hd heps)
  obtain ⟨Nerr,hErrLog⟩ :=
    eventually_log_add_le (c+2*B) 0 eps (by positivity) heps
  refine ⟨Nwin+Nunit+Nrate+Nerr, ?_⟩
  intro n hn
  have hPointProfile : ∀ j ≤ n,
      t*(j : ℝ) - (D+B)*windowLog n ≤ fwK A X j := by
    intro j hj
    have hp := hPoint j
    have hchart := hPointChart j
    have hlog := mul_le_mul_of_nonneg_left (windowLog_mono hj) hDB
    linarith only [hp,hchart,hlog]
  have hRateBudget : B*windowLog n ≤ (d*eps)*(n : ℝ) := by
    simpa only [windowLog, add_zero] using hRateLog n (by omega)
  have hLineProfile : ∀ m ≤ n, eps*(n : ℝ) ≤ (m : ℝ) →
      (s-d)*(m : ℝ) ≤ fwC A L X m n := by
    intro m hm hcut
    have h := hWindow n m (by omega) hcut hm
    have hchart := hCondChart m n hm
    have hgap := mul_le_mul_of_nonneg_left hcut hd.le
    linarith only [h,hchart,hgap,hRateBudget]
  have hGain := hUnit n (by omega) X L hX hL hXL
    hPointProfile hLineProfile
  have hDiag := hCondChart n n le_rfl
  have hUncond := hLineChart n
  -- Pay the unit logarithmic error and both chart transfers once.
  have hError : (c+2*B)*windowLog n ≤ eps*(n : ℝ) := by
    simpa only [windowLog, add_zero] using hErrLog n (by omega)
  have hExponent :
      (phi t s - 12*eps)*(n : ℝ) + eps*(n : ℝ) ≤
        (renWangExponent (s-d) t - 8*eps)*(n : ℝ) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hRate,heps]) (Nat.cast_nonneg n)
  linarith only [hGain,hDiag,hUncond,hError,hExponent]

end
end Kolmogorov.PointToSet
