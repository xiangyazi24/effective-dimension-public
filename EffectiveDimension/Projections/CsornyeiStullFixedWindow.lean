/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowGraph
import EffectiveDimension.Projections.CsornyeiStullDirectionWindow

namespace Kolmogorov.PointToSet
open scoped Computability ENNReal
noncomputable section

local notation "K[" A "," z "," r "]" =>
  (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)

local notation "C[" A "," z "," x "," m "," n "]" =>
  (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A z x m n : ℝ)

/-- Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, equation (14),
in the literal fixed-window form. For a physical pin of effective lower
dimension strictly above t and an incident line in either graph chart,
an eventual lower conditional rate s for its oriented unit direction
on the window eps*n ≤ m ≤ n implies an eventual line information gain
of (phi t s - 16*eps)*n. Both orientations are allowed. The proof
retains the original cutoff eps, charges the finite chart and direction
comparisons, and absorbs their logarithmic errors into the eventual
resolution threshold, using the same base oracle throughout. -/
theorem csornyeiStull_theorem37_fixedWindow
    (A : Set ℕ) (chart reversed : Bool) (x ell : PlanePoint)
    (hinc : (radialChartPoint chart x) 1 =
      ell 0 * (radialChartPoint chart x) 0 + ell 1)
    {t s : ℝ} (ht : 0 < t)
    (hdim : ENNReal.ofReal t <
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hs : 0 < s) (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hwin : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      eps*(n : ℝ) ≤ (m : ℝ) → m ≤ n →
      s*(m : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A
          (radialLineDirectionMap chart reversed ell) x m n : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N,
      (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ell x n n : ℝ) +
        (phi t s-16*eps)*(n : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A ell
        (dyadicRadius n) : ℝ) := by
  let y := radialChartPoint chart x
  have hdimUpper :
      (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ 2 :=
    plane_effective_lower_dimension_le_two A x
  have hdimFinite :
      (staticPointDimensions (euclideanPresentation 2) A x).1 ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hdimUpper
  have ht2 : t ≤ 2 := by
    have h := (ENNReal.ofReal_lt_iff_lt_toReal ht.le
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp (hdim.trans_le hdimUpper)
    simpa using h.le
  let q : ℝ := (staticPointDimensions (euclideanPresentation 2) A x).1.toReal
  have htq : t < q :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht.le hdimFinite).mp hdim
  have hq0 : 0 ≤ q := ht.le.trans htq.le
  have hqDim : ENNReal.ofReal q ≤
      (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    (ENNReal.ofReal_toReal hdimFinite).le
  obtain ⟨B,hPoint⟩ := staticPointDimension_linear_lower
    2 A x q hq0 hqDim (q-t) (sub_pos.mpr htq)
  rw [show q-(q-t) = t by ring] at hPoint
  obtain ⟨a,ha,hK⟩ := chart_precision_transfer A chart
  obtain ⟨b,hb,hC⟩ := chart_conditional_transfer A chart
  have hlog1 (m : ℕ) : 1 ≤ windowLog m := by
    calc
      1 = windowLog 0 := by
        unfold windowLog
        rw [Nat.cast_zero, zero_add,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      _ ≤ windowLog m := windowLog_mono (Nat.zero_le m)
  -- The all-scale physical deficit is constant, hence logarithmic.
  have hdimChart : ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
      t*(m : ℝ) ≤ K[A,y,m] + D*windowLog m := by
    refine ⟨max B 0+2*a, by positivity, ?_⟩
    intro m
    have hback := hK y m
    rw [show radialChartPoint chart y = x from
      radialChartPoint_involutive chart x] at hback
    change K[A,x,m] ≤ K[A,y,m] + a*windowLog m + a at hback
    have hBscale : B ≤ max B 0*windowLog m :=
      (le_max_left B 0).trans (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hlog1 m) (le_max_right B 0))
    have hcost : a ≤ a*windowLog m :=
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hlog1 m) ha
    linarith only [hPoint m,hBscale,hback,hcost]
  obtain ⟨c,hc,hDirection⟩ := radialLineDirection_conditional_le A chart reversed
  obtain ⟨Nwin,hWindow⟩ := hwin
  let d : ℝ := min (s/2) (eps/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdS : d ≤ s/2 := min_le_left _ _
  have hdE : d ≤ eps/2 := min_le_right _ _
  have hs' : 0 < s-d := by linarith only [hs,hdS]
  obtain ⟨Nrate,hRateLog⟩ :=
    eventually_log_add_le (b+c) (b+c) (d*eps)
      (add_nonneg hb hc) (mul_pos hd heps)
  -- The original window is kept: only its lower rate is decreased.
  have hwinChart : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      eps*(n : ℝ) ≤ (m : ℝ) → m ≤ n →
      (s-d)*(m : ℝ) ≤ C[A,ell,y,m,n] := by
    refine ⟨Nwin+Nrate, ?_⟩
    intro n m hn hcut hmn
    have hdir := hDirection x ell m n hmn
    change C[A,radialLineDirectionMap chart reversed ell,x,m,n] ≤
      C[A,ell,x,m,n] + c*windowLog n+c at hdir
    have hcond := hC ell x m n hmn
    change C[A,ell,x,m,n] ≤
      C[A,ell,y,m,n] + b*windowLog n+b at hcond
    have hbudget : (b+c)*windowLog n+(b+c) ≤
        (d*eps)*(n : ℝ) := by
      simpa only [windowLog] using hRateLog n (by omega)
    have hgap := mul_le_mul_of_nonneg_left hcut hd.le
    linarith only [hWindow n m (by omega) hcut hmn,hdir,hcond,hbudget,hgap]
  obtain ⟨Ngraph,hGraph⟩ :=
    lineIncidence_precision_T37_fixedWindow_graph A y ell
      hinc hs' ht ht2 heps heps1 hdimChart hwinChart
  obtain ⟨Nerr,hErr⟩ := eventually_log_add_le b b eps hb heps
  have hphi : phi t s - eps/2 ≤ phi t (s-d) := by
    change renWangExponent s t - eps/2 ≤ renWangExponent (s-d) t
    have h := renWangExponent_perturb (s := s) (t := t)
      (r := s-d) (t' := t) (ε := 2*eps)
      (by linarith only [hdE]) (by linarith only [heps]) (by positivity)
    linarith only [h]
  refine ⟨Ngraph+Nerr, ?_⟩
  intro n hn
  have hcond := hC ell x n n le_rfl
  change C[A,ell,x,n,n] ≤ C[A,ell,y,n,n] + b*windowLog n+b at hcond
  have hbudget : b*windowLog n+b ≤ eps*(n : ℝ) :=
    by simpa only [windowLog] using hErr n (by omega)
  have hgain :
      (phi t s-16*eps)*(n : ℝ) + eps*(n : ℝ) ≤
        (phi t (s-d)-12*eps)*(n : ℝ) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hphi,heps]) (Nat.cast_nonneg n)
  linarith only [hGraph n (by omega),hcond,hbudget,hgain]

end
end Kolmogorov.PointToSet
