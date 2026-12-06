/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowConfiguration
import EffectiveDimension.Distance.RWPointRobust

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

-- Choose a positive mesh denominator with the prescribed rate loss.
private theorem exists_mesh_denominator {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ r / (d : ℝ) < δ := by
  obtain ⟨d, hdlarge⟩ := exists_nat_gt (r / δ)
  have hd : 0 < (d : ℝ) := lt_trans (div_pos hr hδ) hdlarge
  refine ⟨d, ?_, (div_lt_iff₀ hd).2 ?_⟩
  · exact_mod_cast hd
  · calc
      r < (d : ℝ) * δ := (div_lt_iff₀ hδ).1 hdlarge
      _ = δ * (d : ℝ) := mul_comm _ _

/-- Finite all-level incidence gain for an incident point and line in the
half-open unit-square chart. The arbitrary additive point complexity
deficit is paid with coefficient one. A logarithmic conditional line
deficit is permitted, with its fixed coefficient absorbed in the tube
tolerance at sufficiently large resolutions. The gain is the full
Ren–Wang exponent minus the requested loss. The constants and threshold
are uniform in the incident pair and in the point deficit.

This is the finite all-level gain in the replacement proof of
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, equation (14), obtained
from Propositions 3.4 and 3.6 and the point-robust form of Ren–Wang,
arXiv:2308.08819, Theorem 4.1. -/
theorem fw_finite_gain_allLevels
    (A : Set ℕ) (u v : ℕ) (hv : 0 < v) (hu : 0 < u) (huv : u ≤ v)
    {t loss E : ℝ} (ht : 0 < t) (ht2 : t ≤ 2)
    (hloss : 0 < loss) (hE : 0 ≤ E) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      ∀ (x ell : PlanePoint) (HP : ℝ), 0 ≤ HP →
      InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0 * x 0 + ell 1 →
      (∀ j ≤ n, t * (j : ℝ) - HP ≤ fwK A x j) →
      (∀ j ≤ n, ((u : ℝ)/(v : ℝ)) * (j : ℝ) -
        E*windowLog n ≤ fwC A ell x j n) →
      fwC A ell x n n +
        (renWangExponent ((u : ℝ)/(v : ℝ)) t-loss)*(n : ℝ) -
        HP - c*windowLog n ≤ fwK A ell n := by
  let s : ℝ := (u : ℝ)/(v : ℝ)
  have hvr : 0 < (v : ℝ) := by exact_mod_cast hv
  have hur : 0 < (u : ℝ) := by exact_mod_cast hu
  have huvr : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  have hs : 0 < s := div_pos hur hvr
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    exact (div_le_iff₀ hvr).2 (by simpa only [one_mul] using huvr)
  obtain ⟨eta, heta, Ninc, hInc⟩ :=
    rw_point_robust hs hs1 ht ht2 (show 0 < loss/2 by positivity)
  obtain ⟨dP, hdP, hPmesh⟩ :=
    exists_mesh_denominator ht (show 0 < loss/2 by positivity)
  obtain ⟨dT, hdT, hTmesh⟩ :=
    exists_mesh_denominator hs (show 0 < eta/4 by positivity)
  obtain ⟨a, ha, hConfig⟩ :=
    fw_finite_incidence_configuration A u v dP dT hv hu huv hdP hdT
  obtain ⟨Nlog, hLog⟩ :=
    eventually_log_add_le (E+a) 0 (eta/2) (add_nonneg hE ha) (by positivity)
  refine ⟨2*a+1, by positivity, max Ninc Nlog, ?_⟩
  intro n hn x ell HP hHP hx hell hon hPoint hTube
  have hninc : Ninc ≤ n := le_of_max_le_left hn
  have hnlog : Nlog ≤ n := le_of_max_le_right hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog0 : 0 ≤ windowLog n := windowLog_nonneg n
  have hlog1 : 1 ≤ windowLog n := by
    calc
      1 = windowLog 0 := by
        unfold windowLog
        rw [Nat.cast_zero, zero_add,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      _ ≤ windowLog n := windowLog_mono (Nat.zero_le n)
  obtain ⟨P, T, M, hM, hunit, hP, hNice, hMbound, hTbound⟩ :=
    hConfig n x ell t HP (E*windowLog n) ht.le ht2 hHP
      (mul_nonneg hE hlog0) hx hell hon hPoint hTube
  have hTexp : E*windowLog n + s*(n : ℝ)/(dT : ℝ) +
      a*windowLog n ≤ eta*(n : ℝ) := by
    calc
      _ = (E+a)*windowLog n + (s/(dT : ℝ))*(n : ℝ) := by ring
      _ ≤ (eta/2)*(n : ℝ) + (eta/4)*(n : ℝ) :=
        add_le_add (by simpa only [windowLog, add_zero] using hLog n hnlog)
          (mul_le_mul_of_nonneg_right hTmesh.le hn0)
      _ = (eta/2+eta/4)*(n : ℝ) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (by linarith only [heta]) hn0
  have hNice' : OSNice n s ((2 : ℝ)^(eta*(n : ℝ))) M P T := by
    intro p hp
    obtain ⟨F, hFT, hF, hcard, hmeet⟩ := hNice p hp
    refine ⟨F, hFT, hF.mono_const ?_, hcard, hmeet⟩
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hTexp
  -- Retain the full point defect in the point concentration constant.
  let D : ℝ := HP + t*(n : ℝ)/(dP : ℝ) + a*windowLog n
  have hdPr : 0 < (dP : ℝ) := by exact_mod_cast hdP
  have hD0 : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg
      (add_nonneg hHP (div_nonneg (mul_nonneg ht.le hn0) hdPr.le))
      (mul_nonneg ha hlog0)
  have hCP : 1 ≤ (2 : ℝ)^D := Real.one_le_rpow one_le_two hD0
  let g : ℝ := (renWangExponent s t-loss/2)*(n : ℝ)
  have hGain : (M : ℝ)*(2 : ℝ)^g ≤ (2 : ℝ)^D * (T.card : ℝ) :=
    hInc n hninc ((2 : ℝ)^D) hCP P T M hM hunit hP hNice'
  -- Compose the cardinality inequalities directly on the exponential scale.
  have hExp :
      (2 : ℝ)^(fwC A ell x n n - a*windowLog n + g) ≤
        (2 : ℝ)^(D + (fwK A ell n+1)) := by
    calc
      _ = (2 : ℝ)^(fwC A ell x n n - a*windowLog n) * (2 : ℝ)^g :=
        Real.rpow_add (by norm_num) _ _
      _ ≤ (M : ℝ)*(2 : ℝ)^g :=
        mul_le_mul_of_nonneg_right hMbound (by positivity)
      _ ≤ (2 : ℝ)^D * (T.card : ℝ) := hGain
      _ ≤ (2 : ℝ)^D * (2 : ℝ)^(fwK A ell n+1) :=
        mul_le_mul_of_nonneg_left hTbound (by positivity)
      _ = _ := (Real.rpow_add (by norm_num) _ _).symm
  have hCombined : fwC A ell x n n - a*windowLog n +
      (renWangExponent s t-loss/2)*(n : ℝ) ≤
      D + (fwK A ell n+1) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hExp
  have hPointMesh : t*(n : ℝ)/(dP : ℝ) ≤ (loss/2)*(n : ℝ) := by
    calc
      _ = (t/(dP : ℝ))*(n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPmesh.le hn0
  have hDupper : D ≤ HP + (loss/2)*(n : ℝ) + a*windowLog n := by
    dsimp only [D]
    linarith only [hPointMesh]
  -- Pay the two logarithmic extraction losses and the catalogue overhead.
  change fwC A ell x n n +
    (renWangExponent s t-loss)*(n : ℝ) -
    HP - (2*a+1)*windowLog n ≤ fwK A ell n
  calc
    _ = (fwC A ell x n n - a*windowLog n +
          (renWangExponent s t-loss/2)*(n : ℝ)) -
        (HP + (loss/2)*(n : ℝ) + a*windowLog n) - windowLog n := by ring
    _ ≤ (D + (fwK A ell n+1)) -
        (HP + (loss/2)*(n : ℝ) + a*windowLog n) - windowLog n :=
      sub_le_sub_right (sub_le_sub_right hCombined _) _
    _ ≤ (HP + (loss/2)*(n : ℝ) + a*windowLog n + (fwK A ell n+1)) -
        (HP + (loss/2)*(n : ℝ) + a*windowLog n) - windowLog n :=
      by linarith only [hDupper]
    _ = fwK A ell n + 1 - windowLog n := by ring
    _ ≤ _ := by linarith only [hlog1]

end
end Kolmogorov.PointToSet
