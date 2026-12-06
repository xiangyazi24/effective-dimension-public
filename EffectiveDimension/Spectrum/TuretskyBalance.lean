/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.TuretskyBalanceBounds

/-!
# Balancing precision complexity at rate one

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Theorem 1, citing Turetsky. The same limit has an all-precision lower bound
and a cofinal upper bound. The hypotheses are local gain, stability,
and the density of points of dimension at most one.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal
open Kolmogorov.Gale (natRate frequently_real_lt_of_liminf_natRate_lt
  liminf_natRate_le_of_frequently_linear_slack)

namespace TuretskyBalanceSequence

variable {n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin n))} {M Cg Cs : ℝ}

private theorem precision_interval (t : TuretskyBalanceSequence Z M Cg Cs) {r : ℕ}
    (hr : t.precision 0 ≤ r) : ∃ i, t.precision i ≤ r ∧ r < t.precision (i + 1) := by
  have hex := (t.strictMono_precision.tendsto_atTop.eventually_gt_atTop r).exists
  let j := Nat.find hex
  have hj : r < t.precision j := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra! hn
    have hzero : j = 0 := by omega
    rw [hzero] at hj
    omega
  refine ⟨j - 1, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show j - 1 < j by omega))
  · simpa only [show j - 1 + 1 = j by omega] using hj

private theorem endpoint_deficit_le (t : TuretskyBalanceSequence Z M Cg Cs)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hstable : TuretskyPrecisionStability n M Cs)
    (x : EuclideanSpace ℝ (Fin n)) (hclose : ∀ i, dist x (t.point i) ≤ 2 * M * dyadicRadius (t.precision i))
    (i : ℕ) :
    (t.precision i : ℝ) - (turetskyPrecision x (t.precision i) : ℝ) ≤
      (t.precision 0 : ℝ) + ((Cg + Cs + 1) * (i : ℝ) + Cs) * turetskyLog (t.precision i) := by
  have hnear := (abs_le.mp (hstable x (t.point i) (t.precision i) (hclose i))).1
  have hdeficit := t.precision_deficit hCg hCs i
  linarith only [hnear, hdeficit]

private theorem deficit_and_increment_le (t : TuretskyBalanceSequence Z M Cg Cs)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (i r : ℕ) (hr : t.precision i ≤ r) :
    (t.precision 0 : ℝ) + ((Cg + Cs + 1) * (i : ℝ) + Cs) * turetskyLog (t.precision i) +
      ((i : ℝ) + 1) ≤ ((t.precision 0 : ℝ) + (Cg + Cs + 1) + Cs + 1) *
        ((i : ℝ) + 1) * turetskyLog r := by
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hcoef : 0 ≤ (Cg + Cs + 1) * (i : ℝ) + Cs := by positivity
  have hL := turetskyLog_one_le r
  have hL0 : 0 ≤ turetskyLog r := by linarith
  have hIL : 1 ≤ ((i : ℝ) + 1) * turetskyLog r := by
    have h := mul_le_mul (show (1 : ℝ) ≤ (i : ℝ) + 1 by linarith) hL zero_le_one (by positivity)
    simpa only [one_mul] using h
  have hinit := mul_le_mul_of_nonneg_left hIL (Nat.cast_nonneg (α := ℝ) (t.precision 0))
  have hLmono := mul_le_mul_of_nonneg_left (turetskyLog_mono hr) hcoef
  have hcoeff : (Cg + Cs + 1) * (i : ℝ) + Cs ≤
      (Cg + Cs + 1 + Cs) * ((i : ℝ) + 1) := by
    nlinarith only [hCg, hCs, mul_nonneg hi0 hCs]
  have hmul := mul_le_mul_of_nonneg_right hcoeff hL0
  have hinc := mul_le_mul_of_nonneg_left hL (show 0 ≤ (i : ℝ) + 1 by positivity)
  linarith only [hinit, hLmono, hmul, hinc]

private theorem eventually_stage_error_le (t : TuretskyBalanceSequence Z M Cg Cs)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ i, t.precision i ≤ r →
      ((t.precision 0 : ℝ) + (Cg + Cs + 1) + Cs + 1) * ((i : ℝ) + 1) * turetskyLog r ≤
        ε * (r : ℝ) := by
  let C := (t.precision 0 : ℝ) + (Cg + Cs + 1) + Cs + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hdiv : 0 < ε / (4 * C) := by positivity
  filter_upwards [turetskyLog_eventually_le_sqrt (ε / (4 * C)) hdiv,
    eventually_ge_atTop (1 : ℕ)] with r hlog hr i hi
  change C * ((i : ℝ) + 1) * turetskyLog r ≤ ε * (r : ℝ)
  have hidx := t.index_le_sqrt i r hi hr
  have hL0 : 0 ≤ turetskyLog r := (by norm_num : (0 : ℝ) ≤ 1).trans (turetskyLog_one_le r)
  have hmul := mul_le_mul hidx hlog hL0 (show 0 ≤ 4 * Real.sqrt (r : ℝ) by positivity)
  calc
    C * ((i : ℝ) + 1) * turetskyLog r = C * (((i : ℝ) + 1) * turetskyLog r) := by ring
    _ ≤ C * (4 * Real.sqrt (r : ℝ) * (ε / (4 * C) * Real.sqrt (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hmul hC.le
    _ = ε * (Real.sqrt (r : ℝ)) ^ 2 := by
      field_simp [hC.ne']
    _ = ε * (r : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg r)]

/-- The limit has the lower rate one bound at all sufficiently fine scales.
The interior of a long crossing interval is controlled from its far endpoint. -/
theorem eventually_lower_rate (t : TuretskyBalanceSequence Z M Cg Cs)
    (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hstable : TuretskyPrecisionStability n M Cs)
    (x : EuclideanSpace ℝ (Fin n)) (hclose : ∀ i, dist x (t.point i) ≤ 2 * M * dyadicRadius (t.precision i))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, (1 - ε) * (r : ℝ) ≤ (turetskyPrecision x r : ℝ) := by
  filter_upwards [t.eventually_stage_error_le hCg hCs ε hε,
    eventually_ge_atTop (t.precision 0)] with r herr hr
  obtain ⟨i, hri, hnext⟩ := t.precision_interval hr
  have hbudget := (t.deficit_and_increment_le hCg hCs i r hri).trans (herr i hri)
  have hend := t.endpoint_deficit_le hCg hCs hstable x hclose i
  by_cases hlow : turetskyPrecision (t.point i) (t.precision i) ≤ t.precision i
  · have hstep := ((t.step i).rise hlow).1
    have hgapNat : r ≤ t.precision i + (i + 1) := by omega
    have hgap : (r : ℝ) ≤ (t.precision i : ℝ) + ((i : ℝ) + 1) := by exact_mod_cast hgapNat
    have hmono : (turetskyPrecision x (t.precision i) : ℝ) ≤ (turetskyPrecision x r : ℝ) := by
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone n ∅ x (t.precision i) r hri
    linarith only [hgap, hmono, hbudget, hend]
  · by_cases heq : r = t.precision i
    · have hpos : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      rw [heq] at hbudget ⊢
      linarith only [hpos, hbudget, hend]
    · have hdist : dist x (t.point (i + 1)) ≤ 2 * M * dyadicRadius r :=
        (hclose (i + 1)).trans (mul_le_mul_of_nonneg_left (dyadicRadius_antitone hnext.le) (by positivity))
      have hnear := (abs_le.mp (hstable x (t.point (i + 1)) r hdist)).1
      have hwindow := ((t.step i).crossing (lt_of_not_ge hlow)).2.2 r (by omega) hnext
      have hK : (r : ℝ) < (turetskyPrecision (t.point (i + 1)) r : ℝ) := by exact_mod_cast hwindow
      have hcoeff : Cs ≤ ((t.precision 0 : ℝ) + (Cg + Cs + 1) + Cs + 1) * ((i : ℝ) + 1) := by
        have hi : (0 : ℝ) ≤ i := by positivity
        have hinit : (0 : ℝ) ≤ t.precision 0 := by positivity
        nlinarith only [hCs, hCg, hinit, hi, mul_nonneg hCs hi, mul_nonneg hCg hi, mul_nonneg hinit hi]
      have hcost := mul_le_mul_of_nonneg_right hcoeff
        ((by norm_num : (0 : ℝ) ≤ 1).trans (turetskyLog_one_le r))
      linarith only [hnear, hK, hcost, herr i hri]

/-- Infinitely many stage endpoints supply precision complexity at rate at
most one plus any prescribed positive error. -/
theorem frequently_upper_rate (t : TuretskyBalanceSequence Z M Cg Cs)
    (hCs : 0 ≤ Cs) (hstable : TuretskyPrecisionStability n M Cs)
    (x : EuclideanSpace ℝ (Fin n)) (hclose : ∀ i, dist x (t.point i) ≤ 2 * M * dyadicRadius (t.precision i))
    (u : ℝ) (hu : 1 < u) :
    ∃ᶠ r : ℕ in atTop, (turetskyPrecision x r : ℝ) ≤ u * (r : ℝ) := by
  have hC : 0 < Cs + 1 := by linarith
  have hε : 0 < (u - 1) / (Cs + 1) := div_pos (sub_pos.mpr hu) hC
  have hev : ∀ᶠ r : ℕ in atTop, Cs * turetskyLog r ≤ (u - 1) * (r : ℝ) := by
    filter_upwards [turetskyLog_eventually_le_sqrt ((u - 1) / (Cs + 1)) hε,
      eventually_ge_atTop (1 : ℕ)] with r hlog hr
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have hroot : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr0).mp
      rw [Real.sq_sqrt hr0]
      nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr')]
    calc
      Cs * turetskyLog r ≤ (Cs + 1) * turetskyLog r := mul_le_mul_of_nonneg_right
        (by linarith) ((by norm_num : (0 : ℝ) ≤ 1).trans (turetskyLog_one_le r))
      _ ≤ (Cs + 1) * ((u - 1) / (Cs + 1) * Real.sqrt (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog hC.le
      _ = (u - 1) * Real.sqrt (r : ℝ) := by field_simp
      _ ≤ (u - 1) * (r : ℝ) := mul_le_mul_of_nonneg_left hroot (sub_nonneg.mpr hu.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  apply frequently_atTop.mpr
  intro R
  obtain ⟨i, hi⟩ := (t.strictMono_precision.tendsto_atTop.eventually_ge_atTop (max R N)).exists
  obtain ⟨j, hij, -, hj⟩ := t.low_at_or_after i
  have hj' := hi.trans (t.strictMono_precision.monotone hij)
  refine ⟨t.precision j, (le_max_left R N).trans hj', ?_⟩
  have hnear := (abs_le.mp (hstable x (t.point j) (t.precision j) (hclose j))).2
  have hlow : (turetskyPrecision (t.point j) (t.precision j) : ℝ) ≤ (t.precision j : ℝ) := by exact_mod_cast hj
  linarith only [hnear, hlow, hN _ ((le_max_right R N).trans hj')]

end TuretskyBalanceSequence

/-- A closed set with local information gain, fixed-precision stability, and
locally dense points of dimension at most one contains a dimension-one point. -/
theorem turetsky_exists_dimensionOne_of_local_gain {n : ℕ} (Z : Set (EuclideanSpace ℝ (Fin n)))
    (hZ : IsClosed Z) (p₀ : EuclideanSpace ℝ (Fin n)) (hp₀ : p₀ ∈ Z) (l₀ : ℕ)
    (M Cg Cs : ℝ) (hM : 0 < M) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs)
    (hgain : TuretskyLocalGain Z p₀ l₀ M Cg) (hstable : TuretskyPrecisionStability n M Cs)
    (hdense : TuretskyLowDimensionDense Z) : ∃ x ∈ Z, turetskyDimension x = 1 := by
  by_contra! hnone
  obtain ⟨t, -⟩ := exists_turetskyBalanceSequence hp₀ hM hCs hgain hstable hdense hnone
  obtain ⟨x, hx, -, hclose⟩ := t.exists_limit hM.le hZ
  apply hnone x hx
  have hu : turetskyDimension x ≤ 1 := by
    rw [turetskyDimension_eq_liminf, ← ENNReal.ofReal_one]
    apply liminf_natRate_le_of_frequently_linear_slack (c := 0)
    intro u hu
    simpa only [add_zero] using t.frequently_upper_rate hCs hstable x hclose u hu
  apply le_antisymm hu
  by_contra! hlt
  let d := turetskyDimension x
  have hdtop : d ≠ ⊤ := ne_top_of_lt hlt
  have hdreal : d.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hdtop ENNReal.one_ne_top).mpr hlt
  let u := (d.toReal + 1) / 2
  have hu₁ : u < 1 := by dsimp [u]; linarith
  have hdu : d.toReal < u := by dsimp [u]; linarith
  have hlim : liminf (natRate (turetskyPrecision x)) atTop < ENNReal.ofReal u := by
    rw [← turetskyDimension_eq_liminf]
    change d < ENNReal.ofReal u
    rw [← ENNReal.ofReal_toReal hdtop]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hdu
  have hf := frequently_real_lt_of_liminf_natRate_lt (turetskyPrecision x) u hlim
  have hl := t.eventually_lower_rate hM.le hCg hCs hstable x hclose (1 - u) (sub_pos.mpr hu₁)
  obtain ⟨r, h₁, h₂⟩ := (hf.and_eventually hl).exists
  linarith only [h₁, h₂]

end Kolmogorov.PointToSet
