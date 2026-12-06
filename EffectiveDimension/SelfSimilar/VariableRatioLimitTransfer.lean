/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioLimits
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lower-limit interpolation for variable-ratio stopping sequences

The reverse direction in the stopping-time interpolation of
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

noncomputable section

/-- A diverging stopping sequence eventually passes every prescribed
symbolic length. Lutz–Mayordomo (2008), equation (4.21). -/
theorem variableRatioCrossing_exists
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) : ∃ r : ℕ, ell < m (r + 1) := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1
      ((Filter.tendsto_atTop.1 hm) (ell + 1))
  exact ⟨N, lt_of_lt_of_le (Nat.lt_succ_self ell)
    (hN (N + 1) (Nat.le_succ N))⟩

/-- The first stopping interval whose right endpoint exceeds a
given symbolic length. Lutz–Mayordomo (2008), equation (4.21). -/
def variableRatioCrossing
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (ell : ℕ) : ℕ :=
  Nat.find (variableRatioCrossing_exists m hm ell)

/-- The crossing interval lies to the right of its left endpoint.
Lutz–Mayordomo (2008), equation (4.21). -/
theorem variableRatioCrossing_next
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) :
    ell < m (variableRatioCrossing m hm ell + 1) :=
  Nat.find_spec (variableRatioCrossing_exists m hm ell)

/-- The crossing interval starts no later than the given symbolic
length, provided that length is beyond the initial stop.
Lutz–Mayordomo (2008), equation (4.21). -/
theorem variableRatioCrossing_previous
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) (hell : m 0 ≤ ell) :
    m (variableRatioCrossing m hm ell) ≤ ell := by
  classical
  let r := variableRatioCrossing m hm ell
  by_cases hr : r = 0
  · simpa only [r, hr] using hell
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hprev_idx : r - 1 < r := by omega
    have hprev_find :
        r - 1 < Nat.find (variableRatioCrossing_exists m hm ell) := by
      change r - 1 < r
      exact hprev_idx
    have hprev :
        ¬ ell < m ((r - 1) + 1) :=
      Nat.find_min (variableRatioCrossing_exists m hm ell) hprev_find
    have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hrpos
    exact not_lt.mp (by simpa only [heq] using hprev)

/-- The crossing indices tend to infinity. Lutz–Mayordomo (2008),
equation (4.21). -/
private theorem variableRatioCrossing_tendsto
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hmono : Monotone m) :
    Tendsto (variableRatioCrossing m hm) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  filter_upwards [eventually_ge_atTop (m R)] with ell hell
  by_contra hbad
  have hlt : variableRatioCrossing m hm ell < R :=
    Nat.lt_of_not_ge hbad
  have hstep : variableRatioCrossing m hm ell + 1 ≤ R := hlt
  have hle :
      m (variableRatioCrossing m hm ell + 1) ≤ m R :=
    hmono hstep
  have hcross := variableRatioCrossing_next m hm ell
  omega

/-- A lower-limit transfer from stopping indices to all indices.
The reverse inequality is obtained from a vanishing-error lower
comparison at the crossing index, not from a one-sided numerator
bound alone. Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem variableRatio_liminf_stop_transfer_of_crossing_lower_bound
    (m : ℕ → ℕ) (L : ℕ)
    (hm : Tendsto m atTop atTop)
    (hgap : EqualRatioBoundedGaps m L)
    (f e : ℕ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0))
    (hcrossLower :
      ∀ᶠ ell : ℕ in atTop,
        f (m (variableRatioCrossing m hm ell)) ≤ f ell + e ell) :
    liminf (fun r => f (m r)) atTop =
      liminf f atTop := by
  have hmono : Monotone m :=
    equalRatioBoundedGaps_monotone hgap
  have hcross :
      Tendsto (variableRatioCrossing m hm) atTop atTop :=
    variableRatioCrossing_tendsto m hm hmono
  apply le_antisymm
  · calc
      liminf (fun r => f (m r)) atTop ≤
          liminf (fun ell =>
            f (m (variableRatioCrossing m hm ell))) atTop :=
        hcross.liminf_le_liminf_comp (hg := by isBoundedDefault)
          (hvf := by isBoundedDefault)
      _ ≤ liminf (fun ell => f ell + e ell) atTop :=
        Filter.liminf_le_liminf hcrossLower
      _ = liminf f atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero he f
  · exact hm.liminf_le_liminf_comp (hg := by isBoundedDefault)
      (hvf := by isBoundedDefault)

end

end Kolmogorov.PointToSet
