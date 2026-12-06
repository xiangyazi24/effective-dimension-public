/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.Linarith

namespace Kolmogorov.PointToSet

/-- The numerical minimum Φ(t,u) = min {t,(u+t)/2,1} of
Csörnyei–Stull, equations (22)–(23). -/
noncomputable def phi (t u : ℝ) : ℝ := min t (min ((u + t) / 2) 1)

/-- The reciprocal minimum inequalities eliminate the intermediate exponent
with loss 2ε. Csörnyei–Stull, equations (22)–(23). -/
theorem phi_elimination {a b u v ε : ℝ}
    (hε : 0 ≤ ε)
    (h1 : phi a u ≤ v + ε)
    (h2 : phi b v ≤ u + ε) :
    min b (min ((a + b) / 2) 1) ≤ u + 2 * ε := by
  change min a (min ((u + a) / 2) 1) ≤ v + ε at h1
  change min b (min ((v + b) / 2) 1) ≤ u + ε at h2
  by_contra h
  have htarget : u + 2 * ε < min b (min ((a + b) / 2) 1) :=
    lt_of_not_ge h
  have hb : u + 2 * ε < b :=
    lt_of_lt_of_le htarget (min_le_left b _)
  have hmidAB : u + 2 * ε < (a + b) / 2 := by
    exact lt_of_lt_of_le htarget
      (le_trans (min_le_right b _) (min_le_left ((a + b) / 2) 1))
  have honeAB : u + 2 * ε < 1 := by
    exact lt_of_lt_of_le htarget
      (le_trans (min_le_right b _) (min_le_right ((a + b) / 2) 1))
  have hmidVB : (v + b) / 2 ≤ u + ε := by
    rcases min_le_iff.mp h2 with hb' | hrest
    · linarith
    · rcases min_le_iff.mp hrest with hmid' | hone'
      · exact hmid'
      · linarith
  have hv : v ≤ 2 * u + 2 * ε - b := by
    linarith
  have ha : v + ε < a := by
    linarith
  have hmidAU : v + ε < (u + a) / 2 := by
    linarith
  have hu1 : u + ε < 1 := by
    linarith
  have hv1 : v + ε < 1 := by
    linarith
  rcases min_le_iff.mp h1 with ha' | hrest
  · linarith
  · rcases min_le_iff.mp hrest with hmid' | hone'
    · linarith
    · linarith

end Kolmogorov.PointToSet
