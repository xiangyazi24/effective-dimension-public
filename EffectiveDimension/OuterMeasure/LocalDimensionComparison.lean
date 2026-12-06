/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Local dimensions under two-sided ball mass comparison -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology

/-- The base-two inverse-mass logarithm, divided by the dyadic precision. -/
noncomputable def outerMeasureBallLogRate (mass : ℕ → ℝ) (r : ℕ) : ℝ :=
  -Real.logb 2 (mass r) / (r : ℝ)

private theorem ballLogRate_le_add {p q b : ℕ → ℝ}
    (hq : ∀ᶠ r in atTop, 0 < q r)
    (hb : ∀ᶠ r in atTop, 0 < b r) (hcomp : ∀ᶠ r in atTop, b r * q r ≤ p r)
    (hzero : Tendsto (outerMeasureBallLogRate b) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, outerMeasureBallLogRate p r ≤ outerMeasureBallLogRate q r + ε := by
  filter_upwards [hq, hb, hcomp, hzero.eventually_lt_const hε] with r hqr hbr hc hz
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos hbr hqr) hc
  rw [Real.logb_mul hbr.ne' hqr.ne'] at hlog
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlog) (Nat.cast_nonneg r)
  simpa only [outerMeasureBallLogRate, ← add_div, ← neg_add] using
    (calc
      -Real.logb 2 (p r) / (r : ℝ) ≤ -(Real.logb 2 (b r) + Real.logb 2 (q r)) / (r : ℝ) := hdiv
      _ = outerMeasureBallLogRate q r + outerMeasureBallLogRate b r := by
        simp only [outerMeasureBallLogRate, ← add_div, ← neg_add, add_comm]
      _ ≤ outerMeasureBallLogRate q r + ε := add_le_add_right hz.le _)

private theorem logRates_limits_eq {u v : ℕ → ℝ}
    (huLo : IsBoundedUnder (· ≥ ·) atTop u) (huHi : IsBoundedUnder (· ≤ ·) atTop u)
    (hUV : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, u r ≤ v r + ε)
    (hVU : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, v r ≤ u r + ε) :
    liminf u atTop = liminf v atTop ∧ limsup u atTop = limsup v atTop := by
  have hvLo : IsBoundedUnder (· ≥ ·) atTop v := by
    obtain ⟨a, ha⟩ := huLo
    change ∀ᶠ r : ℕ in atTop, a ≤ u r at ha
    refine ⟨a - 1, ?_⟩
    change ∀ᶠ r : ℕ in atTop, a - 1 ≤ v r
    exact (ha.and (hUV 1 one_pos)).mono (fun _ h => by linarith only [h.1, h.2])
  have hvHi : IsBoundedUnder (· ≤ ·) atTop v := by
    obtain ⟨a, ha⟩ := huHi
    change ∀ᶠ r : ℕ in atTop, u r ≤ a at ha
    refine ⟨a + 1, ?_⟩
    change ∀ᶠ r : ℕ in atTop, v r ≤ a + 1
    exact (ha.and (hVU 1 one_pos)).mono (fun _ h => by linarith only [h.1, h.2])
  constructor
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [← liminf_add_const _ _ _ hvHi.isCoboundedUnder_ge hvLo]
      exact liminf_le_liminf (hUV ε hε) huLo
        (by
          obtain ⟨a, ha⟩ := hvHi
          change ∀ᶠ r : ℕ in atTop, _ ≤ a at ha
          exact isCoboundedUnder_ge_of_eventually_le _ (x := a + ε)
            (ha.mono (fun _ hr => add_le_add_left hr ε)))
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [← liminf_add_const _ _ _ huHi.isCoboundedUnder_ge huLo]
      exact liminf_le_liminf (hVU ε hε) hvLo
        (by
          obtain ⟨a, ha⟩ := huHi
          change ∀ᶠ r : ℕ in atTop, _ ≤ a at ha
          exact isCoboundedUnder_ge_of_eventually_le _ (x := a + ε)
            (ha.mono (fun _ hr => add_le_add_left hr ε)))
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [← limsup_add_const _ _ _ hvHi hvLo.isCoboundedUnder_le]
      exact limsup_le_limsup (hUV ε hε) huLo.isCoboundedUnder_le (by
        obtain ⟨a, ha⟩ := hvHi
        change ∀ᶠ r : ℕ in atTop, _ ≤ a at ha
        refine ⟨a + ε, ?_⟩
        change ∀ᶠ r : ℕ in atTop, _ + ε ≤ a + ε
        exact ha.mono (fun _ hr => add_le_add_left hr ε))
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [← limsup_add_const _ _ _ huHi huLo.isCoboundedUnder_le]
      exact limsup_le_limsup (hVU ε hε) hvLo.isCoboundedUnder_le (by
        obtain ⟨a, ha⟩ := huHi
        change ∀ᶠ r : ℕ in atTop, _ ≤ a at ha
        refine ⟨a + ε, ?_⟩
        change ∀ᶠ r : ℕ in atTop, _ + ε ≤ a + ε
        exact ha.mono (fun _ hr => add_le_add_left hr ε))

/-- Mutual mass domination with sublinear logarithmic losses preserves the
lower and upper local dimensions, provided the normalized logarithm of the
first mass sequence is eventually bounded above and below. -/
theorem outerMeasureBallLogRate_limits_eq
    (p q b c : ℕ → ℝ)
    (hp : ∀ᶠ r in atTop, 0 < p r) (hq : ∀ᶠ r in atTop, 0 < q r)
    (hb : ∀ᶠ r in atTop, 0 < b r) (hc : ∀ᶠ r in atTop, 0 < c r)
    (hpq : ∀ᶠ r in atTop, b r * q r ≤ p r)
    (hqp : ∀ᶠ r in atTop, c r * p r ≤ q r)
    (hbzero : Tendsto (outerMeasureBallLogRate b) atTop (𝓝 0))
    (hczero : Tendsto (outerMeasureBallLogRate c) atTop (𝓝 0))
    (hpLo : IsBoundedUnder (· ≥ ·) atTop (outerMeasureBallLogRate p))
    (hpHi : IsBoundedUnder (· ≤ ·) atTop (outerMeasureBallLogRate p)) :
    liminf (outerMeasureBallLogRate p) atTop = liminf (outerMeasureBallLogRate q) atTop ∧
      limsup (outerMeasureBallLogRate p) atTop = limsup (outerMeasureBallLogRate q) atTop := by
  exact logRates_limits_eq hpLo hpHi
    (fun _ => ballLogRate_le_add hq hb hpq hbzero)
    (fun _ => ballLogRate_le_add hp hc hqp hczero)

end Kolmogorov.PointToSet
