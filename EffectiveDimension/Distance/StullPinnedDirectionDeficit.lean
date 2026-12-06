/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedFrostmanWitness
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The four-logarithm direction deficit

Stull, arXiv:2207.12501v2, Lemma 36(i). The constant-deficit bound on
the circle gives the stated logarithmic bound at all sufficiently large scales.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set

/-- For a fixed base oracle and pin, the directions with deficit greater
than four binary logarithms at infinitely many precisions form an arc-null set. -/
theorem stullPinned_lemma36_circle (A : Set ℕ) (x : PlanePoint) :
    planarArcLength {e : PlanePoint | e ∈ Metric.sphere 0 1 ∧
      ∃ᶠ r : ℕ in atTop, (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) e (dyadicRadius r) : ℝ) <
        (r : ℝ) - 4 * Real.logb 2 (r : ℝ)} = 0 := by
  have hconst : ∀ᵐ e ∂planarArcLength, ∃ k : ℕ, ∀ r : ℕ,
      r ≤ precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) e (dyadicRadius r) + k :=
    pinnedCircle_lowerPrecision_ae (oracleJoin A (pointOracle x))
  have hae : ∀ᵐ e ∂planarArcLength, ∀ᶠ r : ℕ in atTop,
      (r : ℝ) - 4 * Real.logb 2 (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius r) : ℝ) := by
    filter_upwards [hconst] with e he
    obtain ⟨k, hk⟩ := he
    have hlog : Tendsto (fun r : ℕ => Real.logb 2 (r : ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop (k : ℝ)] with r hr
    have hcast := hk r
    have hKr : (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius r) : ℝ) + (k : ℝ) := by
      exact_mod_cast hcast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [ae_iff] at hae
  refine measure_mono_null ?_ hae
  intro e he h
  obtain ⟨_, hfreq⟩ := he
  exact hfreq (h.mono fun _ hr => not_lt_of_ge hr)

end Kolmogorov.PointToSet
