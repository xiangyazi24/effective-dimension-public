/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RelativeSemimeasureDomination

/-! # Real proportionality constant for relative semimeasures

Stull, arXiv:2101.11152v2, Lemma 10.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- The relative dyadic-center domination theorem with the positive real
proportionality constant of Stull's formulation. -/
theorem oracle_apriori_dominates_dyadicCenterSemimeasure_real (n : ℕ) (hn : 0 < n)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) (A : Set ℕ)
    (hp : IsLowerSemicomputableIn A
      (fun q ↦ (dyadicCenterSemimeasure n μ E q).toReal)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q, ENNReal.ofReal c * dyadicCenterSemimeasure n μ E q ≤
      aprioriMeasure (optimalOraclePrefix A) (rationalEuclideanVectorCode n q) [] := by
  obtain ⟨c, hc, hdom⟩ :=
    oracle_apriori_dominates_dyadicCenterSemimeasure n hn μ E hμ hne hfin A hp
  let d : ℝ≥0∞ := min c 1
  have hd : 0 < d := lt_min hc zero_lt_one
  have hdfin : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨d.toReal, ENNReal.toReal_pos hd.ne' hdfin, fun q ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hdfin]
  exact (mul_le_mul_left (show d ≤ c from min_le_left _ _) _).trans (hdom q)

end Kolmogorov.PointToSet
