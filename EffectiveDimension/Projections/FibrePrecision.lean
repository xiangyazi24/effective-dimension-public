/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedComplexity

/-! # Fixed-precision transfer for the projection fibre search -/

namespace Kolmogorov.PointToSet

/-- An exact geometric correction of less than four fine radii carries every
fine ideal name to a name at most three bits coarser. This is the
ball-inclusion step for Lutz–Stull, Lemma 3.1. -/
theorem fibrePrecision_dist_lt (X : Type*) [MetricSpace X] (p w a : X) (r : ℕ)
    (hwp : dist w p < 4 * dyadicRadius (r + 3))
    (hap : dist a p < dyadicRadius (r + 3)) :
    dist a w < dyadicRadius r := by
  have hp : 0 < dyadicRadius r := dyadicRadius_pos r
  have hr : dyadicRadius (r+3) = dyadicRadius r / 8 := by
    unfold dyadicRadius
    rw [pow_add]
    ring
  rw [hr] at hwp hap
  have h := dist_triangle a p w
  rw [dist_comm p w] at h
  linarith

/-- Transfer the finite-advice complexity without paying extra advice
complexity: reuse the same fine ideal names for the exact competitor.
Lutz–Stull, Lemma 3.1, with three explicit extra input bits. -/
theorem advisedFibrePrecision_le_of_dist_lt
    (n : ℕ) (A : Set ℕ) (σ : BitString)
    (p w : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (hp : dist w p < 4 * dyadicRadius (r + 3)) :
    advisedPrecisionComplexityNat n A w r σ ≤
      advisedPrecisionComplexityNat n A p (r + 3) σ := by
  have h :
      advisedPrecisionComplexity n A w r σ ≤
      advisedPrecisionComplexity n A p (r + 3) σ := by
    unfold advisedPrecisionComplexity
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact iInf_le_of_le i (iInf_le_of_le (fibrePrecision_dist_lt _ p w _ r hp hi) le_rfl)
  have hf : advisedPrecisionComplexity n A p (r+3) σ ≠ ⊤ := by
    let i := euclideanPointIndex p (r+3)
    let k := oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex n i)) σ
    have hk : advisedPrecisionComplexity n A p (r+3) σ ≤ (k : ENat) := by
      unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le (euclideanPointIndex_spec p (r+3)) le_rfl)
    exact ne_top_of_lt (hk.trans_lt (ENat.natCast_lt_top k))
  exact ENat.toNat_le_toNat h hf

end Kolmogorov.PointToSet
