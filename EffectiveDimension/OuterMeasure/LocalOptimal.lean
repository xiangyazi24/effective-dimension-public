/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.DyadicCoding
import EffectiveDimension.OuterMeasure.RationalAtomic

/-! # Cube domination by prefix complexity -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- For any strongly finite outer measure whose rational singleton mass is
bounded by a constant times machine mass, the complexity outer measure
dominates it on every dyadic cube with one scale-dependent loss. -/
theorem prefixComplexityOuterMeasure_cubeDomination_of_singletons (n : ℕ) (U : Map)
    (hU : IsOptimalPrefixConditional U)
    (ν : OuterMeasure (EuclideanSpace ℝ (Fin n))) (hν : StronglyFiniteOuterMeasure ν)
    {a : ℝ≥0∞} (ha : ∀ q : Fin n → ℚ, a * ν {rationalEuclideanPoint q} ≤
      aprioriMeasure U (rationalEuclideanVectorCode n q) []) :
    ∃ c : ℕ, ∀ (r : ℕ) (m : Fin n → ℤ),
      (2 : ℝ≥0∞)⁻¹ ^ c * complexityWeight (KPPlain U (natBits r)) * a *
        ν (dyadicCube r m) ≤ prefixComplexityOuterMeasure (n := n) U (dyadicCube r m) := by
  classical
  obtain ⟨c, hc⟩ := dyadicCubeMass_mul_scaleWeight_le_setWeight n U hU
  refine ⟨c, fun r m => ?_⟩
  let I := {q : Fin n → ℚ | rationalEuclideanPoint q ∈ dyadicCube r m}
  have hb : ν (dyadicCube r m) ≤ ∑' q : I, ν {rationalEuclideanPoint q.1} := by
    rw [tsum_subtype I (fun q => ν {rationalEuclideanPoint q})]
    exact stronglyFiniteOuterMeasure_le_tsum_singletons ν hν _
  have hmass : a * ν (dyadicCube r m) ≤
      ∑' q : I, aprioriMeasure U (rationalEuclideanVectorCode n q.1) [] := by
    calc
      _ ≤ a * ∑' q : I, ν {rationalEuclideanPoint q.1} := by gcongr
      _ = ∑' q : I, a * ν {rationalEuclideanPoint q.1} := ENNReal.tsum_mul_left.symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun q => ha q.1
  rw [mul_assoc]
  exact (show _ ≤ (2 : ℝ≥0∞)⁻¹ ^ c * complexityWeight (KPPlain U (natBits r)) *
    (∑' q : I, aprioriMeasure U (rationalEuclideanVectorCode n q.1) []) by gcongr).trans (hc r m)

end Kolmogorov.PointToSet
