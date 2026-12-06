/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullFullDimensionPairs
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.Tactic.NormNum

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- The uncapped effective-dimension expression printed in
Fiedler–Stull (2309.11701), Theorem 32, p. 23. -/
def fs2309PrintedEffectiveBound (d D : ℝ) : ℝ :=
  d * (1 - (D-1)*(D-d)/(2*(D^2+D-1)-2*d*(2*D-1)))

/-- Fiedler–Stull (2309.11701), Theorem 32, p. 23: at the
full-dimensional parameters d = D = 2, the printed uncapped lower
bound is 2. But the distance output lies in one-dimensional Euclidean
space, so its lower effective dimension is at most 1. The full-pair
existence theorem supplies a pair witnessing the strict failure. -/
theorem fs2309_theorem32_counterexample :
    ∃ (A : Set ℕ) (x y : PlanePoint), FS2309FullPair A x y ∧
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 <
      ENNReal.ofReal (fs2309PrintedEffectiveBound 2 2) := by
  obtain ⟨A, x, htargets⟩ := fs2309_fullPair_every_ball
  obtain ⟨y, -, hpair⟩ := htargets x 1 (by norm_num)
  have hdim :
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 ≤
        (1 : ℝ≥0∞) := by
    calc
      _ ≤ (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).2 :=
        euclidean_lower_relative_dimension_le_upper 1
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
      _ ≤ (1 : ℝ≥0∞) := by
        simpa using euclidean_upper_relative_dimension_le_ambient 1
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
  have hbound :
      (1 : ℝ≥0∞) <
        ENNReal.ofReal (fs2309PrintedEffectiveBound 2 2) := by
    norm_num [fs2309PrintedEffectiveBound]
  exact ⟨A, x, y, hpair, lt_of_le_of_lt hdim hbound⟩

/-- Fiedler–Stull (2309.11701), Corollary 33, p. 25: at d = D = 2,
the printed uncapped lower bound is 4/3. The distance output is
one-dimensional and therefore has lower effective dimension at most
1. The full-pair existence theorem gives a pair witnessing the
strict failure of this bound. -/
theorem fs2309_corollary33_counterexample :
    ∃ (A : Set ℕ) (x y : PlanePoint), FS2309FullPair A x y ∧
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 <
      ENNReal.ofReal ((2 : ℝ)*(2-4)/(2-5)) := by
  obtain ⟨A, x, htargets⟩ := fs2309_fullPair_every_ball
  obtain ⟨y, -, hpair⟩ := htargets x 1 (by norm_num)
  have hdim :
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 ≤
        (1 : ℝ≥0∞) := by
    calc
      _ ≤ (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).2 :=
        euclidean_lower_relative_dimension_le_upper 1
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
      _ ≤ (1 : ℝ≥0∞) := by
        simpa using euclidean_upper_relative_dimension_le_ambient 1
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
  have hbound :
      (1 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)*(2-4)/(2-5)) := by
    norm_num
  exact ⟨A, x, y, hpair, lt_of_le_of_lt hdim hbound⟩

end

end Kolmogorov.PointToSet
