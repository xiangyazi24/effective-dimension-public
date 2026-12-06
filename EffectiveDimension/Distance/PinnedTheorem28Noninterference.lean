/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Recovery
import EffectiveDimension.Projections.DirectionInformation

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

/-- The mixed finite form of C4 at every u ≤ r. The point oracle
computes the output point x; the condition y is still finite. -/
theorem pinned28MixedNoninterference
    (A : Set ℕ) (x y : PlanePoint) (h4 : PinnedConditionC4 A x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ u r : ℕ, N ≤ r → u ≤ r →
        pinned28PointK A x u - pinned28Log C r ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
            A x y u r : ℝ) := by
  let J := oracleJoin A (pointOracle x)
  obtain ⟨c, hc, h⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    A J (oracle_joins _ _) x y (oracle_joins_right _ _)
  obtain ⟨c4, hc4, N, h4⟩ := h4
  refine ⟨c+c4, add_nonneg hc hc4, N, ?_⟩
  intro u r hr hur
  have hI := h u r hur
  have hP := h4 r hr
  change pinned28PointK A x u + pinned28PointK J y r ≤ pinned28PointK A y r +
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y u r : ℝ) +
    c * Real.logb 2 ((r : ℝ) + 2) + c at hI
  change pinned28PointK A y r ≤ pinned28PointK J y r +
    c4 * Real.logb 2 ((r : ℝ) + 2) + c4 at hP
  simp only [pinned28Log, add_mul]
  linarith only [hI, hP]

/-- The same canonical cap used by the distance decoder preserves
the mixed C4 lower bound, uniformly in the rate and both precisions. -/
theorem pinned28AdvisedMixedNoninterference
    (A : Set ℕ) (x y : PlanePoint) (h4 : PinnedConditionC4 A x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ (η : ℝ), 0 ≤ η → ∀ u r : ℕ, N ≤ r → u ≤ r →
        pinned28PointK A x u - pinned28Log C r ≤
          (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
            A x y u r (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  obtain ⟨c, hc, N, h⟩ := pinned28MixedNoninterference A x y h4
  obtain ⟨cA, hcA, hA⟩ := advisedCap_condition_preservation_uniform
    2 2 (by decide) (by decide) A y
  refine ⟨c+cA, add_nonneg hc hcA, N, ?_⟩
  intro η hη u r hr hur
  have hI := h u r hr hur
  have hP := hA η hη x u r
  simp only [pinned28Log, add_mul] at hI ⊢
  linarith only [hI, hP]

end

end Kolmogorov.PointToSet
