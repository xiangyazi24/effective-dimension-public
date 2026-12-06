/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.PaperFormDomination
import EffectiveDimension.OuterMeasure.BallDominationEquivalence
import EffectiveDimension.OuterMeasure.LocallyOptimalLocalDimension

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Uniform dyadic-ball domination with one explicit sublinear real
exponent loss. The loss is allowed to have either sign; its defining
condition is the two-sided limit a(r)/r -> 0.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Definition 4.4 and Corollary 4.9. -/
def BallDominatesByLoss {n : ℕ}
    (μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ a : ℕ → ℝ, IsSubexponentialLoss a ∧
    ∀ r : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((2 : ℝ) ^ (-(a r))) *
        ν (Metric.ball x (1 / (2 : ℝ) ^ r)) ≤
          μ (Metric.ball x (1 / (2 : ℝ) ^ r))

/-- An explicit two-sided sublinear loss gives the abstract one-sided
subexponential factor used in Corollary 4.9.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Definition 4.4 and Corollary 4.9. -/
-- Note: the reverse conversion (abstract factor to explicit loss) does not
-- hold in general. A factor that vanishes at one early scale has no positive
-- exponential bound there, and for `n ≥ 2` an open ball is not covered by
-- finitely many open subballs, so no finite-scale extension supplies one.
-- The explicit-loss form therefore requires a positive value at every scale;
-- the abstract factor form used in the compiled Corollary 4.9 does not.
theorem ballDominatesRat_of_ballDominatesByLoss {n : ℕ}
    {μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (h : BallDominatesByLoss μ ν) :
    BallDominatesRat μ ν := by
  obtain ⟨a, ha, hdom⟩ := h
  exact ⟨fun r => ENNReal.ofReal ((2 : ℝ) ^ (-(a r))),
    isSubexponentialFactor_of_loss ha, hdom⟩

/-- Explicit-loss ball domination of the prefix-complexity outer measure
implies local optimality for a strongly finite rational lower
semicomputable outer measure.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Corollary 4.9. -/
theorem locallyOptimalRat_of_ballDominatesByLoss {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hμlsc : LowerSemicomputableOuterMeasureRat μ)
    (h : BallDominatesByLoss μ (prefixComplexityOuterMeasure U)) :
    IsLocallyOptimalRat μ :=
  (locallyOptimal_iff_ballDomination U hU μ hμ hμlsc).2
    (ballDominatesRat_of_ballDominatesByLoss h)

end Kolmogorov.PointToSet
