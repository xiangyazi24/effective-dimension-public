/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalAtomic
import KolmogorovMathlib.AlgorithmicProbability.UniversalSemimeasure
import Mathlib.Data.Finset.Powerset

/-!
# Global optimality of rational atomic outer measures

The rational-point support, singleton masses, and their effective
approximations used in the proof of the rational atomic outer-measure
theorem.

Reference: J. H. Lutz and N. Lutz, “Algorithmically Optimal Outer
Measures” (2025), Section 3, Definition of lower semicomputability
and Theorem 3.7.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open Kolmogorov
open scoped ENNReal
open Classical

noncomputable section

/-- The finite subset of Euclidean space represented by a finite
set of rational coordinate vectors. Lutz–Lutz, “Algorithmically
Optimal Outer Measures” (2025), Section 3. -/
def rationalVectorSet {n : ℕ} (A : Finset (Fin n → ℚ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ q ∈ A, rationalEuclideanPoint q = x}

/-- Lower semicomputability of an outer measure on Euclidean space:
its rational support is full, and its values on finite rational
sets are limits of a jointly computable, increasing sequence of
nonnegative dyadic rationals bounded above by the outer measure.

The finite-set input is encoded by a list of rational vectors and
read as the underlying finset using `List.toFinset`; repetitions
therefore do not change the represented set. The finite maximum over
subsets in Observation 3.2 is unchanged: it is still the maximum over
the subsets of this underlying finite set, each of which has a finite
list encoding.

Lutz–Lutz, “Algorithmically Optimal Outer Measures” (2025),
Section 3, definition of lower-semicomputable outer measure and
Observation 3.2. -/
def LowerSemicomputableOuterMeasure {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0 ∧
  ∃ a : ℕ → List (Fin n → ℚ) → ℕ,
    (∀ A s, dyadicValue (a s A) s ≤
      μ (rationalVectorSet A.toFinset)) ∧
    (∀ A s,
      dyadicValue (a s A) s ≤
        dyadicValue (a (s + 1) A) (s + 1)) ∧
    (∀ A,
      (⨆ s, dyadicValue (a s A) s) =
        μ (rationalVectorSet A.toFinset)) ∧
    Computable (fun p : ℕ × List (Fin n → ℚ) =>
      a p.1 p.2)

/-- Lower semicomputability of the rational singleton-mass
function of an outer measure. The approximating numerators are
uniform in the rational vector and the stage. The support
hypothesis is deliberately separate and is required in the
domination theorem.

Lutz–Lutz, “Algorithmically Optimal Outer Measures” (2025),
Section 3, proof of Theorem 3.7; support condition as stated
in the definition of strongly finite outer measure. -/
def IsLowerSemicomputableSingletonMass {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ a : ℕ → (Fin n → ℚ) → ℕ,
    (∀ q s,
      dyadicValue (a s q) s ≤
        μ {rationalEuclideanPoint q}) ∧
    (∀ q s,
      dyadicValue (a s q) s ≤
        dyadicValue (a (s + 1) q) (s + 1)) ∧
    (∀ q,
      (⨆ s, dyadicValue (a s q) s) =
        μ {rationalEuclideanPoint q}) ∧
    Computable (fun p : ℕ × (Fin n → ℚ) =>
      a p.1 p.2)

/-- Global optimality of an outer measure: it is strongly finite
and lower semicomputable, and it multiplicatively dominates every
strongly finite lower-semicomputable outer measure. The positive
constant is chosen before the quantified set and is independent
of that set.

Lutz–Lutz, “Algorithmically Optimal Outer Measures” (2025),
Section 3, definition of global optimality. -/
def IsGloballyOptimal {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  StronglyFiniteOuterMeasure μ ∧
  LowerSemicomputableOuterMeasure μ ∧
  ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
    StronglyFiniteOuterMeasure ν →
    LowerSemicomputableOuterMeasure ν →
    ∃ C : ℝ≥0∞, 0 < C ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin n)),
        C * ν E ≤ μ E

end

end Kolmogorov.PointToSet
