/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.FiniteIncidence
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Distance.AnalyticCompactFrostman
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-!
# Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull distance and projection interfaces

Numbering follows arXiv:2509.05211v2. This module fixes the paper-facing
statements; only Lemma 1 is proved here. The remaining declarations are
definitions of propositions, not axioms or proofs. Complexity uses
the project's ball presentations and the maximum over rational conditions.
-/

namespace Kolmogorov.PointToSet.Cholak

open MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Lemma 1 (§3), with the nonemptiness repair recorded in PAPER.md.
The incidence-dependent neighbour relation is directed. The compiled lemma
proves the result for all positive densities, including the paper's range. -/
theorem lemma1 {X V : Type*} (points : Finset X) (vertices : Finset V)
    (N : V → Finset X) (near : X → V → V → Prop)
    (α : ℝ) (hp : points.Nonempty) (hv : vertices.Nonempty)
    (hα : 0 < α) (hN : ∀ v ∈ vertices, N v ⊆ points)
    (hwide : ∀ v ∈ vertices, α * (points.card : ℝ) ≤ ((N v).card : ℝ))
    (hnarrow : ∀ v ∈ vertices, ∀ d ∈ N v,
      ((vertices.filter fun u => near d u v).card : ℝ) ≤
        α ^ 2 / 4 * (vertices.card : ℝ)) :
    ∃ u ∈ vertices, ∃ v ∈ vertices,
      α ^ 2 / 2 * (points.card : ℝ) <
        ((points.filter fun d => d ∈ N u ∧ d ∈ N v ∧ ¬ near d u v).card : ℝ) := by
  exact exists_separated_incidence_pair points vertices N near α hp hv hα hN hwide hnarrow

/-- Theorem 3, (15), and Theorem 4, (24): oracle retention at a single
output precision. Joining the exact point oracle is not a mixed-precision
conditional complexity. -/
def RetainsPointAt (A : Set ℕ) (z x : PlanePoint) (δ : ℚ) (r : ℕ) : Prop :=
  (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) -
      (δ : ℝ) * (r : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle z)) x (dyadicRadius r) : ℝ)

/-- The mixed self-conditional half-information estimate common to
Theorem 3, (16), and Theorem 4, (25). Even at s = 0 the condition is
retained; no definitional identification with unconditional cost is made. -/
def MixedHalfAt (A : Set ℕ) (z x : PlanePoint) (u : ℝ) (ε : ℚ) (r s : ℕ) :
    Prop :=
  (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r s : ℝ) / 2 -
      (ε : ℝ) * (r : ℝ) ≤
    (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
      (oracleJoin A (pointOracle z)) (euclideanOne u) (euclideanOne u) r s : ℝ)

/-- Theorem 3 (§4), as normalized in PAPER.md: noncoincident planar points,
radial direction from y to x, rational parameters, and a cutoff chosen
before both precisions. The proof must respect the localized transverse
two-annulus regime and allow both inverse branches. -/
def Theorem3 (A : Set ℕ) (x y : PlanePoint) (δ ε : ℚ) : Prop :=
  x ≠ y → 0 < δ → δ < 1 → 0 < ε → ε < 1 →
  ENNReal.ofReal (6 * (δ : ℝ) / (ε : ℝ)) <
    (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin A (pointOracle y)) (pinnedRadialDirection y x)).1 →
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r → RetainsPointAt A y x δ r →
    ∀ s : ℕ, MixedHalfAt A y x (dist x y) ε r s

/-- Theorem 4 (§5): signed scalar projection on the unit direction e.
The proof uses a localized chart, not unrestricted oriented directions. -/
def Theorem4 (A : Set ℕ) (x e : PlanePoint) (δ ε : ℚ) : Prop :=
  ‖e‖ = 1 → 0 < δ → δ < 1 → 0 < ε → ε < 1 →
  ENNReal.ofReal (4 * (δ : ℝ) / (ε : ℝ)) <
    (staticPointDimensions (euclideanPresentation 2) A e).1 →
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r → RetainsPointAt A e x δ r →
    ∀ s : ℕ, MixedHalfAt A e x ⟪e, x⟫_ℝ ε r s

/-- Theorem 11, C1–C4 (§6). A fixed nonnegative logarithmic budget can
absorb the separate constants. C2 is stated at positive precision; C4
uses one outer cutoff and one budget for all t ≤ r. No upper dimension
bound on x is inserted: the proof needs the uniform finite-scale
replacement of Lemma 10 described in PAPER.md. -/
def Theorem11Conditions (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Prop :=
  let e := pinnedRadialDirection x y
  x ≠ y ∧ 0 < σ ∧ σ < 1 ∧
    ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
    ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A y).1 ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ r : ℕ, 0 < r →
        σ * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) <
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius r) : ℝ)) ∧
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ((precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) y (dyadicRadius r) : ℝ)) ∧
        ∀ t : ℕ, t ≤ r →
          σ * (t : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) <
            (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y t r : ℝ)

/-- Theorem 11 (§6): the pointwise pinned lower effective dimension. -/
def Theorem11 (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Prop :=
  Theorem11Conditions A x y σ →
    ENNReal.ofReal (3 * σ / 4) ≤
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1

/-- Theorem 12 (§6): a supremum over pins, not an assertion that a pin
attains that supremum. The left side is ENNReal arithmetic. -/
def Theorem12 (E : Set PlanePoint) : Prop :=
  E.Nonempty → AnalyticSet E → dimH E ≤ (1 : ℝ≥0∞) →
    (3 : ℝ≥0∞) * dimH E / 4 ≤ ⨆ x ∈ E, dimH (pinnedDistanceSet x E)

/-- Theorem 13 (§6): the bad set consists of unit directions with strict
projection drop. The headline hypotheses are unchanged; the repaired proof
in PAPER.md applies Theorem 4 before adjoining the projection's achieving
oracle, and transfers the finite-precision retention loss afterward. -/
def Theorem13 (E : Set PlanePoint) : Prop :=
  (∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation 2) E A) →
    dimH {e : PlanePoint | ‖e‖ = 1 ∧
      dimH ((fun x : PlanePoint => ⟪e, x⟫_ℝ) '' E) < dimH E / 2} = 0

end

end Kolmogorov.PointToSet.Cholak
