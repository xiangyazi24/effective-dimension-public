/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.PointChainRule
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Effective conditions for pinned distances

Stull, "Pinned Distance Sets Using Effective Dimension",
Theorem 28, pp. 31–36, conditions C1–C5, and Lemma 31,
pp. 38–39. The finite-precision quantifiers use the canonical
oracle-relative Euclidean presentation.

The conditional numerical consequence is the limit calculation
in Stull, Theorem 1. The conditions of Theorem 28 are inputs;
Theorem 28 and Lemma 31 are not asserted here.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section



/-- Stull, Theorem 28, condition C1, p. 31:
the pin has oracle-relative lower dimension greater than one. -/
def PinnedConditionC1 (A : Set ℕ) (x : PlanePoint) : Prop :=
  (1 : ℝ≥0∞) <
    (staticPointDimensions (euclideanPresentation 2) A x).1

/-- Stull, Theorem 28, condition C2, p. 31:
the radial unit direction has precision complexity
r - O(log r) relative to the fixed oracle joined with the pin.
The two-sided bound is stated at every natural precision. -/
def PinnedConditionC2 (A : Set ℕ)
    (x y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℕ,
      |(precisionComplexityNat
          (euclideanPresentation 2)
          (oracleJoin A (pointOracle x))
          (pinnedRadialDirection x y)
          (dyadicRadius r) : ℝ) - (r : ℝ)| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C

/-- Stull, Theorem 28, condition C3, p. 31:
the second point has oracle-relative lower dimension at least d. -/
def PinnedConditionC3 (d : ℝ)
    (A : Set ℕ) (y : PlanePoint) : Prop :=
  ENNReal.ofReal d ≤
    (staticPointDimensions (euclideanPresentation 2) A y).1

/-- Stull, Theorem 28, condition C4, p. 31:
for all sufficiently large precisions, adjoining the fixed pin
does not save more than O(log r) bits in descriptions of y.
Both complexity terms use the same precision and their specified
base oracles. -/
def PinnedConditionC4 (A : Set ℕ)
    (x y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) A y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) y
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C

/-- Stull, Theorem 28, condition C5, p. 31:
K^A_r(e | y) = r - o(r) for all r in the asymptotic sense.
For each positive epsilon, the two-sided error is at most
epsilon*r beyond a threshold depending on epsilon.
This is mixed precision conditional complexity at (r,r),
not oracle complexity relative to a point-oracle join. -/
def PinnedConditionC5 (A : Set ℕ)
    (e y : PlanePoint) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      |(conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A e y r r : ℝ) -
        (r : ℝ)| ≤ ε * (r : ℝ)

/-- Stull, Theorem 28, conditions C1–C4, p. 31.
The distinct-point hypothesis makes the normalized radial
direction meaningful. The one base oracle is fixed throughout. -/
def PinnedConditionsC1C4 (d : ℝ) (A : Set ℕ)
    (x y : PlanePoint) : Prop :=
  x ≠ y ∧
  PinnedConditionC1 A x ∧
  PinnedConditionC2 A x y ∧
  PinnedConditionC3 d A y ∧
  PinnedConditionC4 A x y

/-- Stull, Theorem 28, conditions C1–C5, pp. 31–36.
The last condition uses the same normalized radial direction and
the same base oracle A as the first four conditions.
Lemma 31, pp. 38–39, supplies C5 from C1–C4 in later work. -/
def PinnedConditions (d : ℝ) (A : Set ℕ)
    (x y : PlanePoint) : Prop :=
  PinnedConditionsC1C4 d A x y ∧
    PinnedConditionC5 A (pinnedRadialDirection x y) y

/-- Stull, Theorem 28, p. 31:
the direction occurring in conditions C2 and C5 is a unit vector.
This follows from the noncoincident-points hypothesis and the
radial geometry of Stull, Observation 34. -/
theorem PinnedConditions.radialDirection_unit
    {d : ℝ} {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedConditions d A x y) :
    ‖pinnedRadialDirection x y‖ = 1 := by
  exact pinnedRadialDirection_unit x y h.1.1

/-- The upper half of Stull's condition C2:
given C2, precision complexity of the normalized radial
direction is at most r + O(log(r+2)) with the same joined oracle.
This is the bound used by the statement of Theorem 28, not a
standalone unit-circle coding theorem. -/
theorem PinnedConditionC2.upper
    {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedConditionC2 A x y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℕ,
        (precisionComplexityNat
          (euclideanPresentation 2)
          (oracleJoin A (pointOracle x))
          (pinnedRadialDirection x y)
          (dyadicRadius r) : ℝ) ≤
        (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hcost⟩ := h
  refine ⟨C, hC, ?_⟩
  intro r
  have hupper := (abs_le.mp (hcost r)).2
  linarith only [hupper]

/-- The lower half of Stull's condition C5:
each precision has at least (1-epsilon)*r conditional bits
once epsilon and the threshold are fixed. -/
theorem PinnedConditionC5.lower
    {A : Set ℕ} {e y : PlanePoint}
    (h : PinnedConditionC5 A e y) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (1 - ε) * (r : ℝ) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A e y r r : ℝ) := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, ?_⟩
  intro r hr
  have hlow := (abs_le.mp (hR r hr)).1
  linarith only [hlow]

/-- Stull, Theorems 1 and 8: an increasing intermediate
Hausdorff exponent above one, converging to s. -/
noncomputable def pinnedIntermediateExponent (s : ℝ)
    (n : ℕ) : ℝ :=
  s - (s - 1) / ((n : ℝ) + 2)

/-- Stull, Theorems 1 and 8: every intermediate exponent
lies strictly between one and s when s is greater than one. -/
theorem pinnedIntermediateExponent_between
    (s : ℝ) (hs : 1 < s) (n : ℕ) :
    1 < pinnedIntermediateExponent s n ∧
      pinnedIntermediateExponent s n < s := by
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith
  have hdenpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hnum : 0 < s - 1 := by linarith
  have hfracpos : 0 < (s - 1) / ((n : ℝ) + 2) :=
    div_pos hnum hdenpos
  have hfraclt :
      (s - 1) / ((n : ℝ) + 2) < s - 1 := by
    apply (div_lt_iff₀ hdenpos).mpr
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hden hnum
  constructor
  · dsimp [pinnedIntermediateExponent]
    linarith
  · dsimp [pinnedIntermediateExponent]
    linarith

/-- Stull, Theorem 1: the intermediate exponents converge
to the target Hausdorff dimension. -/
theorem pinnedIntermediateExponent_tendsto (s : ℝ) :
    Tendsto (pinnedIntermediateExponent s) atTop (𝓝 s) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop
  have hinv :
      Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hscaled :
      Tendsto (fun n : ℕ =>
          (s - 1) * ((n : ℝ) + 2)⁻¹)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hinv.const_mul (s - 1)
  have hsub :
      Tendsto (fun n : ℕ =>
          s - (s - 1) * ((n : ℝ) + 2)⁻¹)
        atTop (𝓝 s) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hscaled
  have hfun :
      pinnedIntermediateExponent s =
        (fun n : ℕ =>
          s - (s - 1) * ((n : ℝ) + 2)⁻¹) := by
    funext n
    simp only [pinnedIntermediateExponent, div_eq_mul_inv]
  rw [hfun]
  exact hsub

/-- The hypotheses for the numerical consequence of Stull,
Theorem 1. Compared with the abstract limit argument, the
witness must satisfy the actual conditions C1–C5 of
Theorem 28 at the same indexed oracle.
Theorem 8 supplies compact pieces and Lemmas 30–31 witnesses. -/
structure PinnedDistanceLimitHypotheses
    (E : Set PlanePoint) (s : ℝ) where
  /-- The supercriticality assumption of Stull, Theorem 1. -/
  greaterOne : 1 < s
  /-- Hausdorff dimension of the source set, Theorem 1. -/
  dimension : dimH E = ENNReal.ofReal s
  /-- Compact pieces of Stull, Theorem 8. -/
  compactPiece : ℕ → Set PlanePoint
  /-- Each piece is compact, Stull, Theorem 8. -/
  compact : ∀ n : ℕ, IsCompact (compactPiece n)
  /-- Each piece lies in E, Stull, Theorem 8. -/
  included : ∀ n : ℕ, compactPiece n ⊆ E
  /-- Finite positive Hausdorff measure, Stull, Theorem 8. -/
  finitePositiveMeasure : ∀ n : ℕ,
    (0 : ℝ≥0∞) <
        Measure.hausdorffMeasure
          (pinnedIntermediateExponent s n) (compactPiece n) ∧
      Measure.hausdorffMeasure
        (pinnedIntermediateExponent s n) (compactPiece n) < ⊤
  /-- The piece's oracle is chosen before the pin/witness.
  Stull, Lemma 30. -/
  oracle : ℕ → Set ℕ
  /-- Exceptional pin set, Stull, Lemma 30. -/
  exceptional : ℕ → Set PlanePoint
  /-- Dimension bound for each exceptional pin set,
  Stull, Lemma 30. -/
  exceptionalDimension : ∀ n : ℕ,
    dimH (exceptional n) ≤ (1 : ℝ≥0∞)
  /-- Outside the exceptional set, some point of the compact
  piece satisfies precisely Stull's conditions C1–C5 for
  this piece and its already selected oracle.
  Stull, Lemmas 30–31. -/
  witness : ∀ (n : ℕ) (x : PlanePoint),
    x ∉ exceptional n →
      ∃ y : PlanePoint, y ∈ compactPiece n ∧
        PinnedConditions
          (pinnedIntermediateExponent s n) (oracle n) x y
  /-- Prescribed-oracle point-to-set equality for the pinned
  compact image, Stull, Theorem 5 and Proposition 7. -/
  compactPointToSet : ∀ (n : ℕ) (x : PlanePoint),
    dimH (pinnedDistanceSet x (compactPiece n)) =
      ⨆ y ∈ compactPiece n,
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin (oracle n) (pointOracle x))
          (euclideanOne (dist x y))).1
  /-- Theorem 28 evaluated on the same conditions, exponent
  and oracle as the witness; the eventual proof of Theorem 28
  must instantiate this field. -/
  pointwiseDistance : ∀ (n : ℕ) (x y : PlanePoint),
    PinnedConditions
      (pinnedIntermediateExponent s n) (oracle n) x y →
      ENNReal.ofReal
        (pinnedIntermediateExponent s n / 4 + 1 / 2) ≤
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin (oracle n) (pointOracle x))
          (euclideanOne (dist x y))).1

/-- For one compact piece, its witness, pointwise lower bound
and the fixed-oracle compact point-to-set formula imply the
stage bound. Stull, Theorem 1 using Theorems 5 and 28. -/
theorem pinnedConditionalStageBound
    (E : Set PlanePoint) (s : ℝ)
    (h : PinnedDistanceLimitHypotheses E s)
    (n : ℕ) (x : PlanePoint)
    (hx : x ∉ h.exceptional n) :
    ENNReal.ofReal
      (pinnedIntermediateExponent s n / 4 + 1 / 2) ≤
        dimH (pinnedDistanceSet x E) := by
  obtain ⟨y, hy, hgood⟩ := h.witness n x hx
  calc
    ENNReal.ofReal
        (pinnedIntermediateExponent s n / 4 + 1 / 2) ≤
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin (h.oracle n) (pointOracle x))
          (euclideanOne (dist x y))).1 :=
      h.pointwiseDistance n x y hgood
    _ ≤ dimH (pinnedDistanceSet x (h.compactPiece n)) := by
      rw [h.compactPointToSet n x]
      exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
    _ ≤ dimH (pinnedDistanceSet x E) :=
      dimH_mono (pinnedDistanceSet_mono x (h.included n))

/-- The stage bounds converge to the sharp pinned-distance
estimate outside one exceptional set of dimension at most one.
Stull, Theorem 1, numerical limit argument. -/
theorem pinnedConditionalSharpBound
    (E : Set PlanePoint) (s : ℝ)
    (h : PinnedDistanceLimitHypotheses E s) :
    ∃ B : Set PlanePoint,
      dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (s / 4 + 1 / 2) ≤
          dimH (pinnedDistanceSet x E) := by
  refine ⟨⋃ n : ℕ, h.exceptional n, ?_, ?_⟩
  · rw [dimH_iUnion]
    exact iSup_le fun n => h.exceptionalDimension n
  · intro x hx
    have hxpiece (n : ℕ) : x ∉ h.exceptional n := by
      intro hmem
      apply hx
      exact Set.mem_iUnion.mpr ⟨n, hmem⟩
    have hstage (n : ℕ) :
        ENNReal.ofReal
            (pinnedIntermediateExponent s n / 4 + 1 / 2) ≤
          dimH (pinnedDistanceSet x E) :=
      pinnedConditionalStageBound E s h n x (hxpiece n)
    have hreal :
        Tendsto (fun n : ℕ =>
            pinnedIntermediateExponent s n / 4 + 1 / 2)
          atTop (𝓝 (s / 4 + 1 / 2)) :=
      ((pinnedIntermediateExponent_tendsto s).div_const 4).add_const (1 / 2)
    have hextended :
        Tendsto (fun n : ℕ =>
            ENNReal.ofReal
              (pinnedIntermediateExponent s n / 4 + 1 / 2))
          atTop (𝓝 (ENNReal.ofReal (s / 4 + 1 / 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hreal
    exact le_of_tendsto' hextended hstage

/-- The sharp conditional bound implies the three-quarter
pinned-distance estimate in the supercritical case.
Stull, Theorem 1. -/
theorem pinnedConditionalThreeQuarters
    (E : Set PlanePoint) (s : ℝ)
    (h : PinnedDistanceLimitHypotheses E s) :
    ∃ B : Set PlanePoint,
      dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (3 / 4 : ℝ) ≤
          dimH (pinnedDistanceSet x E) := by
  obtain ⟨B, hB, hsharp⟩ :=
    pinnedConditionalSharpBound E s h
  refine ⟨B, hB, ?_⟩
  intro x hx
  have hnumeric : (3 / 4 : ℝ) ≤ s / 4 + 1 / 2 := by
    linarith [h.greaterOne]
  exact (ENNReal.ofReal_le_ofReal hnumeric).trans (hsharp x hx)

end

end Kolmogorov.PointToSet
