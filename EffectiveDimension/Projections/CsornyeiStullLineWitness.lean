/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullGoodPins
import EffectiveDimension.Projections.LineInformationInequalities

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal Computability BigOperators

noncomputable section

/-- Both line-information inequalities of Csörnyei–Stull, Theorem 4.3,
for one fixed base oracle and the original pin and target, with a common
nonnegative logarithmic overhead constant. -/
def CSLineInformationBounds (A : Set ℕ)
    (x y ℓ : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ m : ℕ, m ≤ n →
      (precisionComplexityNat (euclideanPresentation 2) A ℓ
        (dyadicRadius m) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A ℓ x m m : ℝ) +
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A ℓ y m n : ℝ) +
      C * (windowLog m + windowLog n) + C) ∧
    ((precisionComplexityNat (euclideanPresentation 2) A ℓ
      (dyadicRadius n) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A ℓ y n n : ℝ) +
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) ℓ (dyadicRadius n) : ℝ) +
      C * windowLog n + C)

/-- The existential conclusion of Csörnyei–Stull, Theorem 4.3, with
the Lemma 4.1 hypotheses under the effective-cover and uniform dyadic-mass
conventions of CSRadialPrintedHypotheses. The joining line is represented
in an admissible graph chart, without imposing a bounded slope. -/
def CsornyeiStullTheoremFourThreePrinted : Prop :=
  ∀ (A : Set ℕ) (X Y : Set PlanePoint)
    (μ ν : Measure PlanePoint) (σX σY : ℝ),
    CSRadialPrintedHypotheses A X Y μ ν σX σY →
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧
      σX < ((staticPointDimensions (euclideanPresentation 2) A x).1).toReal ∧
      σY < ((staticPointDimensions (euclideanPresentation 2) A y).1).toReal ∧
      ∃ t : Bool,
        (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 ∧
        0 < (staticPointDimensions (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) (radialJoiningParameters t x y)).1 ∧
        CSLineInformationBounds A x y (radialJoiningParameters t x y)

/-- Csörnyei–Stull, Theorem 4.3: the square and singleton
satisfy the formalized hypotheses, but every admissible joining-line
chart has relative lower effective dimension zero. This refutes the
existential conclusion, not either individual information inequality. -/
theorem csornyeiStull_theorem4_3_counterexample :
    ¬ CsornyeiStullTheoremFourThreePrinted := by
  intro h
  obtain ⟨A, hdata⟩ := csornyeiStull_square_singleton_hypotheses
  obtain ⟨x, hx, y, hy, _, _, _, t, ht, hpos, _⟩ :=
    h A csCounterexampleSquare {csCounterexampleTarget}
      csCounterexampleArea (Measure.dirac csCounterexampleTarget) 1 (-1) hdata
  have he : y = csCounterexampleTarget := hy
  subst y
  have hz := (csornyeiStull_square_singleton_zero_dimensions A x hx).2.2 t ht
  rw [hz] at hpos
  exact (lt_irrefl _) hpos

/-- Retention of the target under the joined pin oracle suffices
for both line-information inequalities of Csörnyei–Stull, Theorem 4.3
(and (15)), at the same pair of points. The bounds hold for an arbitrary
third point ℓ, with all small precisions included in the first inequality. -/
theorem cs_lineInformationBounds_of_retention
    (A : Set ℕ) (x y ℓ : PlanePoint)
    (hret : OracleRetention A (oracleJoin A (pointOracle x)) y) :
    CSLineInformationBounds A x y ℓ := by
  classical
  have hind := oracleRetention_conditional
    (B := A) (J := oracleJoin A (pointOracle x)) (x := x) (y := y)
    (by exact PartrecIn.oracle _ (Set.mem_singleton _)) hret
  obtain ⟨C₁, N₁, h₁⟩ := lineInformation_first A x y ℓ hind
  obtain ⟨C₂, N₂, h₂⟩ :=
    lineInformation_second A (oracleJoin A (pointOracle x))
      (oracle_joins A (pointOracle x)) y ℓ hret
  let K : ℕ → ℝ := fun m =>
    (precisionComplexityNat (euclideanPresentation 2) A ℓ
      (dyadicRadius m) : ℝ)
  let B : ℝ := ∑ m ∈ Finset.range N₁, K m
  let C : ℝ := max (max 0 B) (max C₁ C₂)
  have hC : 0 ≤ C :=
    (le_max_left 0 B).trans (le_max_left (max 0 B) (max C₁ C₂))
  have hBC : B ≤ C :=
    (le_max_right 0 B).trans (le_max_left (max 0 B) (max C₁ C₂))
  have hC₁ : C₁ ≤ C :=
    (le_max_left C₁ C₂).trans (le_max_right (max 0 B) (max C₁ C₂))
  have hC₂ : C₂ ≤ C :=
    (le_max_right C₁ C₂).trans (le_max_right (max 0 B) (max C₁ C₂))
  refine ⟨C, hC, max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
  · intro m hmn
    have hlog : 0 ≤ windowLog m + windowLog n :=
      add_nonneg (windowLog_nonneg m) (windowLog_nonneg n)
    by_cases hm : N₁ ≤ m
    · have hi := h₁ m n hm hmn
      have hmul := mul_le_mul_of_nonneg_right hC₁ hlog
      linarith only [hi, hmul, hC₁]
    · have hm' : m ∈ Finset.range N₁ :=
        Finset.mem_range.mpr (lt_of_not_ge hm)
      have hsmall : K m ≤ B := by
        unfold B
        exact Finset.single_le_sum
          (f := K) (fun i _ => Nat.cast_nonneg _) hm'
      change (precisionComplexityNat (euclideanPresentation 2) A ℓ
        (dyadicRadius m) : ℝ) ≤ B at hsmall
      have hx0 : 0 ≤ (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A ℓ x m m : ℝ) := Nat.cast_nonneg _
      have hy0 : 0 ≤ (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A ℓ y m n : ℝ) := Nat.cast_nonneg _
      have hmul := mul_nonneg hC hlog
      linarith only [hsmall, hBC, hx0, hy0, hmul]
  · have hi := h₂ n ((le_max_right N₁ N₂).trans hn)
    have hmul := mul_le_mul_of_nonneg_right hC₂ (windowLog_nonneg n)
    linarith only [hi, hmul, hC₂]

/-- Corrected Csörnyei–Stull, Theorem 4.3: under positive Frostman
exponents and uniform computation of the target cell masses in the
prescribed base oracle, one actual good pin/target pair has a bounded
joining-line chart of positive relative lower effective dimension and
satisfies both line-information inequalities. No enlargement of the base
oracle is required. -/
theorem csornyeiStull_theorem4_3_fixedOracle
    (A : Set ℕ) {X Y : Set PlanePoint}
    (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {tX tY : ℝ≥0} {CX CY σX σY : ℝ}
    (hμ : FrostmanBallBound μ tX CX)
    (hν : FrostmanBallBound ν tY CY)
    (hσX : σX < (tX : ℝ)) (hσY : σY < (tY : ℝ))
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L →
      μ L * ν L < 1)
    (hcomp : CSDyadicMeasureComputable A ν) :
    ∃ x ∈ X, ∃ y ∈ Y,
      CSRadialGoodPair A σX σY x y ∧
      ∃ t : Bool,
        (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 ∧
        |radialChartSlope t x y| ≤ 1 ∧
        0 < (staticPointDimensions (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) (radialJoiningParameters t x y)).1 ∧
        CSLineInformationBounds A x y (radialJoiningParameters t x y) := by
  classical
  let S : Set PlanePoint := {x ∈ X | ∃ y ∈ Y,
    CSRadialGoodPair A σX σY x y ∧ CSPositiveJoiningLine A x y}
  have hdim : (tX : ℝ≥0∞) ≤ dimH S :=
    csornyeiStull_goodPins_fixedOracle A hX hY μ ν hμX hνY
      hμ hν hσX hσY hline hcomp
  have hpos : (0 : ℝ≥0∞) < (tX : ℝ≥0∞) := by
    exact_mod_cast hμ.exponent_pos
  have hne : S.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, dimH_empty] at hdim
    exact (not_le_of_gt hpos) hdim
  obtain ⟨x, hx⟩ := hne
  change x ∈ X ∧ ∃ y ∈ Y,
    CSRadialGoodPair A σX σY x y ∧ CSPositiveJoiningLine A x y at hx
  obtain ⟨hxX, y, hyY, hgood, hchart⟩ := hx
  obtain ⟨t, ht, hslope, hdimLine⟩ := hchart
  have hret : OracleRetention A (oracleJoin A (pointOracle x)) y :=
    hgood.2.2.2.2
  exact ⟨x, hxX, y, hyY, hgood, t, ht, hslope, hdimLine,
    cs_lineInformationBounds_of_retention A x y
      (radialJoiningParameters t x y) hret⟩

end
end Kolmogorov.PointToSet
