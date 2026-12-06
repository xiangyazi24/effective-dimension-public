/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWLemma28MeasureSelection
import EffectiveDimension.Geometry.DyadicNonconcentration

/-!
# Point sets and their occupied dyadic cells

Csörnyei–Stull, arXiv:2508.18228v4, §2.1 (5) and Theorem 5.3.
Ambient cell counts encode the ball condition on arbitrary bounded sets
and its specialization to finite point families.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

/-- The ambient dyadic covering number at scale `2⁻ⁿ` in (5). -/
def radialCellCount (n : ℕ) (P : Set PlanePoint) : ℕ :=
  (dyadicPointLabel n '' P).ncard

/-- The ball condition (5) for an arbitrary nonempty bounded set. -/
def RadialCellNonconcentration (n : ℕ) (s C : ℝ) (P : Set PlanePoint) : Prop :=
  P.Nonempty ∧ Bornology.IsBounded P ∧ ∀ v r, FrostmanDyadic.side n ≤ r → r ≤ 1 →
    (radialCellCount n (P ∩ Metric.ball v r) : ℝ) ≤ C * r^s * (radialCellCount n P : ℝ)

/-- The number of global dyadic point cells occupied within an open ball. -/
def dyadicBallPointCount (n : ℕ) (P : Finset PlanePoint) (v : PlanePoint) (r : ℝ) : ℕ := by
  classical
  exact dyadicPointCount n (P.filter fun y => y ∈ Metric.ball v r)

/-- The ball nonconcentration condition of Csörnyei–Stull, Section 2.1,
for a finite nonempty point set in the global dyadic grid. -/
def IsDyadicBallNonconcentrated (n : ℕ) (s C : ℝ) (P : Finset PlanePoint) : Prop :=
  P.Nonempty ∧ ∀ (v : PlanePoint) (r : ℝ), FrostmanDyadic.side n ≤ r → r ≤ 1 →
    (dyadicBallPointCount n P v r : ℝ) ≤ C * r ^ s * (dyadicPointCount n P : ℝ)

/-- The occupied-cell count agrees with the finite image cardinality. -/
theorem radialCellCount_finset (n : ℕ) (X : Finset PlanePoint) :
    radialCellCount n X = dyadicPointCount n X := by
  classical
  simp only [radialCellCount, ← Finset.coe_image, Set.ncard_coe_finset, dyadicPointCount, dyadicPointCells]

/-- The global ball condition for a finite set counts precisely the
occupied cells in the ball, including when several points share a cell. -/
theorem radialCellNonconcentration_finset (n : ℕ) (s C : ℝ) (X : Finset PlanePoint) :
    RadialCellNonconcentration n s C (X : Set PlanePoint) ↔ IsDyadicBallNonconcentrated n s C X := by
  classical
  have h (v : PlanePoint) (r : ℝ) :
      radialCellCount n ((X:Set PlanePoint) ∩ Metric.ball v r) = dyadicBallPointCount n X v r := by
    have he : (X:Set PlanePoint) ∩ Metric.ball v r =
        (X.filter (fun x => x ∈ Metric.ball v r) : Set PlanePoint) := by
      ext x
      exact Finset.mem_filter.symm
    rw [he]
    exact radialCellCount_finset n _
  simp only [RadialCellNonconcentration, IsDyadicBallNonconcentrated, h,
    radialCellCount_finset, Finset.coe_nonempty, X.finite_toSet.isBounded, true_and]

/-- A probability on occupied cells assigns equal mass to each occupied
half-open square and zero mass to all other squares. This allows atoms
at representatives and normalized area on the cell union. -/
def IsUniformOnRadialCells (n : ℕ) (P : Set PlanePoint) (μ : Measure PlanePoint) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ Q, μ (dyadicPointCell n Q) =
    if Q ∈ dyadicPointLabel n '' P then ((radialCellCount n P : ℝ≥0∞))⁻¹ else 0

end

end Kolmogorov.PointToSet
