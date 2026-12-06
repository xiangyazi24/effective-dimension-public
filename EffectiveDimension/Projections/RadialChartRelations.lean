/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialFibreDeletion
import EffectiveDimension.Projections.RadialLineCellIncidence
import EffectiveDimension.Projections.RadialLineCharts

/-!
# Joining-line addresses and weighted chart relations

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. Both endpoints of a joining line belong to its dyadic strip.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- The dyadic slope-intercept address of a joining line in the identity chart. -/
noncomputable def radialJoiningLineLabel (k : ℕ) (x y : PlanePoint) : DyadicCellAddress :=
  dyadicTubeLabel k (radialJoiningParameters false x y)

def radialChartLineCells (k : ℕ) : Finset DyadicCellAddress :=
  Finset.Ico (-(2 : ℤ) ^ k) (2 ^ k) ×ˢ Finset.Ico (-4 * (2 : ℤ) ^ k) (4 * 2 ^ k)

theorem card_radialChartLineCells (k : ℕ) : (radialChartLineCells k).card = 16 * 4 ^ k := by
  let M : ℕ := 2 ^ k
  have hm : (M : ℤ) = (2 : ℤ) ^ k := by simp [M]
  have h1 : ((M : ℤ) - -(M : ℤ)).toNat = 2 * M := by omega
  have h2 : (4 * (M : ℤ) - -4 * (M : ℤ)).toNat = 8 * M := by omega
  rw [radialChartLineCells, card_product, Int.card_Ico, Int.card_Ico, ← hm, h1, h2]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  unfold M
  ring

theorem radial_joining_cell_endpoints (k : ℕ) {x y : PlanePoint}
    (hx : x ∈ oswUnitSq) (hy : y ∈ oswUnitSq)
    (hchart : y 0 ≠ x 0 ∧ -1 ≤ radialChartSlope false x y ∧ radialChartSlope false x y < 1) :
    let L := radialJoiningLineLabel k x y
    L ∈ radialChartLineCells k ∧ x ∈ oswTube k (false, L) ∧ y ∈ oswTube k (false, L) ∧
      OSSlopeOK k L ∧ osMeets k (dyadicPointLabel k x) L := by
  intro L
  let a := radialChartSlope false x y
  let b := radialChartIntercept false x a
  have hxline : x 1 = a * x 0 + b := by
    change x 1 = a * x 0 + (x 1 - a * x 0)
    ring
  have hyline : y 1 = a * y 0 + b := radialChart_joining false x y hchart.1
  have hxI := radial_line_cell_incidence k hx hchart.2 hxline
  have hyI := radial_line_cell_incidence k hy hchart.2 hyline
  have hidx : (false, L) ∈ oswTubeIdx k := hxI.1
  exact ⟨(mem_product.mp hidx).2, hxI.2.1, hyI.2.1, hxI.2.2.2.1, hxI.2.2.2.2⟩

/-- Both endpoints lie in the strip determined by their joining-line address. -/
theorem radialJoiningLineLabel_mem_strips (k : ℕ) {x y : PlanePoint}
    (hx : x ∈ oswUnitSq) (hy : y ∈ oswUnitSq)
    (hchart : y 0 ≠ x 0 ∧ -1 ≤ radialChartSlope false x y ∧ radialChartSlope false x y < 1) :
    x ∈ oswTube k (false, radialJoiningLineLabel k x y) ∧
      y ∈ oswTube k (false, radialJoiningLineLabel k x y) :=
  let h := radial_joining_cell_endpoints k hx hy hchart
  ⟨h.2.1, h.2.2.1⟩

/-- The point weight of each dyadic cell obeys the indicated bound. -/
def RadialDyadicWeightBound (N : ℕ) (X : Finset PlanePoint) (μ : PlanePoint → ℝ)
    (C b : ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ μ x ∧ x ∈ oswUnitSq) ∧ (∑ x ∈ X, μ x) ≤ 1 ∧
  ∀ k ≤ N, ∀ Q : DyadicCellAddress,
    (∑ x ∈ X.filter (fun x => dyadicPointLabel k x = Q), μ x) ≤ C * FrostmanDyadic.side k ^ b

/-- The labelled forward fibres of a relation at all the dyadic levels. -/
def RadialForwardFibreBound (N : ℕ) (X Y : Finset PlanePoint) (ν : PlanePoint → ℝ)
    (f : PlanePoint → PlanePoint → ℝ) (κ α : ℝ) : Prop :=
  ∀ x ∈ X, ∀ k ≤ N, ∀ L, radialLineFibreMass Y ν f (radialJoiningLineLabel k) x L ≤
    FrostmanDyadic.side N ^ (-κ) * FrostmanDyadic.side k ^ α

/-- All positive entries of the relation have their joining lines in the chart. -/
def RadialChartRelation (X Y : Finset PlanePoint) (f : PlanePoint → PlanePoint → ℝ) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, 0 ≤ f x y ∧ f x y ≤ 1) ∧
  ∀ x ∈ X, ∀ y ∈ Y, 0 < f x y →
    y 0 ≠ x 0 ∧ -1 ≤ radialChartSlope false x y ∧ radialChartSlope false x y < 1

end

end Kolmogorov.PointToSet
