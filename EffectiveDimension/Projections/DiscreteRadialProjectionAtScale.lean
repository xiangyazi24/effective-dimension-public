/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmTubeGeom
import EffectiveDimension.Projections.RadialProjectionCells

/-!
# The discrete radial projection assertion on a given domain

Csörnyei–Stull, arXiv:2508.18228v4, §2.1 and Theorem 5.3. Dyadic
counts use the ambient grid. The Borel relation is measured using
arbitrary realizations of uniform measures on the occupied cells.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- A closed rectangle given by the coordinates of its lower corner in
the orthonormal frame of a unit direction `e`, its length and its width. -/
def radialRectangle (a e : PlanePoint) (l r : ℝ) : Set PlanePoint :=
  {z | inner ℝ z e ∈ Set.Icc (a 0) (a 0+l) ∧ planeCross z e ∈ Set.Icc (a 1) (a 1+r)}

/-- At a fixed scale the domain restricts the two input sets. The projection
is evaluated at an actual pin of the first set and on the second set away
from the pin. The exceptional relation may be any Borel set. -/
def DiscreteRadialProjectionAtScale (D : Set PlanePoint) (n : ℕ) (s t c σ ε η τ : ℝ) : Prop :=
  ∀ (X Y : Set PlanePoint), X ⊆ D → Y ⊆ D →
    RadialCellNonconcentration n s (FrostmanDyadic.side n ^ (-η)) X →
    RadialCellNonconcentration n t (FrostmanDyadic.side n ^ (-η)) Y →
    ∀ (μ ν : Measure PlanePoint), IsUniformOnRadialCells n X μ → IsUniformOnRadialCells n Y ν →
    ∀ (E : Set (PlanePoint × PlanePoint)), MeasurableSet E → ENNReal.ofReal c ≤ μ.prod ν E →
    (∀ (x a e : PlanePoint) (l r : ℝ), ‖e‖ = 1 → FrostmanDyadic.side n ≤ r → r ≤ l →
      x ∈ radialRectangle a e l r →
      ν {y | (x,y) ∈ E ∧ y ∈ radialRectangle a e l r} ≤
        ENNReal.ofReal (FrostmanDyadic.side n ^ (-η) * r^σ)) →
    ∃ x ∈ X, ∃ S : Set PlanePoint, S ⊆ pinnedRadialDirection x '' (Y \ {x}) ∧
      RadialCellNonconcentration n τ (FrostmanDyadic.side n ^ (-ε)) S

theorem radialRectangle_subset_strip {a x e : PlanePoint} {l r : ℝ}
    (hx : x ∈ radialRectangle a e l r) :
    radialRectangle a e l r ⊆ {y : PlanePoint | |planeCross (y-x) e| ≤ r} := by
  intro y hy
  obtain ⟨_, hxl,hxu⟩ := hx
  obtain ⟨_, hyl,hyu⟩ := hy
  change |planeCross (y-x) e| ≤ r
  rw [planeCross_sub_left, abs_le]
  constructor <;> linarith only [hxl,hxu,hyl,hyu]


/-- A strip of half-width r is exhausted by rectangles of width 2r,
all containing the pin. -/
theorem radial_strip_le_of_rectangles {ν : Measure PlanePoint} {E : Set (PlanePoint × PlanePoint)}
    {δ A σ : ℝ} (hδ : 0 < δ)
    (hrect : ∀ (x a e : PlanePoint) (l r : ℝ), ‖e‖ = 1 → δ ≤ r → r ≤ l →
      x ∈ radialRectangle a e l r → ν {y | (x,y) ∈ E ∧ y ∈ radialRectangle a e l r} ≤
        ENNReal.ofReal (A*r^σ))
    (x e : PlanePoint) (he : ‖e‖ = 1) (r : ℝ) (hr : δ ≤ r) :
    ν {y | (x,y) ∈ E ∧ |planeCross (y-x) e| ≤ r} ≤ ENNReal.ofReal (A*(2*r)^σ) := by
  let S (j : ℕ) := {y : PlanePoint | ((x,y) ∈ E ∧ |planeCross (y-x) e| ≤ r) ∧
    |inner ℝ y e - inner ℝ x e| ≤ (j:ℝ)}
  have hmono : Monotone S := fun _ _ hj _ hy => ⟨hy.1,hy.2.trans (Nat.cast_le.mpr hj)⟩
  have hcover : {y | (x,y) ∈ E ∧ |planeCross (y-x) e| ≤ r} ⊆ ⋃ j, S j := by
    intro y hy
    obtain ⟨j,hj⟩ := exists_nat_ge |inner ℝ y e - inner ℝ x e|
    exact Set.mem_iUnion.mpr ⟨j,hy,hj⟩
  apply (measure_mono (μ := ν) hcover).trans
  rw [hmono.measure_iUnion]
  refine iSup_le fun j => ?_
  let L := max (j:ℝ) r
  let a := lineParameters (inner ℝ x e-L) (planeCross x e-r)
  have hr₀ := hδ.trans_le hr
  have hL : r ≤ L := le_max_right ..
  have hjL : (j:ℝ) ≤ L := le_max_left ..
  have hx : x ∈ radialRectangle a e (2*L) (2*r) := by
    unfold radialRectangle
    simp only [Set.mem_ofPred_eq,a,lineParameters_zero,lineParameters_one,Set.mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  refine le_trans (measure_mono ?_) (hrect x a e (2*L) (2*r) he (by linarith) (by linarith) hx)
  intro y hy
  obtain ⟨⟨hyE,hyC⟩,hyD⟩ := hy
  rw [planeCross_sub_left, abs_le] at hyC
  rw [abs_le] at hyD
  refine ⟨hyE,?_⟩
  unfold radialRectangle
  simp only [Set.mem_ofPred_eq,a,lineParameters_zero,lineParameters_one,Set.mem_Icc]
  exact ⟨⟨by linarith [hyD.1],by linarith [hyD.2]⟩,by linarith [hyC.1],by linarith [hyC.2]⟩

end

end Kolmogorov.PointToSet
