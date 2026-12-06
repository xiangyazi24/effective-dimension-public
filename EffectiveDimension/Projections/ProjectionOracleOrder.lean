/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple

/-! # Source and image oracle order for arbitrary-set projections -/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

variable {X Y : Type*} [MetricSpace Y]

/-- A single source oracle simultaneously bounds both effective dimensions
from above, but a lower-dimensional source witness can still be found
after adjoining arbitrary test and direction oracles. Lutz–Stull,
Theorems 1.2/1.3, Section 4.1 (choice of the source oracle and point). -/
theorem projectionSourceOracle [MetricSpace X]
    (P : Presentation X) (E : Set X) :
    ∃ B : Set ℕ,
      (∀ z ∈ E, (staticPointDimensions P B z).1 ≤ dimH E ∧
        (staticPointDimensions P B z).2 ≤ metricPackingDimension E) ∧
      ∀ A V : Set ℕ, ∀ t : ℝ≥0∞, t < dimH E →
        ∃ z ∈ E, t < (staticPointDimensions P (oracleJoin (oracleJoin B A) V) z).1 := by
  obtain ⟨B, _, hB⟩ := classicalPointToSet_attained P E (∅ : Set ℕ)
  have hb := hB B (TuringReducible.refl _)
  refine ⟨B, ?_, ?_⟩
  · intro z hz
    constructor
    · rw [hb.1]
      exact le_iSup₂ (f := fun x _ => (staticPointDimensions P B x).1) z hz
    · rw [hb.2]
      exact le_iSup₂ (f := fun x _ => (staticPointDimensions P B x).2) z hz
  · intro A V t ht
    by_contra! h
    exact (not_le_of_gt ht)
      ((hausdorffLeSupPointDimension P E _).trans (iSup₂_le h))

/-- An all-test-oracle lower bound on a scalar image gives the classical
Hausdorff lower bound with no definability condition on the source set.
Lutz–Stull, Theorem 1.2, Section 4.1 (transfer from points to an image). -/
theorem projection_dimH_ge_of_oracles
    (P : Presentation Y) (E : Set X) (p : X → Y) (d : ℝ≥0∞)
    (h : ∀ A : Set ℕ, d ≤ ⨆ z ∈ E, (staticPointDimensions P A (p z)).1) :
    d ≤ dimH (p '' E) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle P (p '' E)
  apply (h A).trans (_root_.le_trans _ hA)
  refine iSup₂_le fun z hz => ?_
  have hy : p z ∈ p '' E := ⟨z, hz, rfl⟩
  exact le_iSup₂ (f := fun y _ => (staticPointDimensions P A y).1) (p z) hy

/-- The packing version of the all-test-oracle transfer is valid on
arbitrary images. Lutz–Stull, Theorem 1.3, Section 4.1. -/
theorem projection_dimP_ge_of_oracles
    (P : Presentation Y) (E : Set X) (p : X → Y) (d : ℝ≥0∞)
    (h : ∀ A : Set ℕ, d ≤ ⨆ z ∈ E, (staticPointDimensions P A (p z)).2) :
    d ≤ metricPackingDimension (p '' E) := by
  obtain ⟨A, hA⟩ := packingAchievingOracle P (p '' E)
  apply (h A).trans (_root_.le_trans _ hA)
  refine iSup₂_le fun z hz => ?_
  have hy : p z ∈ p '' E := ⟨z, hz, rfl⟩
  exact le_iSup₂ (f := fun y _ => (staticPointDimensions P A y).2) (p z) hy

end Kolmogorov.PointToSet
