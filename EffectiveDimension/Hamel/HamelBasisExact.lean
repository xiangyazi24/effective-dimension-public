/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.HamelBasisOfDimension
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import EffectiveDimension.Hamel.TransfiniteSelection

/-!
# Hamel bases of prescribed Hausdorff dimension

Independent oracle witnesses are extended inside the spanning carrier.
The Hausdorff point-to-set equality supplies the dimension lower bound.

Reference: Lutz–Qi–Yu, The Point-to-Set Principle and the Dimensions of
Hamel Bases, Theorem 1.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- A set meeting every exact-dimension oracle witness set has Hausdorff
dimension at least the retained-digit density. This uses the direction
from the all-oracle infimum to Hausdorff dimension in the point-to-set
principle. Lutz–Qi–Yu, Theorem 1, dimension lower bound. -/
theorem le_dimH_of_hamelOracleWitnesses {s : ℝ} {B : Set ℝ}
    (hB : ∀ A : Set ℕ, ∃ x ∈ B, x ∈ hamelOracleWitnessSet s A) :
    ENNReal.ofReal s ≤ dimH B := by
  rw [classicalPointToSet realPresentation B]
  refine le_iInf fun A => ?_
  obtain ⟨x, hxB, hxA⟩ := hB A
  have hxDim :
      (staticPointDimensions realPresentation A x).1 = ENNReal.ofReal s :=
    hxA.2
  calc
    ENNReal.ofReal s =
        (staticPointDimensions realPresentation A x).1 := hxDim.symm
    _ ≤ ⨆ y ∈ B, (staticPointDimensions realPresentation A y).1 :=
      le_iSup₂
        (f := fun y (_ : y ∈ B) =>
          (staticPointDimensions realPresentation A y).1) x hxB

/-- At each positive density at most one, the spanning carrier contains
a Hamel basis of exactly that Hausdorff dimension and retaining an exact
relative-dimension witness for every oracle.
Lutz–Qi–Yu, Theorem 1, basis extension and dimension equality. -/
theorem exists_hamelBasis_exact_subset_spanningCarrier {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ B : Set ℝ, B ⊆ hamelSpanningCarrier s ∧
      IsHamelBasis B ∧ dimH B = ENNReal.ofReal s ∧
      ∀ A : Set ℕ, ∃ x ∈ B, x ∈ hamelOracleWitnessSet s A := by
  obtain ⟨W, hWK, hWli, hWA⟩ :=
    exists_hamelCantorSet_independent_oracle_witnesses (s := s) hs0 hs1
  have hWC : W ⊆ hamelSpanningCarrier s := by
    intro x hx
    exact Or.inr (hWK hx)
  obtain ⟨B, hBC, hWB, hCspan, hBli⟩ :=
    exists_linearIndepOn_id_extension hWli hWC
  have hBspan : Submodule.span ℚ B = ⊤ := by
    apply top_unique
    rw [← span_hamelSpanningCarrier_eq_top s]
    exact Submodule.span_le.2 hCspan
  have hBA : ∀ A : Set ℕ, ∃ x ∈ B, x ∈ hamelOracleWitnessSet s A := by
    intro A
    obtain ⟨x, hxW, hxA⟩ := hWA A
    exact ⟨x, hWB hxW, hxA⟩
  refine ⟨B, hBC, ⟨hBli, hBspan⟩, ?_, hBA⟩
  apply le_antisymm
  · calc
      dimH B ≤ dimH (hamelSpanningCarrier s) := dimH_mono hBC
      _ = ENNReal.ofReal s := dimH_hamelSpanningCarrier hs0.le hs1
  · exact le_dimH_of_hamelOracleWitnesses hBA

/-- Every positive real parameter at most one is the Hausdorff
dimension of a Hamel basis of the reals over the rationals.
Lutz–Qi–Yu, Theorem 1, positive-dimensional case. -/
theorem exists_hamelBasis_dimension_eq :
    ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ B : Set ℝ, IsHamelBasis B ∧ dimH B = ENNReal.ofReal s := by
  intro s hs0 hs1
  obtain ⟨B, _, hB, hdim, _⟩ :=
    exists_hamelBasis_exact_subset_spanningCarrier hs0 hs1
  exact ⟨B, hB, hdim⟩

/-- Lutz–Qi–Yu, Theorem 1: for every `s` in the unit interval there is a Hamel basis of `ℝ` over `ℚ` of
Hausdorff dimension exactly `s`. The endpoint `s = 0` is the zero-dimensional basis; `0 < s ≤ 1` is
`exists_hamelBasis_dimension_eq`. -/
theorem exists_hamelBasis_dimension_eq_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ B : Set ℝ, IsHamelBasis B ∧ dimH B = ENNReal.ofReal s := by
  rcases hs0.eq_or_lt with h | h
  · obtain ⟨B, -, hB, hdim⟩ := exists_hamelBasis_dimension_zero
    exact ⟨B, hB, by rw [← h, ENNReal.ofReal_zero]; exact hdim⟩
  · exact exists_hamelBasis_dimension_eq s h hs1

end Kolmogorov.PointToSet
