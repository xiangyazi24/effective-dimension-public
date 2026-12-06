/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioComputable
import KolmogorovMathlib.PointToSet.ComputableMetric.StaticDimensions
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Oracles representing variable-ratio similarity systems

The representation consists of a relatively enumerable relation on
pairs of positive rational basic balls. It is sound for images of
balls and complete at every point and target basic neighborhood.
The fixed Euclidean presentation also has a relatively computable
table of distances between its ideal points.

Continuous maps have such representations above a base oracle.
A countable join of the finitely many generator oracles represents
the whole similarity system, including over every stronger oracle.
No finite-dimensional parameter decomposition is needed.

Lutz–Mayordomo, *Dimensions of Points in Self-Similar Fractals*,
Corollary 6.7, the choice of a representing oracle.
-/

namespace Kolmogorov.PointToSet

open scoped Computability NNReal

private theorem variableRatio_step_continuous
    {n k : ℕ} (S : VariableRatioIFS n k) (i : Fin k) :
    Continuous (S.step i) := by
  have hL : LipschitzWith (1 : ℝ≥0) (S.step i) := by
    apply LipschitzWith.mk_one
    intro x y
    calc
      dist (S.step i x) (S.step i y) =
          S.ratios.ratio i * dist x y :=
        S.step_dist i x y
      _ ≤ 1 * dist x y :=
        mul_le_mul_of_nonneg_right
          (S.ratios.ratio_lt_one i).le dist_nonneg
      _ = dist x y := one_mul _
  exact hL.continuous

/-- One base oracle represents every generator and the fixed
Euclidean metric table, and every oracle computing that base has
the same property. Lutz–Mayordomo, Corollary 6.7. -/
theorem exists_oracle_representedIFS_base
    {n k : ℕ} (S : VariableRatioIFS n k) :
    ∃ C : Set ℕ, ∀ A : Set ℕ,
      charOracle C ≤ᵀ charOracle A →
        VariableRatioRepresentedIFSIn A S := by
  classical
  let P : Presentation (VariableRatioSpace n) :=
    euclideanPresentation n
  let v : Fin 0 → VariableRatioSpace n → ℝ :=
    fun _ _ => 0
  have hv : ∀ j : Fin 0, Continuous (v j) :=
    fun j => Fin.elim0 j
  have hsteps : ∀ i : Fin k,
      ∃ C : Set ℕ, ∀ A : Set ℕ,
        charOracle C ≤ᵀ charOracle A →
          IsAdmissible P (S.step i) v A := by
    intro i
    exact exists_admissible_base P (S.step i)
      (variableRatio_step_continuous S i) v hv
  choose C hC using hsteps
  let D : ℕ → Set ℕ :=
    fun j => if hj : j < k then C ⟨j, hj⟩ else ∅
  refine ⟨oracleCountableJoin D, ?_⟩
  intro A hA
  have hcomp (i : Fin k) :
      charOracle (C i) ≤ᵀ charOracle A := by
    have h := (oracle_joins_countable D i.val).trans hA
    simpa only [D, dite_eq_left i.isLt] using h
  let i₀ : Fin k :=
    ⟨0, lt_of_lt_of_le (by decide : 0 < 2)
      S.ratios.card_ge_two⟩
  refine ⟨(hC i₀ A (hcomp i₀)).1, ?_⟩
  intro i
  exact (hC i A (hcomp i)).2.1

/-- Every variable-ratio IFS is represented relative to some oracle,
including in dimension zero. Lutz–Mayordomo, Corollary 6.7,
the oracle-existence step. -/
theorem exists_oracle_representedIFS
    {n k : ℕ} (S : VariableRatioIFS n k) :
    ∃ A : Set ℕ, VariableRatioRepresentedIFSIn A S := by
  obtain ⟨A, hA⟩ := exists_oracle_representedIFS_base S
  exact ⟨A, hA A (TuringReducible.refl _)⟩

/-- One oracle represents the IFS both by itself and after joining
any auxiliary oracle. The representing oracle is chosen before
the auxiliary oracle. Lutz–Mayordomo, Corollary 6.7. -/
theorem exists_oracle_representedIFS_join
    {n k : ℕ} (S : VariableRatioIFS n k) :
    ∃ A : Set ℕ,
      VariableRatioRepresentedIFSIn A S ∧
        ∀ B : Set ℕ,
          VariableRatioRepresentedIFSIn (oracleJoin A B) S := by
  obtain ⟨A, hA⟩ := exists_oracle_representedIFS_base S
  exact ⟨A, hA A (TuringReducible.refl _),
    fun B => hA (oracleJoin A B) (oracle_joins A B)⟩

end Kolmogorov.PointToSet
