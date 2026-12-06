/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullOptimalOuterMeasure

/-! # Simultaneous optimality at equal dimensions

Stull, Optimal Oracles for Point-to-Set Principles, Lemma 38.
An optimal Hausdorff oracle joined with a packing-achieving oracle
is optimal for both dimensions when the classical dimensions agree.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability Topology

/-- A Hausdorff-optimal oracle which also achieves packing dimension
is packing optimal whenever the two classical dimensions agree.
Stull, Lemma 38. -/
theorem optimalPackingOracle_of_optimalHausdorffOracle_of_dim_eq
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (E : Set X) (A : Set ℕ) (heq : dimH E = metricPackingDimension E)
    (hH : OptimalHausdorffOracle P E A)
    (hP : (⨆ x ∈ E, (staticPointDimensions P A x).2) ≤ metricPackingDimension E) :
    OptimalPackingOracle P E A := by
  refine ⟨le_antisymm hP (packingLeSupPointDimension P E A),?_⟩
  intro B ε hε
  obtain ⟨x,hx,hd,hr⟩ := hH.2 B ε hε
  refine ⟨x,⟨hx,hr⟩,?_⟩
  have hlim : (staticPointDimensions P (oracleJoin A B) x).1 ≤
      (staticPointDimensions P (oracleJoin A B) x).2 := by
    change liminf _ _ ≤ limsup _ _
    exact liminf_le_limsup
  rw [← heq]
  exact hd.trans (add_le_add hlim le_rfl)

/-- The same joined oracle is optimal for both dimensions when
they agree. The oracle can be chosen above any specified oracle.
Stull, Lemma 38, for nonempty Euclidean sets. -/
theorem exists_simultaneousOptimalOracle_of_dimH_eq_packing
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (heq : dimH E = metricPackingDimension E) (C : Set ℕ) :
    ∃ A : Set ℕ, charOracle C ≤ᵀ charOracle A ∧
      OptimalHausdorffOracle (euclideanPresentation n) E A ∧
      OptimalPackingOracle (euclideanPresentation n) E A := by
  let P := euclideanPresentation n
  obtain ⟨H,hH⟩ := exists_optimalHausdorffOracle_euclidean_of_dimH_eq_packing n E hne heq
  obtain ⟨B,hB⟩ := packingAchievingOracle P E
  let A := oracleJoin (oracleJoin H B) C
  have hHA : charOracle H ≤ᵀ charOracle A :=
    (oracle_joins H B).trans (oracle_joins (oracleJoin H B) C)
  have hBA : charOracle B ≤ᵀ charOracle A :=
    (oracle_joins_right H B).trans (oracle_joins (oracleJoin H B) C)
  have hHAopt : OptimalHausdorffOracle P E A :=
    optimalHausdorffOracle_of_turingReducible P E hH hHA
  refine ⟨A,oracle_joins_right _ _,hHAopt,?_⟩
  exact optimalPackingOracle_of_optimalHausdorffOracle_of_dim_eq P E A heq hHAopt
    (packingAchievingOracle_stable P E B A hB hBA)

/-- The literal empty-set version of Lemma 38 fails for both
witness-based optimality predicates, even in the real plane. -/
theorem stull_equal_dimension_empty_counterexample :
    dimH (∅ : Set (EuclideanSpace ℝ (Fin 2))) =
      metricPackingDimension (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ (∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation 2)
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) A) ∧
    ¬ (∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation 2)
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) A) := by
  have hP : metricPackingDimension (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    apply le_antisymm _ bot_le
    have h := packingLeSupPointDimension (euclideanPresentation 2)
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∅
    simpa using h
  refine ⟨by rw [hP,dimH_empty],?_,?_⟩
  · rintro ⟨A,hA⟩
    exact not_optimalHausdorffOracle_empty (euclideanPresentation 2) A hA
  · rintro ⟨A,hA⟩
    exact not_optimalPackingOracle_empty (euclideanPresentation 2) A hA

end Kolmogorov.PointToSet
