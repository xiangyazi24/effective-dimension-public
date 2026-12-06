/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.EuclideanAnalyticCofinal
import EffectiveDimension.Projections.OptimalHausdorffClosure
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-!
# Optimal Hausdorff oracles from analytic dimension cores

This file formalizes the consequence of the Crone--Fishman--Jackson
subset theorem, not the Axiom of Determinacy. The hypothesis is stated
directly: every nonempty Euclidean set has an analytic subset of the
same Hausdorff dimension. Lemma 15 and Observation 6 then give an
optimal Hausdorff oracle for every nonempty set.

The empty set is explicitly excluded because the project's literal
definition of OptimalHausdorffOracle contains a point-witness clause
and therefore admits no optimal oracle for the empty set.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 15, Observation 6, and Corollary 16.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- A constant family of equal-dimensional subsets is cofinal in
Hausdorff dimension. This is the formal form of Stull's Observation 6. -/
private theorem analyticSubset_transfer
    {n : ℕ} (E F : Set (EuclideanSpace ℝ (Fin n)))
    (hsub : F ⊆ E) (heq : dimH F = dimH E)
    (hopt : ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation n) F A) :
    ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation n) E A := by
  apply exists_optimalHausdorffOracle_of_cofinal_subsets
    (euclideanPresentation n) E (fun _ : ℕ => F)
  · intro _ x hx
    exact hsub hx
  · intro ε hε
    refine ⟨0, ?_⟩
    rw [← heq]
    exact le_self_add
  · intro _
    exact hopt

/-- If a nonempty set has an analytic subset of the same Hausdorff
dimension, then it has an optimal Hausdorff oracle. The hypothesis is
the Crone--Fishman--Jackson conclusion used in Stull's Corollary 16,
not AD itself. The zero-dimensional case is handled by replacing an
empty analytic core with a singleton in the original nonempty set.
Stull, Lemma 15 and Observation 6. -/
theorem exists_optimalHausdorffOracle_of_analytic_subset_sameDimension
    (n : ℕ) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (hcore : ∃ F : Set (EuclideanSpace ℝ (Fin n)),
      F ⊆ E ∧ MeasureTheory.AnalyticSet F ∧ dimH F = dimH E) :
    ∃ A : Set ℕ,
      OptimalHausdorffOracle (euclideanPresentation n) E A := by
  obtain ⟨F, hFE, hFanalytic, hdim⟩ := hcore
  by_cases hF : F.Nonempty
  · obtain ⟨A, hA⟩ :=
      exists_optimalHausdorffOracle_of_analytic_euclidean
        hn F hFanalytic hF
    exact analyticSubset_transfer E F hFE hdim ⟨A, hA⟩
  · have hFempty : F = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hF
    have hdimE : dimH E = 0 := by
      rw [← hdim, hFempty, dimH_empty]
    obtain ⟨x, hx⟩ := hne
    let S : Set (EuclideanSpace ℝ (Fin n)) := {x}
    have hSanalytic : MeasureTheory.AnalyticSet S := by
      dsimp [S]
      exact isClosed_singleton.analyticSet
    have hSnonempty : S.Nonempty := ⟨x, by simp [S]⟩
    obtain ⟨A, hA⟩ :=
      exists_optimalHausdorffOracle_of_analytic_euclidean
        hn S hSanalytic hSnonempty
    have hSdim : dimH S = dimH E := by
      simp only [S, dimH_singleton, hdimE]
    apply analyticSubset_transfer E S
    · intro y hy
      simpa only [S, Set.mem_singleton_iff] using hy ▸ hx
    · exact hSdim
    · exact ⟨A, hA⟩

/-- The empty set is a genuine exception for the literal witness-based
definition: it has no optimal Hausdorff oracle. Thus the unqualified
"every set" wording of Corollary 16 requires either a nonempty-set
convention or a modified empty-set definition.
Stull, Definition 3 and Corollary 16; project empty-set convention. -/
theorem no_optimalHausdorffOracle_empty_euclidean
    (n : ℕ) (A : Set ℕ) :
    ¬ OptimalHausdorffOracle (euclideanPresentation n)
      (∅ : Set (EuclideanSpace ℝ (Fin n))) A :=
  not_optimalHausdorffOracle_empty (euclideanPresentation n) A

end Kolmogorov.PointToSet
