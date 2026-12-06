/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullPackingMeasure

/-! # Optimal oracles from metric outer measures

Stull, Optimal Oracles for Point-to-Set Principles, Theorems 13
and 39 and Corollary 14. Absolute continuity is expressed on
all subsets, including nonmeasurable subsets. The Hausdorff
dimension is nonnegative and the exponent is finite. The
packing outer measure uses the specified-radius convention.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal Computability Topology

/-- Hausdorff optimality from a finite positive metric outer
measure and either of the two nullity alternatives in Stull,
Theorem 13. The Borel Carathéodory premise suffices; the source
set itself need not be measurable. -/
theorem exists_optimalHausdorffOracle_of_metricOuterMeasure
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0)
    (hs : dimH E = (s : ℝ≥0∞))
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤)
    (hAC :
      (∀ t : ℝ≥0, t < s → ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Measure.hausdorffMeasure (t : ℝ) S = 0 → μ S = 0) ∨
      ((∀ S : Set (EuclideanSpace ℝ (Fin n)), μ S = 0 →
        Measure.hausdorffMeasure (s : ℝ) S = 0) ∧
        Measure.hausdorffMeasure (s : ℝ) E ≠ 0)) :
    ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  let P := euclideanPresentation n
  let ν := (Measure.hausdorffMeasure (s : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure
  obtain ⟨A,hA⟩ := hausdorffAchievingOracle P E
  obtain ⟨B,hAB,hR⟩ := exists_stull_outerMeasure_retention n μ E hμ hne hfin A
  have hAch : (⨆ x ∈ E, (staticPointDimensions P B x).1) = dimH E :=
    le_antisymm (hausdorffAchievingOracle_stable P E A B hA hAB)
      (hausdorffLeSupPointDimension P E B)
  refine ⟨B,?_⟩
  by_cases hzero : dimH E = 0
  · refine ⟨hAch,?_⟩
    intro J ε hε
    obtain ⟨x,hx⟩ := stull_nonempty_of_outerMeasure_retention μ hne (hR J ε hε)
    change x ∈ HausdorffRetentionSet P E B J ε at hx
    refine ⟨x,hx.1,?_,hx.2⟩
    rw [hzero]
    exact bot_le
  · apply (optimalHausdorffOracle_euclidean_iff_retention n E B
      (pos_iff_ne_zero.mpr hzero)).2
    refine ⟨hAch,?_⟩
    intro J ε hε
    let R := HausdorffRetentionSet P E B J ε
    have hsub : R ⊆ E := fun _ hx => hx.1
    apply stull_dim_eq_of_outerMeasure_retention dimH
      (fun _ _ h => dimH_mono h) μ ν hsub hne (hR J ε hε)
    rcases hAC with h | ⟨h,hpos⟩
    · left
      intro S hS
      rw [hs] at hS
      obtain ⟨t,htS,hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hS
      exact h t (ENNReal.coe_lt_coe.mp hts) S (hausdorffMeasure_of_dimH_lt htS)
    · right
      refine ⟨?_,?_,?_⟩
      · intro S hS
        exact h S hS
      · exact hpos
      · intro S hS
        rw [hs] at hS
        exact hausdorffMeasure_of_dimH_lt hS

/-- A finite positive critical Hausdorff measure suffices for
an optimal Hausdorff oracle, even for an arbitrary nonmeasurable
subset of Euclidean space. Stull, Corollary 14. -/
theorem exists_optimalHausdorffOracle_of_hausdorff_sSet
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0)
    (hne : Measure.hausdorffMeasure (s : ℝ) E ≠ 0)
    (hfin : Measure.hausdorffMeasure (s : ℝ) E ≠ ⊤) :
    ∃ A : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E A := by
  let M : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.hausdorffMeasure (s : ℝ)
  have hd : dimH E = (s : ℝ≥0∞) :=
    dimH_of_hausdorffMeasure_ne_zero_ne_top hne hfin
  have hm : borel (EuclideanSpace ℝ (Fin n)) ≤ M.toOuterMeasure.caratheodory := by
    rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))]
    exact le_toOuterMeasure_caratheodory M
  exact exists_optimalHausdorffOracle_of_metricOuterMeasure n E s hd
    M.toOuterMeasure hm hne hfin (Or.inr ⟨fun _ h => h,hne⟩)

private theorem stull_packingDimension_mono {X : Type*} [MetricSpace X]
    (P : Presentation X) : Monotone (metricPackingDimension : Set X → ℝ≥0∞) := by
  intro S T hST
  obtain ⟨A,hA⟩ := packingAchievingOracle P T
  exact (packingLeSupPointDimension P S A).trans
    ((iSup₂_le fun x hx =>
      le_iSup_of_le x (le_iSup_of_le (hST hx) le_rfl)).trans hA)

/-- Packing optimality from a finite positive outer measure and
either absolute-continuity direction at the critical exponent.
Stull, Theorem 39. Both the attainment and witness clauses use
upper point dimension. The source set need not be measurable. -/
theorem exists_optimalPackingOracle_of_metricOuterMeasure
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0)
    (hs : metricPackingDimension E = (s : ℝ≥0∞))
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤)
    (hAC :
      (∀ S : Set (EuclideanSpace ℝ (Fin n)),
        stullPackingMeasure (s : ℝ) S = 0 → μ S = 0) ∨
      ((∀ S : Set (EuclideanSpace ℝ (Fin n)), μ S = 0 →
        stullPackingMeasure (s : ℝ) S = 0) ∧
        stullPackingMeasure (s : ℝ) E ≠ 0)) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A := by
  let P := euclideanPresentation n
  let ν : OuterMeasure (EuclideanSpace ℝ (Fin n)) := stullPackingMeasure (s : ℝ)
  obtain ⟨A,hA⟩ := packingAchievingOracle P E
  obtain ⟨B,hAB,hR⟩ := exists_stull_outerMeasure_retention n μ E hμ hne hfin A
  have hAch : (⨆ x ∈ E, (staticPointDimensions P B x).2) = metricPackingDimension E :=
    le_antisymm (packingAchievingOracle_stable P E A B hA hAB)
      (packingLeSupPointDimension P E B)
  refine ⟨B,?_⟩
  by_cases hzero : metricPackingDimension E = 0
  · refine ⟨hAch,?_⟩
    intro J ε hε
    obtain ⟨x,hx⟩ := stull_nonempty_of_outerMeasure_retention μ hne (hR J ε hε)
    change x ∈ PackingRetentionSet P E B J ε at hx
    refine ⟨x,hx,?_⟩
    rw [hzero]
    exact bot_le
  · have hf : metricPackingDimension E ≠ ⊤ := by rw [hs]; simp
    apply (optimalPackingOracle_iff_retention P E B (pos_iff_ne_zero.mpr hzero) hf).2
    refine ⟨hAch,?_⟩
    intro J ε hε
    let R := PackingRetentionSet P E B J ε
    have hsub : R ⊆ E := fun _ hx => hx.1
    have hnull : μ (E \ R) = 0 := hR J ε hε
    apply stull_dim_eq_of_outerMeasure_retention metricPackingDimension
      (stull_packingDimension_mono P) μ ν hsub hne hnull
    have hsmall (S : Set (EuclideanSpace ℝ (Fin n)))
        (hS : metricPackingDimension S < metricPackingDimension E) : ν S = 0 := by
      rw [hs] at hS
      exact stullPackingMeasure_null_of_dim_lt S (s : ℝ)
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hS)
    rcases hAC with h | ⟨h,hpos⟩
    · exact Or.inl fun S hS => h S (hsmall S hS)
    · exact Or.inr ⟨h,hpos,hsmall⟩

/-- The packing s-set application, once the Borel
Carathéodory property of the specified-radius packing outer
measure is available. Stull, Lemma 40, finite-measure case. -/
theorem exists_optimalPackingOracle_of_packing_sSet
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ≥0)
    (hs : metricPackingDimension E = (s : ℝ≥0∞))
    (hmetric : borel (EuclideanSpace ℝ (Fin n)) ≤
      (stullPackingMeasure (X := EuclideanSpace ℝ (Fin n)) (s : ℝ)).caratheodory)
    (hne : stullPackingMeasure (s : ℝ) E ≠ 0)
    (hfin : stullPackingMeasure (s : ℝ) E ≠ ⊤) :
    ∃ A : Set ℕ, OptimalPackingOracle (euclideanPresentation n) E A :=
  exists_optimalPackingOracle_of_metricOuterMeasure n E s hs
    (stullPackingMeasure (s : ℝ)) hmetric hne hfin (Or.inl fun _ h => h)

end Kolmogorov.PointToSet
