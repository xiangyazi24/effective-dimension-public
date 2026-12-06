/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleMeasureRetention
import EffectiveDimension.Projections.OptimalHausdorffClosure
import EffectiveDimension.Projections.OptimalPackingOracle
import EffectiveDimension.Projections.ProjectionScaleConsequences
import EffectiveDimension.Projections.MetricOuterMeasureSemimeasure
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Precision retention for restricted outer measures

Stull, Optimal Oracles for Point-to-Set Principles, Section 3.1.
The source set need not be measurable. Restrict the outer measure
before taking its associated Borel measure. Nullity for the latter
implies nullity for the former even on nonmeasurable sets.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal Computability Topology

/-- Restricting an outer measure preserves its Carathéodory
measurable sets. Stull, Section 3.1. -/
theorem stull_restrict_caratheodory {X : Type*} [MeasurableSpace X]
    (μ : OuterMeasure X) (E : Set X)
    (hμ : (inferInstance : MeasurableSpace X) ≤ μ.caratheodory) :
    (inferInstance : MeasurableSpace X) ≤ (OuterMeasure.restrict E μ).caratheodory := by
  intro s hs
  have h := (OuterMeasure.isCaratheodory_iff μ).1 (hμ s hs)
  apply (OuterMeasure.isCaratheodory_iff _).2
  intro t
  simpa only [OuterMeasure.restrict_apply, Set.inter_comm,
    Set.inter_assoc, Set.inter_left_comm, Set.sdiff_eq] using h (t ∩ E)

/-- A finite positive restricted outer measure gives a probability
measure that detects every outer-positive subset of the source.
Stull, Section 3.1, arbitrary source sets. -/
theorem stull_exists_probability_of_outerMeasure {X : Type*}
    [MeasurableSpace X] (μ : OuterMeasure X) (E : Set X)
    (hμ : (inferInstance : MeasurableSpace X) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) :
    ∃ ν : Measure X, ν univ = 1 ∧
      ∀ S : Set X, ν S = 0 → μ (S ∩ E) = 0 := by
  let m := OuterMeasure.restrict E μ
  have hm : (inferInstance : MeasurableSpace X) ≤ m.caratheodory :=
    stull_restrict_caratheodory μ E hμ
  let M := m.toMeasure hm
  have hM : M univ = μ E := by
    dsimp only [M, m]
    rw [toMeasure_apply _ _ MeasurableSet.univ,
      OuterMeasure.restrict_apply, Set.univ_inter]
  let ν : Measure X := (μ E)⁻¹ • M
  refine ⟨ν, ?_, ?_⟩
  · dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, hM,
      ENNReal.inv_mul_cancel hne hfin]
  · intro S hS
    have hc : (μ E)⁻¹ ≠ 0 := by
      exact ENNReal.inv_ne_zero.mpr hfin
    have hprod : (μ E)⁻¹ * M S = 0 := by
      simpa only [ν, Measure.smul_apply, smul_eq_mul] using hS
    have hMS : M S = 0 := (mul_eq_zero.mp hprod).resolve_left hc
    have hle : μ (S ∩ E) ≤ M S := by
      simpa only [m, M, OuterMeasure.restrict_apply] using
        le_toMeasure_apply m hm S
    exact le_antisymm (hle.trans_eq hMS) bot_le

/-- Above any specified base oracle there is an oracle with outer-null
nonretaining points of E for each auxiliary oracle and positive slack.
This is the existential-oracle consequence of Stull, Lemma 12;
it does not require measurability of E or the complexity sublevels. -/
theorem exists_stull_outerMeasure_retention (n : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ (J : Set ℕ) (ε : ℝ), 0 < ε →
        μ (E \ HausdorffRetentionSet (euclideanPresentation n) E B J ε) = 0 := by
  have hμ' : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))) ≤
      μ.caratheodory := by
    simpa only [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))] using hμ
  obtain ⟨ν,hν,hnull⟩ := stull_exists_probability_of_outerMeasure μ E hμ' hne hfin
  obtain ⟨B,hAB,hret⟩ := euclideanProbabilityMeasure_precisionRetention n ν hν.le A
  refine ⟨B,hAB,?_⟩
  intro J ε hε
  let P := euclideanPresentation n
  let Good (x : EuclideanSpace ℝ (Fin n)) : Prop :=
    ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P (oracleJoin B J) x (dyadicRadius r) : ℝ) +
          ε * (r : ℝ)
  have hGood : ∀ᵐ x ∂ν, Good x := by
    filter_upwards [hret J] with x hx
    obtain ⟨c,_,R,hR⟩ := hx
    change ∀ᶠ r : ℕ in atTop, _
    filter_upwards [eventually_ge_atTop R,
      projectionScale_log_error_eventually c c hε] with r hr hlog
    linarith only [hR r hr,hlog]
  have hBad : ν {x | ¬ Good x} = 0 := ae_iff.mp hGood
  have hsubset : E \ HausdorffRetentionSet P E B J ε ⊆ {x | ¬ Good x} ∩ E := by
    intro x hx
    refine ⟨?_,hx.1⟩
    intro h
    exact hx.2 ⟨hx.1,h⟩
  exact measure_mono_null hsubset (hnull _ hBad)

/-- A subset with null complement in a positive outer-measure set
is nonempty. Stull, Theorems 13 and 39. -/
theorem stull_nonempty_of_outerMeasure_retention {X : Type*}
    (μ : OuterMeasure X) {E R : Set X}
    (hpos : μ E ≠ 0) (hnull : μ (E \ R) = 0) :
    R.Nonempty := by
  by_contra h
  have he : R = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  rw [he, Set.sdiff_empty] at hnull
  exact hpos hnull

/-- If a dimension detects null sets for an outer measure in either
of the two absolute-continuity directions, a null-complement subset
retains the full dimension. No measurability is required.
Stull, Theorems 13 and 39. -/
theorem stull_dim_eq_of_outerMeasure_retention {X : Type*}
    (d : Set X → ℝ≥0∞) (hd : Monotone d)
    (μ ν : OuterMeasure X) {E R : Set X}
    (hR : R ⊆ E) (hpos : μ E ≠ 0)
    (hnull : μ (E \ R) = 0)
    (h : (∀ S : Set X, d S < d E → μ S = 0) ∨
      ((∀ S : Set X, μ S = 0 → ν S = 0) ∧ ν E ≠ 0 ∧
        ∀ S : Set X, d S < d E → ν S = 0)) :
    d R = d E := by
  refine le_antisymm (hd hR) ?_
  by_contra! hlt
  have hcover : E ⊆ R ∪ (E \ R) := by
    intro x hx
    by_cases hxR : x ∈ R
    · exact Or.inl hxR
    · exact Or.inr ⟨hx,hxR⟩
  rcases h with hμ | ⟨hν,hνpos,hνsmall⟩
  · apply hpos
    apply le_antisymm _ bot_le
    calc
      μ E ≤ μ (R ∪ (E \ R)) := measure_mono hcover
      _ ≤ μ R + μ (E \ R) := measure_union_le _ _
      _ = 0 := by rw [hμ R hlt,hnull,add_zero]
  · apply hνpos
    apply le_antisymm _ bot_le
    calc
      ν E ≤ ν (R ∪ (E \ R)) := measure_mono hcover
      _ ≤ ν R + ν (E \ R) := measure_union_le _ _
      _ = 0 := by rw [hνsmall R hlt,hν _ hnull,add_zero]

end Kolmogorov.PointToSet
