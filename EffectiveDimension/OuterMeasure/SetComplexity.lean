/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import KolmogorovMathlib.AlgorithmicProbability.UniversalSemimeasure
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Set complexity and its associated Euclidean outer measure -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- The least prefix complexity of a rational member, or infinity if none exists. -/
noncomputable def rationalSetComplexity {n : ℕ} (U : Map)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ENat :=
  ⨅ q : Fin n → ℚ, ⨅ _ : rationalEuclideanPoint q ∈ E,
    KPPlain U (rationalEuclideanVectorCode n q)

/-- The supremal prefix weight among rational points in a Euclidean set. -/
noncomputable def rationalSetWeight {n : ℕ} (U : Map)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ q : Fin n → ℚ, ⨆ _ : rationalEuclideanPoint q ∈ E,
    complexityWeight (KPPlain U (rationalEuclideanVectorCode n q))

/-- The weight of a set bounds the prefix weight of each rational member. -/
theorem prefixWeight_le_rationalSetWeight {n : ℕ} (U : Map)
    {E : Set (EuclideanSpace ℝ (Fin n))} {q : Fin n → ℚ}
    (hq : rationalEuclideanPoint q ∈ E) :
    complexityWeight (KPPlain U (rationalEuclideanVectorCode n q)) ≤ rationalSetWeight U E :=
  le_iSup_of_le q (le_iSup_of_le hq le_rfl)

/-- The maximum-prefix-weight construction is a Euclidean outer measure. -/
noncomputable def prefixComplexityOuterMeasure {n : ℕ} (U : Map) :
    OuterMeasure (EuclideanSpace ℝ (Fin n)) where
  measureOf := rationalSetWeight U
  empty := by simp [rationalSetWeight]
  mono := fun h => iSup_le fun _ => iSup_le fun hq =>
    prefixWeight_le_rationalSetWeight U (h hq)
  iUnion_nat := fun F _ => by
    apply iSup_le
    intro q
    apply iSup_le
    intro hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact (prefixWeight_le_rationalSetWeight U hi).trans
      (ENNReal.le_tsum (f := fun j => rationalSetWeight U (F j)) i)

/-- The prefix-complexity outer measure has no mass outside the rational points. -/
theorem prefixComplexityOuterMeasure_rational_support {n : ℕ} (U : Map) :
    prefixComplexityOuterMeasure (n := n) U
      (Set.range (@rationalEuclideanPoint n))ᶜ = 0 := by
  change rationalSetWeight U _ = 0
  simp [rationalSetWeight]

/-- The set weight is exactly the negative base-two exponential of its
least rational prefix complexity, including zero for a rational-free set. -/
theorem rationalSetWeight_eq_complexityWeight {n : ℕ} (U : Map)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    rationalSetWeight U E = complexityWeight (rationalSetComplexity U E) := by
  by_cases h : Nonempty {q : Fin n → ℚ // rationalEuclideanPoint q ∈ E}
  · let _ : Nonempty _ := h
    let f (q : {q : Fin n → ℚ // rationalEuclideanPoint q ∈ E}) :=
      KPPlain U (rationalEuclideanVectorCode n q.1)
    obtain ⟨q, hq⟩ := ENat.exists_eq_iInf f
    have heq : rationalSetComplexity U E = ⨅ q, f q := by
      exact (iInf_subtype'' {q : Fin n → ℚ | rationalEuclideanPoint q ∈ E} _).symm
    apply le_antisymm
    · exact iSup_le fun a => iSup_le fun ha =>
        complexityWeight_le_of_le (iInf_le_of_le a (iInf_le _ ha))
    · rw [heq, ← hq]
      exact prefixWeight_le_rationalSetWeight U q.2
  · have hn (q : Fin n → ℚ) : rationalEuclideanPoint q ∉ E :=
      fun hq => h ⟨⟨q, hq⟩⟩
    simp [rationalSetWeight, rationalSetComplexity, hn]

/-- At a rational singleton the outer measure is its prefix weight. -/
theorem prefixComplexityOuterMeasure_singleton {n : ℕ} (U : Map) (q : Fin n → ℚ) :
    prefixComplexityOuterMeasure (n := n) U {rationalEuclideanPoint q} =
      complexityWeight (KPPlain U (rationalEuclideanVectorCode n q)) := by
  change rationalSetWeight U {rationalEuclideanPoint q} = _
  apply le_antisymm _ (prefixWeight_le_rationalSetWeight U (Set.mem_singleton _))
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  have he : rationalEuclideanPoint a = rationalEuclideanPoint q := ha
  have e : a = q := by
    funext i
    have hcast : (a i : ℝ) = (q i : ℝ) :=
      congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) he
    exact_mod_cast hcast
  rw [e]

/-- The total rational singleton mass is at most one for a prefix decompressor. -/
theorem tsum_prefixComplexityOuterMeasure_singleton_le_one {n : ℕ} (U : Map)
    (hU : IsPrefixDecompressor U) :
    (∑' q : Fin n → ℚ, prefixComplexityOuterMeasure (n := n) U
      {rationalEuclideanPoint q}) ≤ 1 := by
  simp only [prefixComplexityOuterMeasure_singleton]
  have hinj : Function.Injective (rationalEuclideanVectorCode n) := fun a b h => by
    simpa only [rationalEuclideanVectorDecode_code] using
      congrArg (rationalEuclideanVectorDecode n) h
  exact (ENNReal.tsum_comp_le_tsum_of_injective hinj (prefixComplexityWeight U)).trans
    (prefixComplexityWeight_isSemimeasure U hU)

end Kolmogorov.PointToSet
