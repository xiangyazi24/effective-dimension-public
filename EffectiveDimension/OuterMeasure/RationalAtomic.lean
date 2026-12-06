/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import EffectiveDimension.Euclidean.PointChainRule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.OuterMeasure.Operations

/-!
# Rational atomic outer measures

The atomic construction on rational Euclidean points used in
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 3.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- An outer measure on `ℝ^n` is *strongly finite* when
`μ(ℝ^n \ ℚ^n) = 0` and
`∑_{q ∈ ℚ^n} μ({q}) < ∞`.
Here `ℚ^n` is represented by the range of
`rationalEuclideanPoint : (Fin n → ℚ) → EuclideanSpace ℝ (Fin n)`.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 3. -/
def StronglyFiniteOuterMeasure {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0 ∧
    (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) < ⊤

/-- The rational-point atomic outer measure with weights `w`.
It is the countable sum of the weighted Dirac outer measures
`w q • dirac (rationalEuclideanPoint q)`.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 3,
the rational atomic outer measure in Theorem 3.7. -/
noncomputable def rationalAtomicOuterMeasure {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞) :
    OuterMeasure (EuclideanSpace ℝ (Fin n)) :=
  OuterMeasure.sum
    (fun q : Fin n → ℚ =>
      w q • OuterMeasure.dirac (rationalEuclideanPoint q))

open Classical in
/-- Evaluation of the rational atomic outer measure is the sum of the
weights of the rational points belonging to the set.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 3,
Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_apply {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    rationalAtomicOuterMeasure w E =
      ∑' q : Fin n → ℚ,
        if rationalEuclideanPoint q ∈ E then w q else 0 := by
  classical
  rw [rationalAtomicOuterMeasure, OuterMeasure.sum_apply]
  apply tsum_congr
  intro q
  rw [OuterMeasure.smul_dirac_apply]
  by_cases hq : rationalEuclideanPoint q ∈ E
  · simp only [Set.indicator_of_mem hq, ite_eq_left hq]
  · simp only [Set.indicator_of_notMem hq, ite_eq_right hq]

/-- The rational Euclidean point map is injective, since equality of
Euclidean points gives equality of every rational coordinate. -/
private theorem rationalEuclideanPoint_injective {n : ℕ} :
    Function.Injective (rationalEuclideanPoint (d := n)) := by
  intro q r h
  funext i
  have hi : (q i : ℝ) = (r i : ℝ) := by
    simpa only [rationalEuclideanPoint_apply] using
      congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  exact_mod_cast hi

/-- The mass of a rational singleton is exactly its assigned atomic
weight. Injectivity prevents a second rational code from contributing.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 3,
Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_singleton {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞) (q : Fin n → ℚ) :
    rationalAtomicOuterMeasure w {rationalEuclideanPoint q} = w q := by
  classical
  rw [rationalAtomicOuterMeasure_apply]
  rw [tsum_eq_single q]
  · simp
  · intro r hr
    have hpoint :
        rationalEuclideanPoint r ≠ rationalEuclideanPoint q := by
      intro h
      exact hr (rationalEuclideanPoint_injective h)
    simp [hpoint]

/-- The rational atomic outer measure vanishes outside the rational
Euclidean points. Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Section 3, Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_compl_range_eq_zero {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞) :
    rationalAtomicOuterMeasure w
      (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0 := by
  classical
  rw [rationalAtomicOuterMeasure_apply]
  refine ENNReal.tsum_eq_zero.mpr fun q => ?_
  have hmem :
      rationalEuclideanPoint q ∈
        Set.range (rationalEuclideanPoint (d := n)) :=
    ⟨q, rfl⟩
  simp [hmem]

/-- A finite total atomic weight gives a strongly finite outer measure.
The singleton sum is exactly the total weight, and the complement of
the rational points has zero mass.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 3,
Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_stronglyFinite {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞)
    (hw : (∑' q : Fin n → ℚ, w q) < ⊤) :
    StronglyFiniteOuterMeasure (rationalAtomicOuterMeasure w) := by
  refine ⟨rationalAtomicOuterMeasure_compl_range_eq_zero w, ?_⟩
  simpa only [rationalAtomicOuterMeasure_singleton] using hw

/-- Countable subadditivity of the rational atomic outer measure.
This is inherited from the `OuterMeasure.sum` construction.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Section 2,
outer-measure countable subadditivity; Section 3, Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_iUnion_le {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    rationalAtomicOuterMeasure w (⋃ i, E i) ≤
      ∑' i, rationalAtomicOuterMeasure w (E i) :=
  MeasureTheory.measure_iUnion_le (μ := rationalAtomicOuterMeasure w) E

open Classical in
/-- Every strongly finite outer measure is bounded on an arbitrary
set by the sum of its rational singleton masses over the rational
points in that set. This is the countable-subadditivity step used in
the proof of Lutz–Lutz, *Algorithmically Optimal Outer Measures*,
Theorem 3.7, Section 3. -/
theorem stronglyFiniteOuterMeasure_le_tsum_singletons {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    μ E ≤
      ∑' q : Fin n → ℚ,
        if rationalEuclideanPoint q ∈ E
        then μ {rationalEuclideanPoint q} else 0 := by
  classical
  let R : Set (EuclideanSpace ℝ (Fin n)) :=
    Set.range (rationalEuclideanPoint (d := n))
  have hzero : μ (E \ R) = 0 :=
    MeasureTheory.measure_mono_null
      (show E \ R ⊆ Rᶜ by
        intro x hx
        exact hx.2) hμ.1
  have hdecomp : E ∩ R =
      ⋃ q : Fin n → ℚ, ({rationalEuclideanPoint q} ∩ E) := by
    ext x
    constructor
    · rintro ⟨hxE, ⟨q, rfl⟩⟩
      exact Set.mem_iUnion.mpr ⟨q, ⟨by simp, hxE⟩⟩
    · intro hx
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
      exact ⟨hq.2, ⟨q, hq.1.symm⟩⟩
  calc
    μ E ≤ μ (E ∩ R) + μ (E \ R) :=
      MeasureTheory.measure_le_inter_add_sdiff μ E R
    _ = μ (E ∩ R) := by simp only [hzero, add_zero]
    _ ≤ ∑' q : Fin n → ℚ, μ ({rationalEuclideanPoint q} ∩ E) := by
      rw [hdecomp]
      exact MeasureTheory.measure_iUnion_le (μ := μ)
        (fun q : Fin n → ℚ => {rationalEuclideanPoint q} ∩ E)
    _ = ∑' q : Fin n → ℚ,
        if rationalEuclideanPoint q ∈ E
        then μ {rationalEuclideanPoint q} else 0 := by
      apply tsum_congr
      intro q
      by_cases hq : rationalEuclideanPoint q ∈ E
      · have hinter :
            ({rationalEuclideanPoint q} :
              Set (EuclideanSpace ℝ (Fin n))) ∩ E =
                {rationalEuclideanPoint q} := by
          ext x
          constructor
          · intro hx
            exact hx.1
          · intro hx
            have hxeq : x = rationalEuclideanPoint q := by
              simpa only [Set.mem_singleton_iff] using hx
            exact ⟨hx, hxeq ▸ hq⟩
        simp only [hinter, ite_eq_left hq]
      · have hinter :
            ({rationalEuclideanPoint q} :
              Set (EuclideanSpace ℝ (Fin n))) ∩ E = ∅ := by
          ext x
          constructor
          · intro hx
            have hxeq : x = rationalEuclideanPoint q := by
              simpa only [Set.mem_singleton_iff] using hx.1
            exact False.elim (hq (hxeq ▸ hx.2))
          · intro hx
            exact False.elim (Set.notMem_empty x hx)
        simp only [hinter, ite_eq_right hq, MeasureTheory.measure_empty]

end Kolmogorov.PointToSet
