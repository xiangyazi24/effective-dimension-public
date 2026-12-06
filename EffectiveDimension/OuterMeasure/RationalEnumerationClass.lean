/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.EuclideanRationalEnumeration
import EffectiveDimension.OuterMeasure.EnumerationBudgetObstruction
import EffectiveDimension.OuterMeasure.UniformRationalEnumeration
import EffectiveDimension.OuterMeasure.LowerSemicomputabilityEquivalence
import KolmogorovMathlib.AlgorithmicRandomness.LSCAux
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Enumeration of normalized strongly finite outer measures

Lutz--Lutz, Algorithmically Optimal Outer Measures, Section 3.

The bounded admissibility test checks consistency in both the
finite-set and stage arguments and uses a common singleton budget.
The enumeration covers every normalized strongly finite rationally
lower semicomputable outer measure. Rational and dyadic
approximations give equivalent effectiveness conditions.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open Kolmogorov
open scoped ENNReal BigOperators

/-- Every finite initial segment of the moving singleton example
has accumulated mass equal to its cardinality. This gives the
unbounded singleton budget obstruction in Lemma 3.4. -/
theorem movingDiracMass_accumulated_sum (t : ℕ) :
    (∑ q ∈ Finset.range t, ⨆ s : ℕ, (movingDiracMass s q : ℝ≥0∞)) =
      (t : ℝ≥0∞) := by
  have h (q : ℕ) : (⨆ s : ℕ, (movingDiracMass s q : ℝ≥0∞)) = 1 := by
    apply le_antisymm
    · apply iSup_le
      intro s
      by_cases he : q = s <;> simp [movingDiracMass, he]
    · exact (show (1 : ℝ≥0∞) ≤ (movingDiracMass q q : ℝ≥0∞) by
        simp [movingDiracMass]).trans
        (le_iSup (fun s : ℕ => (movingDiracMass s q : ℝ≥0∞)) q)
  simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]

/-- No natural singleton budget bounds all the accumulated finite
sets, although every individual moving mass has unit budget. -/
theorem movingDiracMass_no_accumulated_budget (b : ℕ) :
    ∃ t : ℕ, (b : ℝ≥0∞) <
      ∑ q ∈ Finset.range t, ⨆ s : ℕ, (movingDiracMass s q : ℝ≥0∞) := by
  refine ⟨b+1, ?_⟩
  rw [movingDiracMass_accumulated_sum]
  exact_mod_cast Nat.lt_succ_self b

/-- The two rational presentations have the same Euclidean points.
Lutz--Lutz, Construction 3.3. -/
theorem rationalReportPoint_eq_rationalPoint (n : ℕ) :
    (rationalReportEuclideanPoint (n := n)) =
      (rationalEuclideanPoint (d := n)) := by
  funext q
  apply PiLp.ext
  intro i
  change rationalReportEuclideanPoint q i = rationalEuclideanPoint q i
  rw [rationalEuclideanPoint_apply]
  rfl

/-- A finite rational set is the image of its coordinate names.
Lutz--Lutz, Section 3. -/
theorem rationalVectorSet_eq_image {n : ℕ} (A : Finset (Fin n → ℚ)) :
    rationalVectorSet A = rationalEuclideanPoint '' (A : Set (Fin n → ℚ)) := by
  ext x
  rfl

/-- Dyadic lower approximations give rational lower approximations
on finite lists. Lutz--Lutz, Section 3. -/
theorem lowerSemicomputableOuterMeasureRat_of_dyadic {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : LowerSemicomputableOuterMeasure μ) :
    LowerSemicomputableOuterMeasureRat μ := by
  obtain ⟨hs, a, ha, hm, hsup, hc⟩ := hμ
  refine ⟨hs, fun s L => (a s L : ℚ) / 2 ^ s, ?_, ?_, ?_, ?_, ?_⟩
  · have h := lscComputable_dyadicRat.comp
      (hc.pair (Computable.fst :
        Computable (@Prod.fst ℕ (List (Fin n → ℚ)))))
    exact h
  · intro s L
    positivity
  · intro s L
    have h := hm L s
    rw [lscDyadicValue_eq_ofReal, lscDyadicValue_eq_ofReal] at h
    exact_mod_cast
      (ENNReal.ofReal_le_ofReal_iff
        (lscDyadicRat_nonneg (a (s+1) L) (s+1))).mp h
  · intro s L
    rw [← lscDyadicValue_eq_ofReal]
    exact ha L s
  · intro L
    simp_rw [← lscDyadicValue_eq_ofReal]
    exact hsup L

/-- The two finite-set effectiveness conventions are equivalent.
Lutz--Lutz, Section 3. -/
theorem lowerSemicomputableOuterMeasureRat_iff_dyadic {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))} :
    LowerSemicomputableOuterMeasureRat μ ↔
      LowerSemicomputableOuterMeasure μ :=
  ⟨lowerSemicomputableOuterMeasure_of_rat,
    lowerSemicomputableOuterMeasureRat_of_dyadic⟩

/-- The class in the checked enumeration is precisely the normalized
strongly finite rationally lower semicomputable class of Euclidean
outer measures. Lutz--Lutz, Lemma 3.5. -/
theorem rationalReportClass_iff_normalized {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) :
    RationalReportOuterMeasureClass
      (rationalReportEuclideanPoint (n := n)) μ ↔
      μ Set.univ ≤ 1 ∧ StronglyFiniteOuterMeasure μ ∧
        LowerSemicomputableOuterMeasureRat μ := by
  rw [rationalReportPoint_eq_rationalPoint]
  unfold RationalReportOuterMeasureClass StronglyFiniteOuterMeasure
    LowerSemicomputableOuterMeasureRat
  simp only [rationalVectorSet_eq_image, lt_top_iff_ne_top]
  constructor
  · rintro ⟨hu, hs, hf, ha⟩
    exact ⟨hu, ⟨hs,hf⟩, ⟨hs,ha⟩⟩
  · rintro ⟨hu, ⟨hs,hf⟩, ⟨_,ha⟩⟩
    exact ⟨hu, hs, hf, ha⟩

/-- The singleton sum of an indexed outer measure obeys its common
natural budget, not merely a finiteness assertion.
Lutz--Lutz, repaired Lemma 3.4. -/
theorem euclideanRationalReportOuterMeasure_singleton_budget
    (n k b : ℕ) :
    (∑' q : Fin n → ℚ,
      euclideanRationalReportOuterMeasure n k b
        {rationalEuclideanPoint q}) ≤ (b : ℝ≥0∞) := by
  rw [← rationalReportPoint_eq_rationalPoint n]
  exact ((boundedPrimRationalTableOfCode (rationalProgramAt k)
    (canonicalReportInput : ℕ → Finset (Fin n → ℚ) → ℕ)).validated
      (fun s => (rationalReportWindow s : List (Fin n → ℚ)).toFinset)
      rationalReportWindow_mono b).toOuterMeasure_singleton_budget
    rationalReportEuclideanPoint rationalReportEuclideanPoint_injective

/-- Every admitted-code outer measure takes values in the unit
interval, is strongly finite and lower semicomputable, and obeys
the common singleton budget. Lutz--Lutz, repaired Lemma 3.4. -/
theorem euclideanRationalReportOuterMeasure_sound (n k b : ℕ) :
    (∀ E, euclideanRationalReportOuterMeasure n k b E ≤ 1) ∧
      StronglyFiniteOuterMeasure (euclideanRationalReportOuterMeasure n k b) ∧
      LowerSemicomputableOuterMeasureRat
        (euclideanRationalReportOuterMeasure n k b) ∧
      (∑' q : Fin n → ℚ, euclideanRationalReportOuterMeasure n k b
        {rationalEuclideanPoint q}) ≤ (b : ℝ≥0∞) := by
  obtain ⟨hu,hf,hl⟩ := (rationalReportClass_iff_normalized _).mp
    (euclideanRationalReportOuterMeasure_mem n k b)
  exact ⟨fun E => ((euclideanRationalReportOuterMeasure n k b).mono
    (Set.subset_univ E)).trans hu, hf, hl,
    euclideanRationalReportOuterMeasure_singleton_budget n k b⟩

/-- The range of the indexed family is exactly the normalized
strongly finite lower semicomputable class in the rational
approximation convention. Lutz--Lutz, repaired Lemma 3.5. -/
theorem range_euclideanRationalReportOuterMeasure_normalized (n : ℕ) :
    Set.range (fun kb : ℕ × ℕ =>
      euclideanRationalReportOuterMeasure n kb.1 kb.2) =
      {μ : OuterMeasure (EuclideanSpace ℝ (Fin n)) |
        μ Set.univ ≤ 1 ∧ StronglyFiniteOuterMeasure μ ∧
          LowerSemicomputableOuterMeasureRat μ} := by
  rw [range_euclideanRationalReportOuterMeasure]
  ext μ
  exact rationalReportClass_iff_normalized μ

/-- The dyadic-numerator convention describes the same enumeration.
Lutz--Lutz, repaired Lemma 3.5. -/
theorem range_euclideanRationalReportOuterMeasure_dyadic (n : ℕ) :
    Set.range (fun kb : ℕ × ℕ =>
      euclideanRationalReportOuterMeasure n kb.1 kb.2) =
      {μ : OuterMeasure (EuclideanSpace ℝ (Fin n)) |
        μ Set.univ ≤ 1 ∧ StronglyFiniteOuterMeasure μ ∧
          LowerSemicomputableOuterMeasure μ} := by
  rw [range_euclideanRationalReportOuterMeasure_normalized]
  ext μ
  change (μ Set.univ ≤ 1 ∧ StronglyFiniteOuterMeasure μ ∧
    LowerSemicomputableOuterMeasureRat μ) ↔
    (μ Set.univ ≤ 1 ∧ StronglyFiniteOuterMeasure μ ∧
      LowerSemicomputableOuterMeasure μ)
  rw [lowerSemicomputableOuterMeasureRat_iff_dyadic]

/-- The finite rational approximation to an indexed outer measure.
Lutz--Lutz, Construction 3.3. -/
def euclideanRationalReportStage (n k b t : ℕ)
    (L : List (Fin n → ℚ)) : ℚ :=
  boundedListReportStage (rationalProgramAt k) b rationalReportWindow t L

/-- Approximations are jointly computable in program, budget,
wait and finite-set input. Lutz--Lutz, Lemmas 3.4 and 3.5. -/
theorem euclideanRationalReportStage_computable (n : ℕ) :
    Computable₂ (fun (a : (ℕ × ℕ) × ℕ) (L : List (Fin n → ℚ)) =>
      euclideanRationalReportStage n a.1.1 a.1.2 a.2 L) :=
  computable_rationalIndexedReportStage

/-- Every finite approximation is nonnegative.
Lutz--Lutz, Lemma 3.4. -/
theorem euclideanRationalReportStage_nonneg
    (n k b t : ℕ) (L : List (Fin n → ℚ)) :
    0 ≤ euclideanRationalReportStage n k b t L :=
  boundedListReportStage_nonneg _ _ _ _ _

/-- Approximations increase with stage and finite-set inclusion.
Lutz--Lutz, Lemma 3.4. -/
theorem euclideanRationalReportStage_mono
    (n k b : ℕ) {s t : ℕ} (hst : s ≤ t)
    {L K : List (Fin n → ℚ)} (hLK : L.toFinset ⊆ K.toFinset) :
    euclideanRationalReportStage n k b s L ≤
      euclideanRationalReportStage n k b t K :=
  boundedListReportStage_mono _ _ _ rationalReportWindow_mono hst hLK

/-- The uniform rational stage sequence has supremum equal to the
outer measure of the represented finite set.
Lutz--Lutz, repaired Lemmas 3.4 and 3.5. -/
theorem euclideanRationalReportStage_iSup
    (n k b : ℕ) (L : List (Fin n → ℚ)) :
    (⨆ t : ℕ, ENNReal.ofReal (euclideanRationalReportStage n k b t L : ℝ)) =
      euclideanRationalReportOuterMeasure n k b (rationalVectorSet L.toFinset) := by
  let m := (boundedPrimRationalTableOfCode (rationalProgramAt k)
    (canonicalReportInput : ℕ → Finset (Fin n → ℚ) → ℕ)).validated
      (fun s => (rationalReportWindow s : List (Fin n → ℚ)).toFinset)
      rationalReportWindow_mono b
  have hs (t : ℕ) : ENNReal.ofReal
      (euclideanRationalReportStage n k b t L : ℝ) = m.content.value t L.toFinset :=
    ofReal_boundedListReportStage _ _ _ rationalReportWindow_mono _ _
  simp_rw [hs]
  rw [rationalVectorSet_eq_image, ← rationalReportPoint_eq_rationalPoint n]
  exact (m.content.toOuterMeasure_image rationalReportEuclideanPoint
    rationalReportEuclideanPoint_injective L.toFinset).symm

/-- Strong finiteness supplies the finite rational-tail property
in the paper's lower semicomputability definition.
Lutz--Lutz, repaired Lemma 3.4. -/
theorem euclideanRationalReportOuterMeasure_finite_tail
    (n k b : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ F : Finset (Fin n → ℚ),
      euclideanRationalReportOuterMeasure n k b (rationalVectorSet F)ᶜ < ε := by
  obtain ⟨F,hF⟩ := (euclideanRationalReportOuterMeasure_mem n k b).exists_finite_tail ε hε
  refine ⟨F, ?_⟩
  rw [rationalVectorSet_eq_image, ← rationalReportPoint_eq_rationalPoint n]
  exact hF

end Kolmogorov.PointToSet
