/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Theorem44
import EffectiveDimension.Distance.OSWCor221Paper
import EffectiveDimension.Distance.FiedlerStullHausdorffWitness

/-!
# Fiedler–Stull (2408.00889), Lemma 33, at the prescribed oracle

For probability measures with a common Frostman exponent and no common line
of full measure, the good pins have Hausdorff dimension at least the Frostman
exponent. The target's rational open-ball masses are lower semicomputable in
the prescribed oracle, which is not enlarged in the conclusion.

The measures need not have compact supports. Normalize their restrictions to
a common closed ball on which the line hypothesis still holds. Retention is
first established for the original target measure, and then passed to its
normalized restriction using preservation of null sets. In particular, no
computability of the normalized restriction or its normalizing mass is needed.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- The normalized restriction to a measurable set is concentrated on its
intersection with the original measure's support, as needed in the
compact-support reduction of Fiedler–Stull (2408.00889), Lemma 33. -/
private theorem oswNRestrict_compl_inter_support
    (m : Measure PlanePoint) {S : Set PlanePoint} (hS : MeasurableSet S) :
    oswNRestrict m S (S ∩ m.support)ᶜ = 0 := by
  have hnull : oswNRestrict m S m.supportᶜ = 0 :=
    oswNRestrict_null m hS (Measure.measure_compl_support (μ := m))
  rw [compl_inter]
  exact measure_union_null (oswNRestrict_compl m hS) hnull

/-- **Fiedler–Stull (2408.00889), Lemma 33**, with the prescribed oracle
unchanged and without compact-support assumptions. If the rational open-ball
masses of the target measure are lower semicomputable in `A`, there is a
subset of the pin support of Hausdorff dimension at least `s` whose pins
have lower dimension at least `s` in `A` and admit distinct targets of
lower dimension at least `s` satisfying (C2) and retention (C3) of the
paper at that same oracle. -/
theorem fiedlerStull2408_lemma33_fixedOracle
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : ℝ≥0} {Cμ Cν : ℝ} (hs1 : s ≤ 1)
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    (A : Set ℕ) (hνA : PinnedBallMeasureLowerSemicomputableIn A ν)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσs : σ < s) :
    ∃ P ⊆ μ.support, (s : ℝ≥0∞) ≤ dimH P ∧
      ∀ x ∈ P,
        (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
        ∃ y ∈ ν.support, x ≠ y ∧
          (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A y).1 ∧
          FiedlerStull2408C2 A σ x y ∧ PinnedConditionC4 A x y := by
  classical
  have hret : ∀ x : PlanePoint, ∀ᵐ y ∂ν, PinnedConditionC4 A x y := by
    intro x
    exact pinnedRetains_ae_of_ballMassLowerSemicomputable
      ν A (oracleJoin A (pointOracle x)) hνA
  obtain ⟨R, hμR, hνR, hlines⟩ :=
    exists_closedBall_no_common_line hμ.measure_singleton_eq_zero hline
  let S : Set PlanePoint := closedBall (0 : PlanePoint) R
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSm : MeasurableSet S := measurableSet_closedBall
  let μS : Measure PlanePoint := oswNRestrict μ S
  let νS : Measure PlanePoint := oswNRestrict ν S
  let : IsProbabilityMeasure μS := isProbabilityMeasure_oswNRestrict μ hSm hμR
  let : IsProbabilityMeasure νS := isProbabilityMeasure_oswNRestrict ν hSm hνR
  have hμS : FrostmanBallBound μS s (Cμ / (μ S).toReal) :=
    hμ.oswNRestrict hSm hμR
  have hνS : FrostmanBallBound νS s (Cν / (ν S).toReal) :=
    hν.oswNRestrict hSm hνR
  have hlineS : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μS L * νS L < 1 := by
    intro L hL
    rcases hlines L hL with h | h
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' prob_le_one)
        (oswNRestrict_line_lt_one hSm hL.measurableSet hμR h)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' prob_le_one)
        (oswNRestrict_line_lt_one hSm hL.measurableSet hνR h)
  -- Retention passes to the restriction by preservation of null sets.
  -- The extra oracle is chosen separately for each fixed pin.
  have hretS : ∀ x : PlanePoint, ∀ᵐ y ∂νS, PinnedConditionC4 A x y := by
    intro x
    exact ae_iff.mpr (oswNRestrict_null ν hSm (ae_iff.mp (hret x)))
  let X : Set PlanePoint := S ∩ μ.support
  let Y : Set PlanePoint := S ∩ ν.support
  have hX : IsCompact X :=
    hSc.inter_right (Measure.isClosed_support (μ := μ))
  have hY : IsCompact Y :=
    hSc.inter_right (Measure.isClosed_support (μ := ν))
  have hμX : μS Xᶜ = 0 := oswNRestrict_compl_inter_support μ hSm
  have hνY : νS Yᶜ = 0 := oswNRestrict_compl_inter_support ν hSm
  obtain ⟨F, -, hFpos, hF⟩ :=
    fiedlerStull2408_goodPins_fixedOracle hX hY μS νS hμX hνY hs1
      hμS hνS hlineS A hretS hσ hσs
  -- Preserve positive outer measure when intersecting with the conull
  -- support and lower-dimension conditions.
  let P : Set PlanePoint :=
    {x | x ∈ X ∧ x ∈ F ∧
      (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1}
  have hXae : ∀ᵐ x ∂μS, x ∈ X :=
    ae_iff.mpr (by simpa only [Set.compl_def] using hμX)
  have hgood : ∀ᵐ x ∂μS, x ∈ X ∧
      (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    hXae.and (frostman_point_dimension_ae_of_ball_bound hμS A)
  have hPpos : 0 < μS P := by
    let N : Set PlanePoint :=
      {x | ¬ (x ∈ X ∧
        (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)}
    have hN : μS N = 0 := ae_iff.mp hgood
    have hsub : F ⊆ P ∪ N := by
      intro x hx
      by_cases h : x ∈ X ∧
          (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1
      · exact Or.inl ⟨h.1, hx, h.2⟩
      · exact Or.inr h
    have hle : μS F ≤ μS P + μS N :=
      (measure_mono (μ := μS) hsub).trans (measure_union_le P N)
    rw [hN, add_zero] at hle
    exact hFpos.trans_le hle
  have hPdim : (s : ℝ≥0∞) ≤ dimH P := by
    by_contra hlt
    exact hPpos.ne' (hμS.measure_zero_of_dimH_lt (lt_of_not_ge hlt))
  refine ⟨P, ?_, hPdim, ?_⟩
  · intro x hx
    have hxX : x ∈ X := hx.1
    exact hxX.2
  · intro x hx
    obtain ⟨y, hyY, hxy, hyd, hc2, hc3⟩ := hF x hx.2.1
    exact ⟨hx.2.2, y, hyY.2, hxy, hyd, hc2, hc3⟩

end

end Kolmogorov.PointToSet
