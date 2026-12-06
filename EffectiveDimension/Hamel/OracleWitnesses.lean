/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.HamelBasisOfDimension
import EffectiveDimension.Euclidean.AlmostEveryRealFullDimension
import KolmogorovMathlib.PointToSet.ComputableMetric.Presentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Exact relative-dimension witnesses in a retained-digit Cantor set

The retained-digit probability measure gives an almost-everywhere lower
bound on relative effective dimension. A pointwise upper bound then gives
continuum many points of exact relative dimension.

Reference: Lutz–Qi–Yu, The Point-to-Set Principle and the Dimensions of
Hamel Bases, Theorem 1.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal Cardinal

/-- The points of the retained-digit Cantor set whose lower effective
dimension relative to the given oracle equals the retained-digit density.
Lutz–Qi–Yu, Theorem 1, exact oracle witnesses. -/
def hamelOracleWitnessSet (s : ℝ) (A : Set ℕ) : Set ℝ :=
  {x | x ∈ hamelCantorSet s ∧
    (staticPointDimensions realPresentation A x).1 = ENNReal.ofReal s}

/-- Almost every point for the retained-digit probability measure has
lower effective dimension at least the retained-digit density relative
to any fixed oracle. Lutz–Qi–Yu, Theorem 1, oracle witnesses. -/
theorem hamelCantorMeasure_pointDimension_ae
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Set ℕ) :
    ∀ᵐ x ∂(hamelCantorMeasure s),
      ENNReal.ofReal s ≤
        (staticPointDimensions realPresentation A x).1 := by
  classical
  rcases hs0.eq_or_lt with hzero | hspos
  · subst s
    simp
  let d : ℝ → ℝ≥0∞ :=
    fun x => (staticPointDimensions realPresentation A x).1
  have hgood (q : ℚ) :
      ∀ᵐ x ∂(hamelCantorMeasure s),
        (q : ℝ) < s → ENNReal.ofReal (q : ℝ) ≤ d x := by
    by_cases hqs : (q : ℝ) < s
    · let Z : Set ℝ := {x | d x < ENNReal.ofReal (q : ℝ)}
      have hdim : dimH Z ≤ ENNReal.ofReal (q : ℝ) := by
        calc
          dimH Z ≤ ⨆ x ∈ Z, d x :=
            hausdorffLeSupPointDimension realPresentation Z A
          _ ≤ ENNReal.ofReal (q : ℝ) := by
            refine iSup_le fun x => iSup_le fun hx => ?_
            exact le_of_lt
              (show d x < ENNReal.ofReal (q : ℝ) from hx)
      have hlt : ENNReal.ofReal (q : ℝ) < ENNReal.ofReal s :=
        (ENNReal.ofReal_lt_ofReal_iff hspos).mpr hqs
      have hnull :
          hamelCantorMeasure s
            {x : ℝ | d x < ENNReal.ofReal (q : ℝ)} = 0 :=
        hamelCantorMeasure_eq_zero_of_dimH_lt hspos hs1
          (hdim.trans_lt hlt)
      have hge :
          ∀ᵐ x ∂(hamelCantorMeasure s),
            ENNReal.ofReal (q : ℝ) ≤ d x := by
        rw [ae_iff]
        simpa only [not_le] using hnull
      filter_upwards [hge] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall
        fun _ h => False.elim (hqs h)
  have hall :
      ∀ᵐ x ∂(hamelCantorMeasure s),
        ∀ q : ℚ, (q : ℝ) < s → ENNReal.ofReal (q : ℝ) ≤ d x :=
    ae_all_iff.2 hgood
  filter_upwards [hall] with x hx
  change ENNReal.ofReal s ≤ d x
  by_contra hnot
  have hlt : d x < ENNReal.ofReal s := lt_of_not_ge hnot
  have hfinite : d x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt.le
  have hreal : (d x).toReal < s :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mp hlt
  obtain ⟨q, hdq, hqs⟩ := exists_rat_btwn hreal
  have hq : d x < ENNReal.ofReal (q : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hdq
  exact (not_le_of_gt hq) (hx q hqs)

/-- A pointwise upper bound on the retained-digit Cantor set gives
continuum many points of exact relative dimension. A measurable null
hull supplies a Borel subset of full Cantor measure.
Lutz–Qi–Yu, Theorem 1, exact oracle witnesses. -/
theorem hamelOracleWitnessSet_cardinality_of_pointDimension_le
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (A : Set ℕ)
    (hupper : ∀ x ∈ hamelCantorSet s,
      (staticPointDimensions realPresentation A x).1 ≤
        ENNReal.ofReal s) :
    #(hamelOracleWitnessSet s A) = 𝔠 := by
  classical
  let bad : Set ℝ :=
    {x | ¬ ENNReal.ofReal s ≤
      (staticPointDimensions realPresentation A x).1}
  let hull : Set ℝ := toMeasurable (hamelCantorMeasure s) bad
  let E : Set ℝ := hamelCantorSet s \ hull
  let F : Set ℝ := hamelOracleWitnessSet s A
  change #F = 𝔠
  have hbad : hamelCantorMeasure s bad = 0 :=
    ae_iff.mp (hamelCantorMeasure_pointDimension_ae hs0.le hs1 A)
  have hhull : hamelCantorMeasure s hull = 0 := by
    dsimp only [hull]
    rw [measure_toMeasurable, hbad]
  have hKmeas : MeasurableSet (hamelCantorSet s) := by
    exact (isCompact_binaryImage (hamelCantorMask s)).isClosed.measurableSet
  have hEmeas : MeasurableSet E := by
    change MeasurableSet
      (hamelCantorSet s \ toMeasurable (hamelCantorMeasure s) bad)
    exact hKmeas.diff (measurableSet_toMeasurable _ _)
  have hEmass : hamelCantorMeasure s E = 1 := by
    change hamelCantorMeasure s (hamelCantorSet s \ hull) = 1
    rw [measure_sdiff_null hhull, hamelCantorMeasure_set]
  have hEF : E ⊆ F := by
    intro x hx
    change x ∈ hamelCantorSet s ∧ x ∉ hull at hx
    refine ⟨hx.1, le_antisymm (hupper x hx.1) ?_⟩
    by_contra h
    exact hx.2
      ((subset_toMeasurable (hamelCantorMeasure s) bad)
        (show x ∈ bad from h))
  have hEunc : ¬ Countable E := by
    intro h
    have hcount : E.Countable := h
    have hdim : dimH E < ENNReal.ofReal s := by
      rw [hcount.dimH_zero]
      exact ENNReal.ofReal_pos.mpr hs0
    have hz :=
      hamelCantorMeasure_eq_zero_of_dimH_lt hs0 hs1 hdim
    rw [hEmass] at hz
    exact one_ne_zero hz
  let : StandardBorelSpace E := hEmeas.standardBorel
  have hRunc : ¬ Countable ℝ := by
    intro h
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr h
    rw [Cardinal.mk_real] at hle
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
  let e : E ≃ᵐ ℝ :=
    PolishSpace.measurableEquivOfNotCountable hEunc hRunc
  have hEcard : #E = 𝔠 :=
    (Cardinal.mk_congr e.toEquiv).trans Cardinal.mk_real
  apply le_antisymm
  · exact (Cardinal.mk_set_le F).trans_eq Cardinal.mk_real
  · rw [← hEcard]
    exact Cardinal.mk_le_mk_of_subset hEF

/-- The retained-digit set at density one contains continuum many
points of lower effective dimension one relative to every oracle.
Lutz–Qi–Yu, Theorem 1, the dimension-one oracle witnesses. -/
theorem hamelOracleWitnessSet_one_cardinality (A : Set ℕ) :
    #(hamelOracleWitnessSet 1 A) = 𝔠 := by
  refine hamelOracleWitnessSet_cardinality_of_pointDimension_le
    (s := (1 : ℝ)) zero_lt_one le_rfl A ?_
  intro x hx
  have hlow := real_point_dimension_lower_le_upper A x
  have hupp := real_point_dimension_upper_le_one A x
    (hamelCantorSet_subset_Icc 1 hx)
  simpa only [ENNReal.ofReal_one] using hlow.trans hupp

end Kolmogorov.PointToSet
