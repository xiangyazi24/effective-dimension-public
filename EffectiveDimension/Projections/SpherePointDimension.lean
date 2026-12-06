/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Lower effective dimension under spherical surface measure -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal NNReal

/-- The points of lower effective dimension below a Hausdorff exponent
are null for its Hausdorff measure, in one fixed oracle. Lutz–Stull,
Theorems 2.4 and 1.2/1.3, direction selection in Section 4.1. -/
theorem euclidean_ae_lowerPointDimension_hausdorff
    (n : ℕ) (A : Set ℕ) (d : ℝ≥0) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin n))),
      (d : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation n) A x).1 := by
  let f (x : EuclideanSpace ℝ (Fin n)) :=
    (staticPointDimensions (euclideanPresentation n) A x).1
  let E (q : ℚ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | f x ≤ ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < (d : ℝ≥0∞)}
  have hnull (q : ℚ) : Measure.hausdorffMeasure d (E q) = 0 := by
    by_cases hd : ENNReal.ofReal (q : ℝ) < (d : ℝ≥0∞)
    · have hdim : dimH (E q) ≤ ENNReal.ofReal (q : ℝ) :=
        (hausdorffLeSupPointDimension (euclideanPresentation n) (E q) A).trans
          (iSup₂_le fun x hx => hx.1)
      exact hausdorffMeasure_of_dimH_lt (hdim.trans_lt hd)
    · have hz : E q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hd hx.2
      simp [hz]
  apply ae_iff.mpr
  apply le_antisymm _ bot_le
  have hsubset : {x | ¬ (d : ℝ≥0∞) ≤ f x} ⊆ ⋃ q, E q := by
    intro x hx
    have hlt : f x < (d : ℝ≥0∞) := lt_of_not_ge hx
    have ht : f x ≠ ∞ := ne_top_of_lt hlt
    have hc : (f x).toReal < (d : ℝ) := by
      simpa using (ENNReal.toReal_lt_toReal ht ENNReal.coe_ne_top).mpr hlt
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hc
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal ht]
      exact ENNReal.ofReal_le_ofReal hqlo.le
    · exact (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hqlo.le)
        ENNReal.coe_ne_top).mpr (by simpa using hqhi)
  exact (measure_mono hsubset).trans (le_of_eq (measure_iUnion_null hnull))

/-- For surface measure on the unit sphere, almost every direction has
lower effective dimension at least the dimension of the sphere in the
fixed base oracle. Lutz–Stull, Section 4.1, direction selection. -/
theorem euclidean_ae_sphere_lowerPointDimension (n : ℕ) (A : Set ℕ) :
    ∀ᵐ e ∂(Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ≥0) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1),
      ((n-1 : ℕ) : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation n) A e).1 := by
  simpa using ae_restrict_of_ae (euclidean_ae_lowerPointDimension_hausdorff n A (n-1 : ℕ))

end Kolmogorov.PointToSet
