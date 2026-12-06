/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerHausdorffDuality
import EffectiveDimension.OuterMeasure.CutlerPackingLower
import EffectiveDimension.OuterMeasure.CutlerPackingUpper
/-!
# Cutler weak duality

The two pointwise dimension suprema in the weak duality formulas are
over the original set, while admissible probabilities have full mass on
its closure. No measurability of the original set is needed.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric TopologicalSpace
open scoped ENNReal

/-- The packing formula of Cutler weak duality for nonempty subsets of
a separable metric space. -/
theorem cutler_packing_weakDuality {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (hE : E.Nonempty) :
    metricPackingDimension E =
      ⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
        ⨆ x : E, cutlerUpperLocalDimension μ.1 x :=
  le_antisymm (metricPackingDimension_le_iInf_iSup_cutlerUpperLocalDimension E)
    (iInf_iSup_cutlerUpperLocalDimension_le_metricPackingDimension E hE)

/-- Both Hausdorff and packing formulas of Cutler weak duality, with the
same closure-supported domain of probabilities. -/
theorem cutler_weakDuality {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (hE : E.Nonempty) :
    (dimH E =
        ⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
          ⨆ x : E, cutlerLowerLocalDimension μ.1 x) ∧
    (metricPackingDimension E =
        ⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
          ⨆ x : E, cutlerUpperLocalDimension μ.1 x) :=
  ⟨cutler_hausdorff_weakDuality hE, cutler_packing_weakDuality hE⟩

end Kolmogorov.PointToSet
