/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedParameterDecoder
import EffectiveDimension.Distance.StullPinnedSquareCompression
import EffectiveDimension.Distance.StullPinnedSquareCovers
import EffectiveDimension.Distance.StullPinnedSquareMass
import EffectiveDimension.Distance.StullPinnedSquareMeasureUpper
import EffectiveDimension.Distance.StullPinnedSquareRetentionFailure

/-!
# An effectively compact set with no fixed-oracle pinned witnesses

Stull, arXiv:2207.12501v2, Lemma 30. Lower parameter fibres miss
the required point dimension. On the critical fibre the coordinates
contain an incompressible parameter available to a set of pins of
Hausdorff dimension greater than one.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Set
open scoped ENNReal

/-- The fixed compactness-oracle assertion in Lemma 30 fails
even for the empty oracle and a compact set of finite positive
Hausdorff measure at the target exponent. -/
theorem stullPinned_lemmaThirty_compactOracleCounterexample :
    ∃ (E : Set PlanePoint) (s : ℝ),
      IsCompact E ∧ 1 < s ∧
      0 < Measure.hausdorffMeasure s E ∧ Measure.hausdorffMeasure s E < ⊤ ∧
      EffectivelyCompactIn 2 ∅ E ∧
      ¬ (∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
        ∀ x : PlanePoint, x ∉ B → ∃ y ∈ E, PinnedConditions s ∅ x y) := by
  obtain ⟨w, hw, hirr, ⟨q, hq, hanti, hlim⟩, hrand⟩ := exists_pinnedSquareParameter
  let E := pinnedSquareFibreSet (cantorReal w)
  let s := 1 + pinnedSquareDensity w
  have hs : 1 < s := by
    dsimp [s, pinnedSquareDensity]
    linarith only [hw.1]
  have hsub : pinnedSquareParameterFibre w ⊆ E := by
    rintro _ ⟨⟨u,v⟩, rfl⟩
    exact ⟨(w,u,v), show cantorReal w ≤ cantorReal w from le_rfl, rfl⟩
  have hpos : 0 < Measure.hausdorffMeasure s E :=
    (hausdorffMeasure_pinnedSquareParameterFibre_pos w).trans_le (measure_mono hsub)
  have hfin : Measure.hausdorffMeasure s E < ⊤ :=
    pinnedSquareFibreSet_hausdorffMeasure_lt_top w (pinnedCantorReal_unique hirr)
  have heff : EffectivelyCompactIn 2 ∅ E :=
    effectivelyCompactIn_pinnedSquareFibreSet (cantorReal w) q hq hanti hlim
  refine ⟨E, s, isCompact_pinnedSquareFibreSet _, hs, hpos, hfin, heff, ?_⟩
  apply stullPinned_lemma30_noWitness_of_dimension (dimH_pinnedInterleavedPinSet_gt_one w)
  rintro x hx _ ⟨⟨p,u,v⟩, hp, rfl⟩
  change cantorReal p ≤ cantorReal w at hp
  rcases hp.lt_or_eq with hlt | heq
  · left
    intro hC3
    have hdim := pinnedSquareFibrePoint_lowerDimension_le p u v
    have hstrict : ENNReal.ofReal (1 + pinnedSquareDensity p) < ENNReal.ofReal s := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hs])).mpr
      dsimp [s, pinnedSquareDensity]
      linarith only [hlt]
    exact (not_le_of_gt (hdim.trans_lt hstrict)) hC3
  · have h := pinnedCantorReal_unique hirr p heq
    subst p
    right
    exact pinnedSquareParameterFibre_not_retention hirr hrand x
      (pinnedInterleavedPin_parameterPrefix_computableIn ∅ hirr hx) ⟨(u,v), rfl⟩

end Kolmogorov.PointToSet
