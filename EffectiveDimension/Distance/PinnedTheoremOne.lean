/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The sharp conclusion from the exact native limit fields comes
with the three-quarter estimate outside the very same exceptional set. -/
theorem pinnedTheoremOne_of_limitHypotheses
    (E : Set PlanePoint) (s : ℝ) (h : PinnedDistanceLimitHypotheses E s) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B →
        ENNReal.ofReal (s / 4 + 1 / 2) ≤ dimH (pinnedDistanceSet x E) ∧
        ENNReal.ofReal (3 / 4 : ℝ) ≤ dimH (pinnedDistanceSet x E) := by
  obtain ⟨B, hB, hdist⟩ := pinnedConditionalSharpBound E s h
  refine ⟨B, hB, ?_⟩
  intro x hx
  have hn : (3 / 4 : ℝ) ≤ s / 4 + 1 / 2 := by linarith [h.greaterOne]
  exact ⟨hdist x hx, (ENNReal.ofReal_le_ofReal hn).trans (hdist x hx)⟩

end

end Kolmogorov.PointToSet
