/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeCells
import EffectiveDimension.Projections.RadialOracleRetention

/-!
# Almost-everywhere retention for the marker tree measure

Fiedler–Stull (2309.11701), Lemma 28 and Lemma 39.

The cell mass bound `μ(cell_r(w)) ≤ 2^(-(K(w) - pad r))`, with `pad r = O(log r)`, gives, by the
Borel–Cantelli argument of `oracleRetention_ae_of_gridWeights`, that for every oracle `J` almost
every point of `μ` retains the base oracle against `J`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Kolmogorov
open scoped ENNReal Classical

noncomputable section

namespace MarkerTree

theorem nOf_le (r : ℕ) : nOf r ≤ Nat.clog 2 (r + 2) + 1 := by
  unfold nOf
  have : Nat.clog 2 (Nat.clog 2 (r + 2)) ≤ Nat.clog 2 (r + 2) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  omega

/-- Retention of the base oracle against every extra oracle, almost everywhere. -/
theorem tree_retention (A : Set ℕ) {μ : Measure PlanePoint} [IsProbabilityMeasure μ]
    (hμ : ∀ d, ∀ G : Set PlanePoint, IsOpen G →
      μ G ≤ ∑ u ∈ ((tree A).V d).filter (fun u => ((tree A).ball u ∩ G).Nonempty), (tree A).wt u)
    (J : Set ℕ) : ∀ᵐ y ∂μ, OracleRetention A J y := by
  obtain ⟨C, hC⟩ := cell_mass_le A hμ
  refine oracleRetention_ae_of_gridWeights μ A J
    (fun r => pinnedMeasureScale r + 3 * nOf r + C) pinnedMeasureScale hC
    pinnedMeasureScale_mass ⟨13 + C, by positivity, fun r => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hs := pinnedMeasureScale_log r
  have hn : (nOf r : ℝ) ≤ (Nat.clog 2 (r + 2) : ℝ) + 1 := by exact_mod_cast nOf_le r
  have hsc : (pinnedMeasureScale r : ℝ) = 2 * (Nat.clog 2 (r + 2) : ℝ) := by
    unfold pinnedMeasureScale; push_cast; ring
  push_cast
  nlinarith [hs, hn, hsc, hL, Nat.cast_nonneg (α := ℝ) C]

end MarkerTree

end

end Kolmogorov.PointToSet
