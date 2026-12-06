/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.StullDimensionLevels
import EffectiveDimension.Optimal.StullNoOptimalOracles
import EffectiveDimension.Projections.OptimalOracleUnion

/-!
# Sets with exactly one kind of optimal oracle

Under the continuum hypothesis, for `0 < s₁ < s₂ ≤ 1` there is a set of reals
with Hausdorff dimension `s₁` and packing dimension `s₂` that has an optimal
Hausdorff oracle but no optimal packing oracle, and one that has an optimal
packing oracle but no optimal Hausdorff oracle.

Reference: D. M. Stull (2022), Corollary 42 and Theorem 43.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- **Stull, Corollary 42.** Under the continuum hypothesis, for
`0 < s₁ < s₂ ≤ 1` some set of reals has Hausdorff dimension `s₁`, packing
dimension `s₂`, an optimal Hausdorff oracle and no optimal packing oracle. -/
theorem exists_set_optimalHausdorff_without_optimalPacking_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) {s₁ s₂ : ℝ}
    (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (h₂ : s₂ ≤ 1) :
    ∃ E : Set ℝ, _root_.dimH E = ENNReal.ofReal s₁ ∧
      metricPackingDimension E = ENNReal.ofReal s₂ ∧
      (∃ A : Set ℕ, OptimalHausdorffOracle realPresentation E A) ∧
      (∀ A : Set ℕ, ¬ OptimalPackingOracle realPresentation E A) := by
  obtain ⟨G, hGH, hGP, -, hGnP⟩ :=
    exists_set_without_optimalOracles_of_CH CH (half_pos h₁)
      (by linarith : s₁ / 2 < s₂) h₂
  have hm1 : s₁ < (s₁ + s₂) / 2 := by linarith
  have hm2 : (s₁ + s₂) / 2 < s₂ := by linarith
  obtain ⟨hFH, hFP, hFoH, -⟩ :=
    dimensionLevelSet_optimal h₁.le hm1 (hm2.le.trans h₂)
  have hdim : _root_.dimH (dimensionLevelSet s₁ ((s₁ + s₂) / 2) ∪ G) =
      ENNReal.ofReal s₁ := by
    rw [dimH_union, hFH, hGH]
    exact max_eq_left (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨dimensionLevelSet s₁ ((s₁ + s₂) / 2) ∪ G, hdim, ?_, ?_, ?_⟩
  · rw [packingDimension_union_eq_max realPresentation, hFP, hGP]
    exact max_eq_right (ENNReal.ofReal_le_ofReal hm2.le)
  · exact exists_optimalHausdorffOracle_of_subset_dim_eq realPresentation
      Set.subset_union_left (hFH.trans hdim.symm) ⟨∅, hFoH⟩
  · intro A hA
    refine hGnP A (optimalPackingOracle_of_union_of_dim_lt realPresentation _ G A
      ?_ (by rw [hGP]; exact ENNReal.ofReal_ne_top) hA)
    rw [hFP, hGP]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hm2

/-- **Stull, Theorem 43.** Under the continuum hypothesis, for
`0 < s₁ < s₂ ≤ 1` some set of reals has Hausdorff dimension `s₁`, packing
dimension `s₂`, an optimal packing oracle and no optimal Hausdorff oracle. -/
theorem exists_set_optimalPacking_without_optimalHausdorff_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) {s₁ s₂ : ℝ}
    (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (h₂ : s₂ ≤ 1) :
    ∃ E : Set ℝ, _root_.dimH E = ENNReal.ofReal s₁ ∧
      metricPackingDimension E = ENNReal.ofReal s₂ ∧
      (∃ A : Set ℕ, OptimalPackingOracle realPresentation E A) ∧
      (∀ A : Set ℕ, ¬ OptimalHausdorffOracle realPresentation E A) := by
  obtain ⟨G, hGH, hGP, hGnH, -⟩ :=
    exists_set_without_optimalOracles_of_CH CH h₁ h₁₂ h₂
  obtain ⟨hFH, hFP, -, hFoP⟩ :=
    dimensionLevelSet_optimal (le_refl (0 : ℝ)) (h₁.trans h₁₂) h₂
  have hpack : metricPackingDimension (dimensionLevelSet 0 s₂ ∪ G) =
      ENNReal.ofReal s₂ := by
    rw [packingDimension_union_eq_max realPresentation, hFP, hGP]
    exact max_self _
  refine ⟨dimensionLevelSet 0 s₂ ∪ G, ?_, hpack, ?_, ?_⟩
  · rw [dimH_union, hFH, hGH]
    exact max_eq_right (ENNReal.ofReal_le_ofReal h₁.le)
  · exact exists_optimalPackingOracle_of_subset_dim_eq realPresentation
      Set.subset_union_left (hFP.trans hpack.symm) ⟨∅, hFoP⟩
  · intro A hA
    refine hGnH A (optimalHausdorffOracle_of_union_of_dim_lt realPresentation _ G A
      ?_ (by rw [hGH]; exact ENNReal.ofReal_ne_top) hA)
    rw [hFH, hGH]
    exact (ENNReal.ofReal_lt_ofReal_iff h₁).2 h₁

end Kolmogorov.PointToSet
