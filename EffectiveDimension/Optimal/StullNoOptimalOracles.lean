/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DilutionOptimality
import EffectiveDimension.Optimal.CHNonoptimalSetNonoptimal

/-!
# Sets without optimal oracles of either kind

Under the continuum hypothesis, for `0 < s₁ < s₂ ≤ 1` there is a set of reals
with Hausdorff dimension `s₁`, packing dimension `s₂`, no optimal Hausdorff
oracle and no optimal packing oracle.

The set is the dilution by `s₂` of the transfinite construction of dimension
`s₁ / s₂`.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Theorem 41.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The transfinite construction lies in `[0,1)`. -/
theorem stullSet_subset_Ico {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) :
    ∀ x ∈ stullSet s O stullRelativeChoices, 0 ≤ x ∧ x < 1 := by
  intro x hx
  refine ⟨(stullSet_subset_Icc s O stullRelativeChoices hx).1, ?_⟩
  rw [stullSet_eq_range] at hx
  obtain ⟨A, rfl⟩ := hx
  have h := binaryReal_prefix_strict_upper (stullConstructionStream s O A)
    (stullConstructionStream_canonical hs hsone O A) 0
  have h0 : ((Kolmogorov.bitsValue ([] : BitString) : ℚ) : ℝ) = 0 := by
    simp [Kolmogorov.bitsValue, Kolmogorov.bitsNum]
  simp only [binaryPrefix, List.range_zero, List.map_nil, h0, zero_add,
    pow_zero, div_one] at h
  exact h

/-- **Stull, Theorem 41.** Under the continuum hypothesis, for
`0 < s₁ < s₂ ≤ 1` some set of reals has Hausdorff dimension `s₁`, packing
dimension `s₂`, and admits neither an optimal Hausdorff oracle nor an optimal
packing oracle. -/
theorem exists_set_without_optimalOracles_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) {s₁ s₂ : ℝ}
    (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (h₂ : s₂ ≤ 1) :
    ∃ E : Set ℝ, _root_.dimH E = ENNReal.ofReal s₁ ∧
      metricPackingDimension E = ENNReal.ofReal s₂ ∧
      (∀ A : Set ℕ, ¬ OptimalHausdorffOracle realPresentation E A) ∧
      (∀ A : Set ℕ, ¬ OptimalPackingOracle realPresentation E A) := by
  obtain ⟨O⟩ := countablePredecessorOrder_sets_of_CH CH
  have hs₂ : 0 < s₂ := h₁.trans h₁₂
  rcases h₂.lt_or_eq with hlt | heq
  · have hq0 : 0 < s₁ / s₂ := div_pos h₁ hs₂
    have hq1 : s₁ / s₂ < 1 := (div_lt_one hs₂).2 h₁₂
    have hS := stullSet_subset_Ico hq0 hq1 O
    refine ⟨dilutedReal s₂ '' stullSet (s₁ / s₂) O stullRelativeChoices,
      ?_, ?_, fun A hA => ?_, fun A hA => ?_⟩
    · rw [dimH_dilutedReal_image hs₂ hlt hS, stullSet_hausdorffDimension hq0 hq1 O,
        ← ENNReal.ofReal_mul hs₂.le, mul_div_cancel₀ _ hs₂.ne']
    · rw [metricPackingDimension_dilutedReal_image hs₂ hlt hS,
        stullSet_packingDimension hq0 hq1 O, mul_one]
    · exact stullSet_not_optimalHausdorffOracle hq0 hq1 O A
        (optimalHausdorffOracle_of_dilutedReal_image hs₂ hlt hS hA)
    · exact stullSet_not_optimalPackingOracle hq0 hq1 O A
        (optimalPackingOracle_of_dilutedReal_image hs₂ hlt hS hA)
  · subst heq
    refine ⟨stullSet s₁ O stullRelativeChoices, ?_, ?_,
      stullSet_not_optimalHausdorffOracle h₁ h₁₂ O,
      stullSet_not_optimalPackingOracle h₁ h₁₂ O⟩
    · exact stullSet_hausdorffDimension h₁ h₁₂ O
    · rw [stullSet_packingDimension h₁ h₁₂ O, ENNReal.ofReal_one]

end Kolmogorov.PointToSet
