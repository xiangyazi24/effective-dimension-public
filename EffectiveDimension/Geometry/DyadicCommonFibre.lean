/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentrationDecision

/-! # Exact common sizes while preserving absolute dyadic caps -/

namespace Kolmogorov.PointToSet

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- Use the same geometric ancestor maps with a changed finite cell family. -/
def dyadicRebaseCells (F : DyadicFamilyIndex α n) (T : Finset α) :
    DyadicFamilyIndex α n :=
  { F with cells := T }

/-- The absolute descendant count does not increase upon thinning. -/
theorem dyadicDescendantCount_rebase_le (F : DyadicFamilyIndex α n) {T : Finset α}
    (hT : T ⊆ F.cells) (m : ℕ) (Q : α) :
    dyadicDescendantCount (dyadicRebaseCells F T) m Q ≤ dyadicDescendantCount F m Q := by
  unfold dyadicDescendantCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ hT)

/-- An exact size M can be selected without weakening any absolute cap.
This is the safe condition for thinning a fibre before normalizing. -/
theorem exists_dyadicExactSize_with_caps (F : DyadicFamilyIndex α n) (M : ℕ)
    (hM : M ≤ F.cells.card) (cap : ℕ → α → ℕ)
    (hcap : ∀ m ≤ n, ∀ Q, dyadicDescendantCount F m Q ≤ cap m Q) :
    ∃ T ⊆ F.cells, T.card = M ∧ ∀ m ≤ n, ∀ Q,
      dyadicDescendantCount (dyadicRebaseCells F T) m Q ≤ cap m Q := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hM
  exact ⟨T,hT,hcard,fun m hm Q => (dyadicDescendantCount_rebase_le F hT m Q).trans (hcap m hm Q)⟩

/-- When the original size is at most D*M, trimming to exactly M worsens
the normalized bound by at most D. Without the size comparison one must
keep the absolute caps rather than claim normalized concentration is preserved. -/
theorem exists_dyadicExactSize_with_relative_bound (F : DyadicFamilyIndex α n)
    (M : ℕ) (hM : M ≤ F.cells.card) {D C s : ℝ} (hC : 0 ≤ C)
    (hSize : (F.cells.card:ℝ) ≤ D*(M:ℝ))
    (hCap : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount F m Q:ℝ) ≤
      C*(2:ℝ)^(-s*(m:ℝ))*(F.cells.card:ℝ)) :
    ∃ T ⊆ F.cells, T.card = M ∧ ∀ m ≤ n, ∀ Q,
      (dyadicDescendantCount (dyadicRebaseCells F T) m Q:ℝ) ≤
        (D*C)*(2:ℝ)^(-s*(m:ℝ))*(T.card:ℝ) := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hM
  refine ⟨T,hT,hcard,?_⟩
  intro m hm Q
  have hSub : (dyadicDescendantCount (dyadicRebaseCells F T) m Q:ℝ) ≤
      dyadicDescendantCount F m Q := by
    exact_mod_cast dyadicDescendantCount_rebase_le F hT m Q
  apply hSub.trans
  apply (hCap m hm Q).trans
  rw [hcard,show D*C*(2:ℝ)^(-s*(m:ℝ)) * (M:ℝ) =
    (C*(2:ℝ)^(-s*(m:ℝ)))*(D*(M:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hSize (by positivity)

end Kolmogorov.PointToSet
