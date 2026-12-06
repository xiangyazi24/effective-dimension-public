/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ProductPacking
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# N. Lutz, Theorems 3 and 10: the nonempty-factor premise is necessary

N. Lutz, "Fractal intersections and products via algorithmic dimension"
(arXiv:1612.01659v6), Theorem 3 (= the first inequality of Theorem 10) states
`dim_H(E) + dim_H(F) ≤ dim_H(E × F)` for all `E ⊆ ℝᵐ`, `F ⊆ ℝⁿ`. With `F = ∅` the product is
empty, so the inequality fails whenever `dim_H E > 0`.
`euclideanProduct_dimension_lower` and `euclideanProduct_dimension_chain` carry the
nonempty premises; this file shows they cannot be dropped, and that the inequality is
otherwise true exactly when it is trivial.
-/

namespace Kolmogorov.PointToSet

open Set

/-- The whole line has Hausdorff dimension one. -/
theorem dimH_univ_euclideanOne : dimH (univ : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  simp

/-- **N. Lutz, Theorem 3 (and Theorem 10, inequality (7)) is false without nonempty
factors**: `E = ℝ`, `F = ∅`. -/
theorem nLutz_theorem3_empty_factor_counterexample :
    ¬ ∀ (E : Set (EuclideanSpace ℝ (Fin 1))) (F : Set (EuclideanSpace ℝ (Fin 1))),
      dimH E + dimH F ≤ dimH (euclideanProductSet 1 1 E F) := by
  intro h
  have h1 := h univ ∅
  rw [euclideanProductSet_empty_right, dimH_empty, add_zero, dimH_univ_euclideanOne] at h1
  exact absurd h1 (by norm_num)

/-- With either factor empty, the printed inequality holds exactly when the other factor
has Hausdorff dimension zero; with both nonempty it is Lutz's Theorem 3. -/
theorem euclideanProduct_dimension_lower_iff
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    dimH E + dimH F ≤ dimH (euclideanProductSet m n E F) ↔
      (E.Nonempty ∧ F.Nonempty) ∨ dimH E + dimH F = 0 := by
  constructor
  · intro h
    by_cases hE : E.Nonempty
    · by_cases hF : F.Nonempty
      · exact Or.inl ⟨hE, hF⟩
      · right
        rw [not_nonempty_iff_eq_empty] at hF
        subst hF
        rw [euclideanProductSet_empty_right] at h
        simp only [dimH_empty] at h ⊢
        exact le_antisymm h bot_le
    · right
      rw [not_nonempty_iff_eq_empty] at hE
      subst hE
      rw [euclideanProductSet_empty_left] at h
      simp only [dimH_empty] at h ⊢
      exact le_antisymm h bot_le
  · rintro (⟨hE, hF⟩ | h0)
    · exact euclideanProduct_dimension_lower m n hm hn E F hE hF
    · rw [h0]; exact bot_le

end Kolmogorov.PointToSet
