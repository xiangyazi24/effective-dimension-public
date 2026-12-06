/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullAnalyticCompactUnion

/-!
# Lutz–Stull, Lemma 4.2: an equal-dimension Fσ subset of an analytic set

Every analytic subset of Euclidean space contains a countable union of
compact, hence closed, sets (an Fσ set) of the same Hausdorff dimension.  The positive
dimensional case is `stull_analytic_compactUnion_dimH`; in dimension zero
the ambient space is a single point and the set itself is compact.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

/-- **Lutz–Stull, Lemma 4.2**, in every Euclidean dimension. -/
theorem lutzStull_lemma42 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : AnalyticSet E) :
    ∃ K : ℚ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ q, K q ⊆ E ∧ IsCompact (K q)) ∧
      (∀ q, IsClosed (K q)) ∧ (⋃ q, K q) ⊆ E ∧ dimH (⋃ q, K q) = dimH E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => E, fun _ => ⟨subset_rfl, (Set.toFinite E).isCompact⟩, ?_, ?_, ?_⟩
    · exact fun _ => (Set.toFinite E).isClosed
    · simp
    · simp
  · obtain ⟨K, hK, hsub, hdim⟩ := stull_analytic_compactUnion_dimH n hn E hE
    refine ⟨K, hK, ?_, hsub, hdim⟩
    exact fun q => (hK q).2.isClosed

end Kolmogorov.PointToSet
