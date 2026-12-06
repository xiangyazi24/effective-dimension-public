/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Intersections.TranslationTheorem

/-!
# Attaining oracles and near-maximal points

Neil Lutz, *Fractal Intersections and Products via Algorithmic Dimension*
(arXiv:1612.01659v6), Corollary 8. Both suprema are attained as minima
over oracles. For a nonempty set, every oracle admits points within any
positive real tolerance of the respective classical dimension.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem exists_mem_gt_sub_of_le_sup {X : Type*} {E : Set X} (hE : E.Nonempty)
    {f : X → ℝ≥0∞} {d : ℝ≥0∞} (hd : d ≠ ⊤) (hf : ∀ x, f x ≠ ⊤)
    (hs : d ≤ ⨆ x ∈ E, f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ E, d.toReal - ε < (f x).toReal := by
  by_cases h : 0 ≤ d.toReal - ε
  · have ht : ENNReal.ofReal (d.toReal - ε) < d :=
      (ENNReal.ofReal_lt_iff_lt_toReal h hd).2 (sub_lt_self _ hε)
    have hw := ht.trans_le hs
    simp only [lt_iSup_iff, exists_prop] at hw
    obtain ⟨x, hx, hfx⟩ := hw
    exact ⟨x, hx, (ENNReal.ofReal_lt_iff_lt_toReal h (hf x)).1 hfx⟩
  · obtain ⟨x, hx⟩ := hE
    exact ⟨x, hx, (lt_of_not_ge h).trans_le ENNReal.toReal_nonneg⟩

/-- Lutz, Corollary 8. The Hausdorff and packing oracle clauses hold for all
sets. Each point-witness clause uses nonemptiness, including at dimension zero. -/
theorem nLutz_corollary8 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    (∃ A : Set ℕ, dimH E = ⨆ x ∈ E, (staticPointDimensions (euclideanPresentation n) A x).1) ∧
    (E.Nonempty → ∀ (A : Set ℕ) (ε : ℝ), 0 < ε → ∃ x ∈ E,
      (dimH E).toReal - ε < (staticPointDimensions (euclideanPresentation n) A x).1.toReal) ∧
    (∃ A : Set ℕ, metricPackingDimension E =
      ⨆ x ∈ E, (staticPointDimensions (euclideanPresentation n) A x).2) ∧
    (E.Nonempty → ∀ (A : Set ℕ) (ε : ℝ), 0 < ε → ∃ x ∈ E,
      (metricPackingDimension E).toReal - ε <
        (staticPointDimensions (euclideanPresentation n) A x).2.toReal) := by
  obtain ⟨B, _, hB⟩ := classicalPointToSet_attained (euclideanPresentation n) E ∅
  obtain ⟨hH, hP⟩ := hB B (TuringReducible.refl _)
  refine ⟨⟨B, hH⟩, ?_, ⟨B, hP⟩, ?_⟩
  · intro hE A ε hε
    refine exists_mem_gt_sub_of_le_sup hE (Real.dimH_ne_top E) ?_
      (hausdorffLeSupPointDimension (euclideanPresentation n) E A) hε
    intro x
    exact ne_top_of_le_ne_top (by simp : (n : ℝ≥0∞) ≠ ⊤)
      ((euclidean_lower_relative_dimension_le_upper n A x).trans
        (euclidean_upper_relative_dimension_le_ambient n A x))
  · intro hE A ε hε
    refine exists_mem_gt_sub_of_le_sup hE
      (ne_top_of_le_ne_top (by simp : (n : ℝ≥0∞) ≠ ⊤) (euclideanPackingDimension_le_ambient n E)) ?_
      (packingLeSupPointDimension (euclideanPresentation n) E A) hε
    intro x
    exact ne_top_of_le_ne_top (by simp : (n : ℝ≥0∞) ≠ ⊤)
      (euclidean_upper_relative_dimension_le_ambient n A x)

/-- The empty set refutes both unrestricted witness clauses of Lutz, Corollary 8,
for every oracle and tolerance. -/
theorem nLutz_corollary8_empty (n : ℕ) (A : Set ℕ) (ε : ℝ) :
    let E : Set (EuclideanSpace ℝ (Fin n)) := ∅
    ¬ (∃ x ∈ E, (dimH E).toReal - ε <
      (staticPointDimensions (euclideanPresentation n) A x).1.toReal) ∧
    ¬ (∃ x ∈ E, (metricPackingDimension E).toReal - ε <
      (staticPointDimensions (euclideanPresentation n) A x).2.toReal) := by
  simp

end Kolmogorov.PointToSet
