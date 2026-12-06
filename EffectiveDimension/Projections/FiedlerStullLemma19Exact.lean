/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullExactPadding

/-!
# Fiedler–Stull, Lemma 19 with lower box dimension exactly `ε`

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Lemma 19: for
every `ε > 0` there is a set of unit directions of lower box dimension `ε` realizing the
sparse profile against every oracle. `exists_fiedlerStull_weakDirections` gives lower box
dimension at most `ε`; padding with `fiedlerStullPadding ε` (dimension exactly `ε`, unit
directions) keeps the profile, which only asks for one good direction per oracle.
The exact value needs `ε ≤ 1`, since planar direction sets have dimension at most `1`.
-/

namespace Kolmogorov.PointToSet

/-- The profile property is monotone in the direction set. -/
theorem FiedlerStullProfileFamily.mono {D D' : Set PlanePoint} {s : ℝ} {a b : ℕ → ℕ}
    (h : FiedlerStullProfileFamily D s a b) (hDD' : D ⊆ D') :
    FiedlerStullProfileFamily D' s a b := by
  intro A
  obtain ⟨e, he, h1, h2⟩ := h A
  exact ⟨e, hDD' he, h1, h2⟩

/-- **Fiedler–Stull, Lemma 19 (exact form).** For `0 < ε ≤ 1` some set of unit directions
of lower box dimension exactly `ε` (and Hausdorff dimension exactly `ε`) realizes the sparse
profile with erased lengths at most `K · a n`, for a fixed `K`, against every oracle. -/
theorem exists_fiedlerStull_weakDirections_exact (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Set PlanePoint, HasLowerBoxDimension D ε ∧ dimH D = ENNReal.ofReal ε ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧ ∃ K : ℕ,
      FiedlerStullProfileFamily D 1 fiedlerStullSparsePrecision
        (fun n => K * fiedlerStullSparsePrecision n) := by
  obtain ⟨D, hbox, hunit, K, hprof⟩ := exists_fiedlerStull_weakDirections ε hε
  refine ⟨D ∪ fiedlerStullPadding ε, fiedlerStullPadding_union_lowerBox hε hε1 hbox,
    fiedlerStullPadding_union_dimH hε.le hε1 hbox, ?_, K,
    hprof.mono Set.subset_union_left⟩
  rintro e (he | he)
  · exact hunit e he
  · exact fiedlerStullPadding_unit ε e he

end Kolmogorov.PointToSet
