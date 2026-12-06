/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverNonoptimal
import EffectiveDimension.Optimal.OneDimensionalOptimalTransport
import Mathlib.Analysis.Real.OfDigits

/-!
# Lemma 18 from the continuum hypothesis via the covering hypothesis

Under the continuum hypothesis the family of all binary streams is a
full-dimensional donor family of cardinality at most the covering number
of the meager ideal, so the CH-free construction applies to it. This
recovers Stull's Lemma 18 from the more general covering theorem.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- Every real in the unit interval is the value of a binary stream.
Stull, Section 3. -/
theorem exists_binaryReal_eq_of_mem_unitInterval {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : ℕ → Bool, binaryReal w = x := by
  obtain ⟨d, _, hd⟩ :=
    (Real.ofDigits_SurjOn (b := 2) (by norm_num)) hx
  refine ⟨fun k => decide ((d k).val = 1), ?_⟩
  rw [← hd]
  unfold binaryReal Real.ofDigits
  apply tsum_congr
  intro k
  have hk : (d k).val < 2 := (d k).isLt
  have hcases : (d k).val = 0 ∨ (d k).val = 1 := by omega
  rcases hcases with hzero | hone
  · simp [Real.ofDigitsTerm, hzero, div_eq_mul_inv]
  · simp [Real.ofDigitsTerm, hone, div_eq_mul_inv]

/-- The family of all binary streams is a full-dimensional donor family.
Stull, Lemma 18. -/
noncomputable def allStreamsDonorFamily : CoverFullDimensionFamily where
  donors := Set.univ
  image_dimension := by
    apply le_antisymm
    · calc
        _root_.dimH (coverBinaryPoint '' (Set.univ : Set (ℕ → Bool))) ≤
            _root_.dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
          dimH_mono (Set.subset_univ _)
        _ = 1 := by
          rw [Real.dimH_univ_eq_finrank]
          simp
    · have hsub : euclideanOne '' Set.Icc (0 : ℝ) 1 ⊆
          coverBinaryPoint '' (Set.univ : Set (ℕ → Bool)) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨w, hw⟩ := exists_binaryReal_eq_of_mem_unitInterval hx
        exact ⟨w, Set.mem_univ _, by simp [coverBinaryPoint, hw]⟩
      calc
        (1 : ℝ≥0∞) = _root_.dimH (euclideanOne '' Set.Icc (0 : ℝ) 1) := by
          rw [euclideanOne_dimH_image,
            Real.dimH_of_nonempty_interior (by simp)]
          simp
        _ ≤ _ := dimH_mono hsub

/-- Stull's Lemma 18 under the explicit continuum hypothesis, obtained from
the covering theorem. -/
theorem exists_nonoptimalSet_of_continuumHypothesis
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1)
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)),
      E.Nonempty ∧ _root_.dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle (euclideanPresentation 1) E A := by
  refine exists_nonoptimalSet_of_meagerCovering hs hsone
    allStreamsDonorFamily ?_
  have h := meagerCoveringAtLeast_of_continuum_eq_aleph1 CH
  have hc : Cardinal.mk allStreamsDonorFamily.donors =
      Cardinal.mk (ℕ → Bool) := Cardinal.mk_univ
  rw [hc]
  exact h

end Kolmogorov.PointToSet
