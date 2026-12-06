/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Distance.PinnedTheorem28Limit
import Mathlib.Tactic.Linarith

/-! # Cap profile below the source lower dimension -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- A fixed strictly subdimension slope bounds the cap profile
from below at every coarser scale, and from above at the full
scale. The additive constant absorbs all exceptional early scales.
The same advice is used for every coarser scale at a given r. -/
theorem projectionCapProfile_of_lowerDimension
    (d : ℕ) (hd : 0 < d) (B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (η : ℝ) (hη : 0 ≤ η)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      let L := Real.logb 2 ((r : ℝ) + 2)
      let σ := advisedCapAdvice d hd B z η r
      (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤ η * (r : ℝ) + C * L + C ∧
      ∀ t : ℕ, t ≤ r →
        η * (t : ℝ) - (C * L + C) ≤ (advisedPrecisionComplexityNat d B z t σ : ℝ) := by
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation d) B z hηdim
  obtain ⟨K, hK, hcap⟩ := advisedCapAdvice_profile_uniform d hd B z
  let C : ℝ := K + η * (N : ℝ)
  have hηN : 0 ≤ η * (N : ℝ) := mul_nonneg hη (Nat.cast_nonneg N)
  refine ⟨C, by dsimp [C]; linarith only [hK, hηN], ?_⟩
  intro r
  dsimp only
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hXL : 0 ≤ (η * (N : ℝ)) * L := mul_nonneg hηN hL
  have hprof := (hcap η hη r).2
  constructor
  · have hfull := (abs_le.mp (hprof r le_rfl)).2
    dsimp [C]
    change _ ≤ η * (r : ℝ) + (K + η * (N : ℝ)) * L + (K + η * (N : ℝ))
    linarith only [hfull, min_le_left (η * (r : ℝ))
      (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ), hηN, hXL]
  · intro t htr
    have ht : η * (t : ℝ) - η * (N : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius t) : ℝ) := by
      by_cases hNt : N ≤ t
      · linarith only [hηN, hN t hNt]
      · have hn' : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hNt))
        exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hn' hη)).trans (Nat.cast_nonneg _)
    have htr' : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    have hcap' : η * (t : ℝ) - η * (N : ℝ) ≤ η * (r : ℝ) :=
      (sub_le_self _ hηN).trans (mul_le_mul_of_nonneg_left htr' hη)
    have hlo := le_min hcap' ht
    have hbound := (abs_le.mp (hprof t htr)).1
    change η * (t : ℝ) - (C * L + C) ≤ _
    dsimp [C]
    linarith only [hlo, hbound, hXL]

end Kolmogorov.PointToSet
