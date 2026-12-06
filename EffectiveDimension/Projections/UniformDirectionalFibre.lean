/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalLocal
import EffectiveDimension.Projections.UniformLocalRow
import EffectiveDimension.Line.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yellow and teal fibre bounds for random directions

The capped four-precision fibre bounds of Stull, Lemmas 14--15, on
yellow and teal intervals, for directions that are random up to the
interval length, with the threshold and coefficient chosen before the
direction. Also the arithmetic of the yellow and teal cap targets,
including the nonpositive-target cases.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace

noncomputable section

/-- If the yellow cap target is nonpositive, its interval length
is within three times the tolerance.
Stull, Lemma 14, nonpositive-cap calculation. -/
theorem stullDirectional_yellow_nonpositive_length
    (A : Set ℕ) (x : PlanePoint)
    (θ : ℚ) (a b : ℕ)
    (h :
      pinnedDistancePrecisionProfile A x a +
        ((b - a : ℕ) : ℝ) -
        3 * (θ : ℝ) * (b : ℝ) ≤ 0) :
    ((b - a : ℕ) : ℝ) ≤
      3 * (θ : ℝ) * (b : ℝ) := by
  have hF : 0 ≤ pinnedDistancePrecisionProfile A x a := by
    unfold pinnedDistancePrecisionProfile
    exact Nat.cast_nonneg _
  linarith only [h, hF]

/-- If the teal cap target is nonpositive, its entire
precision profile is within three times the tolerance.
Stull, Lemma 15, nonpositive-cap calculation. -/
theorem stullDirectional_teal_nonpositive_profile
    (A : Set ℕ) (x : PlanePoint)
    (θ : ℚ) (b : ℕ)
    (h :
      pinnedDistancePrecisionProfile A x b -
        3 * (θ : ℝ) * (b : ℝ) ≤ 0) :
    pinnedDistancePrecisionProfile A x b ≤
      3 * (θ : ℝ) * (b : ℝ) := by
  linarith only [h]


/-- The yellow capped fibre bound follows uniformly from direction
randomness whenever the rational cap target is attained.
Stull, Lemma 14 and Section 3.4. -/
theorem stullDirectional_fibreYellow_random
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ (η : ℚ) (t a b : ℕ) (v : PlanePoint),
          N ≤ b → 1 ≤ a → a ≤ b → b - a ≤ t →
          ‖v‖ = 1 → StullDirectionRandom A x C t v →
          0 ≤ η →
          PinnedDistanceYellowInterval
            (pinnedDistancePrecisionProfile A x) a b →
          (η : ℝ) * (b : ℝ) =
            pinnedDistancePrecisionProfile A x a +
              ((b - a : ℕ) : ℝ) -
                3 * (θ : ℝ) * (b : ℝ) →
          (fibreConditionalComplexityNat A x v b a : ℝ) ≤
            (conditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) A x x b a : ℝ) -
              ((b : ℝ) - (a : ℝ)) +
              6 * (θ : ℝ) * (b : ℝ) +
              fibreParameterComplexity A θ η +
              D * Real.logb 2 ((b : ℝ) + 2) + D := by
  obtain ⟨D, hD, NY, hNY, hYellow⟩ :=
    stullProjection_fibreYellow_of_competitors A x θ hθ
  obtain ⟨NC, hNC, hCompetitor⟩ :=
    stullDirection_colored_competitor_condition A x C θ hθ
  obtain ⟨NB, hNB, hBudget⟩ :=
    stullDirection_cap_budget_uniform A x θ hθ
  refine ⟨D, hD, max NY (max NC NB),
    hNY.trans (Nat.le_max_left _ _), ?_⟩
  intro η t a b v hb ha hab hWidth hv hRandom hη hY hTarget
  have hbY : NY ≤ b :=
    (Nat.le_max_left NY (max NC NB)).trans hb
  have hbC : NC ≤ b :=
    (Nat.le_max_left NC NB).trans
      ((Nat.le_max_right NY (max NC NB)).trans hb)
  have hbB : NB ≤ b :=
    (Nat.le_max_right NC NB).trans
      ((Nat.le_max_right NY (max NC NB)).trans hb)
  have hCapAt := hBudget η hη b hbB
  have hCompetitorAt :=
    hCompetitor t b a v η hbC ha hab hWidth hv hRandom hη
      (Or.inl ⟨hY, hTarget⟩)
  have hSub : ((b - a : ℕ) : ℝ) =
      (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  have hTargetReal :
      (η : ℝ) * (b : ℝ) =
        pinnedDistancePrecisionProfile A x a +
          ((b : ℝ) - (a : ℝ)) -
            3 * (θ : ℝ) * (b : ℝ) := by
    rw [← hSub]
    exact hTarget
  exact hYellow η hη a b ha hbY hY hTargetReal
    v hv hCapAt hCompetitorAt

/-- The teal capped fibre bound holds uniformly for random directions,
including green pieces, at an attained rational cap target.
Stull, Lemma 15 and Section 3.4. -/
theorem stullDirectional_fibreTeal_random
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∃ N : ℕ, 4 ≤ N ∧
        ∀ (η : ℚ) (t a b : ℕ) (v : PlanePoint),
          N ≤ b → 1 ≤ a → a ≤ b → b - a ≤ t →
          ‖v‖ = 1 → StullDirectionRandom A x C t v →
          0 ≤ η →
          PinnedDistanceTealInterval
            (pinnedDistancePrecisionProfile A x) a b →
          (η : ℝ) * (b : ℝ) =
            pinnedDistancePrecisionProfile A x b -
              3 * (θ : ℝ) * (b : ℝ) →
          (fibreConditionalComplexityNat A x v b a : ℝ) ≤
            6 * (θ : ℝ) * (b : ℝ) +
              fibreParameterComplexity A θ η +
              D * Real.logb 2 ((b : ℝ) + 2) + D := by
  obtain ⟨D, hD, NT, hNT, hTeal⟩ :=
    stullProjection_fibreTeal_of_competitors A x θ hθ
  obtain ⟨NC, hNC, hCompetitor⟩ :=
    stullDirection_colored_competitor_condition A x C θ hθ
  obtain ⟨NB, hNB, hBudget⟩ :=
    stullDirection_cap_budget_uniform A x θ hθ
  refine ⟨D, hD, max NT (max NC NB),
    hNT.trans (Nat.le_max_left _ _), ?_⟩
  intro η t a b v hb ha hab hWidth hv hRandom hη hT hTarget
  have hbT : NT ≤ b :=
    (Nat.le_max_left NT (max NC NB)).trans hb
  have hbC : NC ≤ b :=
    (Nat.le_max_left NC NB).trans
      ((Nat.le_max_right NT (max NC NB)).trans hb)
  have hbB : NB ≤ b :=
    (Nat.le_max_right NC NB).trans
      ((Nat.le_max_right NT (max NC NB)).trans hb)
  have hCapAt := hBudget η hη b hbB
  have hCompetitorAt :=
    hCompetitor t b a v η hbC ha hab hWidth hv hRandom hη
      (Or.inr ⟨hT, hTarget⟩)
  exact hTeal η hη a b ha hbT hT hTarget
    v hv hCapAt hCompetitorAt


/-- A yellow interval bounds its target cap by the right endpoint
profile with the prescribed theta margin.
Stull, Theorem 13, Section 3.4, yellow cap target. -/
theorem stullDirectionalYellowCap_le_profile
    (F : ℕ → ℝ) (a r : ℕ) (η θ : ℝ)
    (hYellow : PinnedDistanceYellowInterval F a r)
    (hTarget : η * (r : ℝ) =
      F a + ((r : ℝ) - (a : ℝ)) - 3 * θ * (r : ℝ)) :
    η * (r : ℝ) ≤ F r - 3 * θ * (r : ℝ) := by
  have hGrowth := hYellow.2 r hYellow.1 le_rfl
  linarith

/-- The teal target is exactly the right endpoint profile with
the prescribed theta margin.
Stull, Theorem 13, Section 3.4, teal cap target. -/
theorem stullDirectionalTealCap_eq_profile
    (F : ℕ → ℝ) (r : ℕ) (η θ : ℝ)
    (hTarget : η * (r : ℝ) =
      F r - 3 * θ * (r : ℝ)) :
    η * (r : ℝ) = F r - 3 * θ * (r : ℝ) :=
  hTarget

/-- A nonpositive cap target at positive precision has a
nonpositive cap rate.
Stull, Theorem 13, Section 3.4, cap truncation. -/
theorem stullDirectional_nonpositive_cap
    (η : ℝ) (r : ℕ) (hr : 0 < r)
    (hη : η * (r : ℝ) ≤ 0) :
    η ≤ 0 := by
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact not_lt.mp fun h => absurd hη (not_le.mpr (mul_pos h hr'))

end

end Kolmogorov.PointToSet
