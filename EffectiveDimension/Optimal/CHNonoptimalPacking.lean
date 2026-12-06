/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetNonoptimal
import EffectiveDimension.Projections.OptimalPackingOracle
import EffectiveDimension.Projections.ProjectionPrecisionLimits
import EffectiveDimension.Euclidean.AlmostEveryFullDimension

/-!
# Stull's constructed set has packing dimension one and no optimal packing oracle

The splice of Stull's construction at the stage of an oracle `A` is random
relative to `A` on every fresh interval before a copied block. Hence the point
indexed by `A` has upper dimension one at `A`, so the constructed set has
packing dimension one. Adjoining to the stage oracle the point oracle of the
stage's own point makes every earlier or current point have both dimensions
zero, while later points lose a linear amount of complexity infinitely often.
This excludes optimal packing oracles as well as optimal Hausdorff oracles.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 20 and the proof of Theorem 41, in the form with a single construction.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem stullPacking_error_tendsto (a : ℕ → ℕ)
    (ha : Tendsto a atTop atTop) (C : ℝ) :
    Tendsto (fun n : ℕ =>
      (C * Real.logb 2 ((a n : ℝ) + 2) + C) / (a n : ℝ)) atTop (𝓝 0) := by
  have h := ((stullCopiedBlock_logarithm_tendsto_zero.const_mul C).add
    (tendsto_const_div_atTop_nhds_zero_nat C)).comp ha
  convert h using 1
  · funext n
    simp only [Function.comp_apply]
    ring
  · simp

/-- The point of the construction at the stage of `A` has upper dimension
one relative to `A`. -/
theorem stullConstructionPoint_upperDimension_eq_one {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    (staticPointDimensions (euclideanPresentation 1) A
      (stullConstructionPoint s O A)).2 = 1 := by
  apply le_antisymm
  · simpa using euclidean_upper_relative_dimension_le_ambient 1 A
      (stullConstructionPoint s O A)
  · obtain ⟨C, _, hLower⟩ := stullSplicedPoint_precision_lower_bounds hs hsone O
      (stullConstructionSource O) A A (stullConstructionSource_random_current O A)
      (stullConstructionStream_canonical hs hsone O A)
    have h := upperDimension_of_precisionDyadic_frequently_ge
      (euclideanPresentation 1) A (stullConstructionPoint s O A) 1 ?_
    · simpa using h
    intro ε hε
    have hP := (tendsto_order.1
      (stullPreviousBlockEnd_ratio_tendsto hs hsone)).2 (ε / 2) (by positivity)
    have hE := (tendsto_order.1 (stullPacking_error_tendsto (stullBlockStart s)
      (stullBlockStart_tendsto_atTop hs hsone) C)).2 (ε / 2) (by positivity)
    have hev : ∀ᶠ n : ℕ in atTop, (1 - ε) * (stullBlockStart s n : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A
          (stullConstructionPoint s O A)
          (dyadicRadius (stullBlockStart s n)) : ℝ) := by
      filter_upwards [hP, hE] with n hPn hEn
      have hrone : 1 ≤ stullBlockStart s n := stullBlockStart_pos hs hsone n
      have haPos : (0 : ℝ) < (stullBlockStart s n : ℝ) := by exact_mod_cast hrone
      have h1 : (stullBlockStart s n : ℝ) - (stullPreviousBlockEnd s n : ℝ) -
          C * Real.logb 2 ((stullBlockStart s n : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) A
            (stullConstructionPoint s O A)
            (dyadicRadius (stullBlockStart s n)) : ℝ) := by
        simpa only [stullConstructionPoint, stullConstructionReal,
          stullConstructionStream] using
          (hLower n (stullBlockStart s n) hrone).1
            (stullPreviousBlockEnd_le_start hs hsone n) le_rfl
      have hP' := ((div_lt_iff₀ haPos).1 hPn).le
      have hE' := ((div_lt_iff₀ haPos).1 hEn).le
      nlinarith only [h1, hP', hE']
    exact Tendsto.frequently (stullBlockStart_tendsto_atTop hs hsone) hev.frequently

/-- Stull's constructed set has packing dimension one. -/
theorem stullSet_packingDimension {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) :
    metricPackingDimension (stullSet s O stullRelativeChoices) = 1 := by
  apply le_antisymm
  · refine (packingLeSupPointDimension realPresentation _ ∅).trans
      (iSup₂_le fun x hx => ?_)
    rw [stullSet_eq_range] at hx
    obtain ⟨B, rfl⟩ := hx
    rw [stullConstructionReal_dimensions]
    simpa using euclidean_upper_relative_dimension_le_ambient 1 ∅
      (stullConstructionPoint s O B)
  · obtain ⟨A, hA⟩ := packingAchievingOracle realPresentation
      (stullSet s O stullRelativeChoices)
    have h1 := stullConstructionPoint_upperDimension_eq_one hs hsone O A
    calc (1 : ℝ≥0∞) =
          (staticPointDimensions realPresentation A (stullConstructionReal s O A)).2 := by
            rw [stullConstructionReal_dimensions, h1]
      _ ≤ ⨆ x ∈ stullSet s O stullRelativeChoices,
          (staticPointDimensions realPresentation A x).2 :=
        le_iSup_of_le (stullConstructionReal s O A) (le_iSup_of_le
          (f := fun _ : stullConstructionReal s O A ∈
            stullSet s O stullRelativeChoices =>
              (staticPointDimensions realPresentation A (stullConstructionReal s O A)).2)
          ⟨A, rfl⟩ le_rfl)
      _ ≤ _ := hA

/-- A point constructed after the stage of `A` does not retain its
`A`-complexity against any oracle computing the stage's auxiliary oracle. -/
theorem stullConstructionPoint_retention_fails_later {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) (A T B' : Set ℕ) (hAT : O.r A T)
    (hB' : charOracle (stullConstructionAuxiliaryOracle s O A) ≤ᵀ charOracle B')
    (ε : ℝ) (hε : 0 < ε) (h2 : 2 * ε < 1 - s) :
    ¬ ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat realPresentation A (stullConstructionReal s O T)
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat realPresentation (oracleJoin A B')
        (stullConstructionReal s O T) (dyadicRadius r) : ℝ) + ε * (r : ℝ) := by
  intro hret
  have hfrequent := stullConstructionPoint_precisionLoss_later hs hsone O A T hAT
    (2 * ε) h2
  obtain ⟨cA, hA⟩ := precisionComplexityNat_real_euclideanOne_equiv A
  obtain ⟨cJ, hJ⟩ := precisionComplexityNat_real_euclideanOne_equiv (oracleJoin A B')
  have hAU : charOracle (oracleJoin A (stullConstructionAuxiliaryOracle s O A)) ≤ᵀ
      charOracle (oracleJoin A B') :=
    oracle_joins_least A _ _ (oracle_joins A B') (hB'.trans (oracle_joins_right A B'))
  obtain ⟨c, hc⟩ := packingRet_precision_bound (euclideanPresentation 1) hAU
  obtain ⟨N, hN⟩ := exists_nat_gt (((cA : ℝ) + (cJ : ℝ) + (c : ℝ)) / ε)
  have hEuclid : ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 1) A
        (stullConstructionPoint s O T) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
        (stullConstructionPoint s O T) (dyadicRadius r) : ℝ) + 2 * ε * (r : ℝ) := by
    filter_upwards [hret, eventually_ge_atTop N] with r hr hNr
    have hNrReal : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hNr
    have hconst : (cA : ℝ) + (cJ : ℝ) + (c : ℝ) ≤ ε * (r : ℝ) := by
      have hproduct : (cA : ℝ) + (cJ : ℝ) + (c : ℝ) < (N : ℝ) * ε :=
        (div_lt_iff₀ hε).mp hN
      nlinarith only [hproduct, hNrReal, hε]
    have hAcast : (precisionComplexityNat (euclideanPresentation 1) A
        (stullConstructionPoint s O T) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat realPresentation A (stullConstructionReal s O T)
          (dyadicRadius r) : ℝ) + (cA : ℝ) := by
      exact_mod_cast (hA (stullConstructionReal s O T) r).2
    have hJcast : (precisionComplexityNat realPresentation (oracleJoin A B')
        (stullConstructionReal s O T) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A B')
          (stullConstructionPoint s O T) (dyadicRadius r) : ℝ) + (cJ : ℝ) := by
      exact_mod_cast (hJ (stullConstructionReal s O T) r).1
    have hccast : (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A B')
        (stullConstructionPoint s O T) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
          (stullConstructionPoint s O T) (dyadicRadius r) : ℝ) + (c : ℝ) := by
      exact_mod_cast hc (stullConstructionPoint s O T) (dyadicRadius r)
        (dyadicRadius_pos r)
    nlinarith only [hr, hAcast, hJcast, hccast, hconst]
  obtain ⟨r, hloss, hupper⟩ := (hfrequent.and_eventually hEuclid).exists
  exact (not_lt_of_ge hupper) hloss

/-- No oracle is an optimal packing oracle for Stull's constructed set. -/
theorem stullSet_not_optimalPackingOracle {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    ¬ OptimalPackingOracle realPresentation
      (stullSet s O stullRelativeChoices) A := by
  intro hOpt
  obtain ⟨ε, hε, hε1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2 * ε < 1 - s :=
    ⟨(1 - s) / 4, by linarith, by linarith, by linarith⟩
  obtain ⟨U, hU⟩ : ∃ U : Set ℕ, U = stullConstructionAuxiliaryOracle s O A := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Set ℕ,
      B' = oracleJoin U (pointOracle (stullConstructionPoint s O A)) := ⟨_, rfl⟩
  have hUB : charOracle (stullConstructionAuxiliaryOracle s O A) ≤ᵀ charOracle B' := by
    rw [hB', hU]
    exact oracle_joins _ _
  have hzB : charOracle (pointOracle (stullConstructionPoint s O A)) ≤ᵀ charOracle B' := by
    rw [hB']
    exact oracle_joins_right _ _
  obtain ⟨x, ⟨hx, hret⟩, hdim⟩ := hOpt.2 B' ε hε
  rw [stullSet_eq_range] at hx
  obtain ⟨T, rfl⟩ := hx
  rw [stullSet_packingDimension hs hsone O] at hdim
  have key : charOracle (pointOracle (stullConstructionPoint s O T)) ≤ᵀ
      charOracle (oracleJoin A B') → False := by
    intro hT
    have hzero := (stullPointOracle_pointDimensions_zero _ _ hT).2
    rw [stullConstructionReal_dimensions, hzero, zero_add] at hdim
    have hlt : ENNReal.ofReal ε < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hε1
    exact not_le_of_gt hlt hdim
  let _ : IsWellOrder (Set ℕ) O.r := O.isWellOrder
  let _ : LinearOrder (Set ℕ) := IsWellOrder.linearOrder O.r
  rcases lt_trichotomy T A with hTA | hTA | hAT
  · exact key ((stullConstructionAuxiliaryOracle_computes_priorPoint s O A T hTA).trans
      (hUB.trans (oracle_joins_right A B')))
  · have heq : T = A := hTA
    subst heq
    exact key (hzB.trans (oracle_joins_right T B'))
  · exact stullConstructionPoint_retention_fails_later hs hsone O A T B' hAT hUB ε hε
      h2 hret

end Kolmogorov.PointToSet
