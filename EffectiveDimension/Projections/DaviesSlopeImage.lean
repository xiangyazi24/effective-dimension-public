/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DaviesBounds
import EffectiveDimension.Projections.OptimalPackingOracle
import EffectiveDimension.Euclidean.AlmostEveryRealFullDimension
import EffectiveDimension.Optimal.DilutionDimensions

/-!
# Slope images of the Davies-type set

For a stage `β`, the oracle joining the point oracles of `β` and all earlier
stages gives every earlier point dimension zero, while every later stage
copies the slope of `β` into infinitely many blocks, which makes the slope
combination a short dyadic rational at those blocks. Hence the combination
of the two coordinates with slope `β` has Hausdorff dimension zero.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Theorem 29 and Lemma 30.
-/

open Filter
open scoped Computability

namespace Kolmogorov.PointToSet

/-- The slope of a stage. -/
def daviesSlope (β : DaviesIndex) : ℝ := ((β.2 : Set.Icc (-1 : ℝ) 1) : ℝ)

/-- The slope combination of the two coordinates of a stage point. -/
noncomputable def daviesSlopeValue (O : CountablePredecessorOrder DaviesIndex)
    (t : ℝ) (α : DaviesIndex) : ℝ :=
  t * daviesX α + daviesSecond O α

/-- The oracle recording the slope combination of a stage. -/
noncomputable def daviesSlopeComponent (O : CountablePredecessorOrder DaviesIndex)
    (t : ℝ) (α : DaviesIndex) : Set ℕ :=
  pointOracle (euclideanOne (daviesSlopeValue O t α))

/-- The oracle of a stage: the current component joined with all earlier ones. -/
noncomputable def daviesSlopeOracle (O : CountablePredecessorOrder DaviesIndex)
    (β : DaviesIndex) : Set ℕ :=
  oracleJoin (daviesSlopeComponent O (daviesSlope β) β)
    (predecessorOracle O (daviesSlopeComponent O (daviesSlope β)) β)

/-- Stages up to `β` have lower dimension zero relative to the oracle of `β`. -/
theorem daviesSlope_early_dimension (O : CountablePredecessorOrder DaviesIndex)
    (β α : DaviesIndex) (h : α = β ∨ O.r α β) :
    (staticPointDimensions realPresentation (daviesSlopeOracle O β)
      (daviesSlopeValue O (daviesSlope β) α)).1 ≤ 0 := by
  have hred : charOracle (daviesSlopeComponent O (daviesSlope β) α) ≤ᵀ
      charOracle (daviesSlopeOracle O β) := by
    rcases h with rfl | h
    · exact currentPredecessorOracle_computes_current O _ _
    · exact currentPredecessorOracle_computes_prior O _ β α h
  have h1 := packingRet_dim_mono (euclideanPresentation 1) hred
    (euclideanOne (daviesSlopeValue O (daviesSlope β) α))
  have h0 := pointOracle_staticPointDimensions_upper_zero
    (euclideanOne (daviesSlopeValue O (daviesSlope β) α))
  have h2 : (staticPointDimensions (euclideanPresentation 1) (daviesSlopeOracle O β)
      (euclideanOne (daviesSlopeValue O (daviesSlope β) α))).2 ≤ 0 :=
    h1.trans h0.le
  have h3 := real_point_dimension_lower_le_upper (daviesSlopeOracle O β)
    (daviesSlopeValue O (daviesSlope β) α)
  rw [staticPointDimensions_real_euclideanOne] at h2
  exact h3.trans h2

/-- Stages after `β` have lower dimension zero relative to the oracle of `β`. -/
theorem daviesSlope_late_dimension (O : CountablePredecessorOrder DaviesIndex)
    (β α : DaviesIndex) (h : O.r β α) :
    (staticPointDimensions (euclideanPresentation 1) (daviesSlopeOracle O β)
      (euclideanOne (daviesSlopeValue O (daviesSlope β) α))).1 ≤ ENNReal.ofReal 0 := by
  obtain ⟨C, hC0, hC⟩ := daviesPrecision_le_dyadic (daviesSlopeOracle O β)
  have hx := daviesX_spec α
  apply ennreal_le_ofReal_of_forall_add le_rfl
  intro ε hε
  apply lowerDimension_le_of_precisionDyadic_frequently_le
  rw [Filter.frequently_atTop]
  have e1 : ∀ᶠ n in atTop, (daviesA n : ℝ) / daviesB n < ε / 2 :=
    daviesA_div_daviesB_tendsto.eventually (Iio_mem_nhds (by linarith))
  have e2 := daviesB_log_eventually C (ε / 2) (by linarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (e1.and e2)
  intro M
  obtain ⟨n, hn1, hn2, hn3⟩ := daviesDirections_often O α β h (max M N0)
  have hnM : M ≤ n := (le_max_left _ _).trans hn1
  have hnN : N0 ≤ n := (le_max_right _ _).trans hn1
  have hbM : M ≤ daviesB n :=
    hnM.trans ((daviesA_ge_self n).trans (daviesA_lt_daviesB n).le)
  refine ⟨daviesB n, hbM, ?_⟩
  obtain ⟨h1, h2⟩ := hN0 n hnN
  obtain ⟨N, hN1, hN2, hN3⟩ := daviesZ_direction_block (x := daviesX α)
    ⟨hx.1, hx.2.1.le⟩ (daviesDirections_abs_le O α) hn3
  have hK := hC (daviesSlopeValue O (daviesSlope β) α) N (daviesA n) (daviesB n) hN1 hN2
    (by
      rw [← davies_one_div_pow]
      exact hN3)
  have hbpos : (0 : ℝ) < daviesB n := by
    have h := daviesA_lt_daviesB n
    have h' := daviesA_ge_four n
    exact_mod_cast (by omega : 0 < daviesB n)
  have hab : (daviesA n : ℝ) ≤ ε / 2 * daviesB n := by
    have := (div_lt_iff₀ hbpos).1 h1
    linarith
  have hlt : (daviesA n : ℝ) + 2 ≤ (daviesB n : ℝ) + 2 := by
    have := daviesA_lt_daviesB n
    have : (daviesA n : ℝ) ≤ daviesB n := by exact_mod_cast this.le
    linarith
  have hlog : Real.logb 2 ((daviesA n : ℝ) + 2) ≤ Real.logb 2 ((daviesB n : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt
  have hCl : C * Real.logb 2 ((daviesA n : ℝ) + 2) ≤ C * Real.logb 2 ((daviesB n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlog hC0
  refine hK.trans ?_
  linarith

/-- The slope combination of a stage has a Hausdorff-null range. -/
theorem daviesSlope_range_dimH_eq_zero (O : CountablePredecessorOrder DaviesIndex)
    (β : DaviesIndex) :
    dimH (Set.range (daviesSlopeValue O (daviesSlope β))) = 0 := by
  refine le_antisymm ?_ zero_le
  refine (hausdorffLeSupPointDimension realPresentation _ (daviesSlopeOracle O β)).trans ?_
  refine iSup₂_le ?_
  rintro _ ⟨α, rfl⟩
  have : IsWellOrder DaviesIndex O.r := O.isWellOrder
  rcases trichotomous_of O.r α β with h | h | h
  · exact daviesSlope_early_dimension O β α (Or.inr h)
  · exact daviesSlope_early_dimension O β α (Or.inl h)
  · have h1 := daviesSlope_late_dimension O β α h
    rw [staticPointDimensions_real_euclideanOne] at h1
    simpa using h1

end Kolmogorov.PointToSet
