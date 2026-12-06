/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DaviesStages
import EffectiveDimension.Optimal.DilutionDimensions
import EffectiveDimension.Distance.PinnedTheorem28Limit

/-!
# Hausdorff dimension of the Davies-type set

The stage points have Hausdorff dimension exactly one: the upper bound comes
from the free even blocks, where the second coordinate is a short dyadic
rational; the lower bound from the first coordinates, which are random
relative to an optimal oracle.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Theorem 29 and Lemma 31.
-/

open Filter

namespace Kolmogorov.PointToSet

/-- A reciprocal dyadic power is a dyadic radius. -/
theorem davies_one_div_pow (k : ℕ) : (1 : ℝ) / 2 ^ k = dyadicRadius k := by
  simp [dyadicRadius, inv_pow]

/-- Each stage point has lower dimension at most one relative to the empty
oracle. -/
theorem daviesPoint_dimension_le_one (O : CountablePredecessorOrder DaviesIndex)
    (α : DaviesIndex) :
    (staticPointDimensions (euclideanPresentation 2) ∅ (daviesPoint O α)).1 ≤
      ENNReal.ofReal 1 := by
  have hx := daviesX_spec α
  obtain ⟨C, hC0, hC⟩ := daviesPlane_precision_le ∅ (daviesX α) (daviesSecond O α)
    ⟨by linarith [hx.1], hx.2.1.le⟩
  apply ennreal_le_ofReal_of_forall_add zero_le_one
  intro ε hε
  apply lowerDimension_le_of_precisionDyadic_frequently_le
  rw [Filter.frequently_atTop]
  have e1 : ∀ᶠ n in atTop, (daviesA n : ℝ) / daviesB n < ε / 2 :=
    daviesA_div_daviesB_tendsto.eventually (Iio_mem_nhds (by linarith))
  have e2 := daviesB_log_eventually C (ε / 2) (by linarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (e1.and e2)
  intro M
  set n := 2 * (M + N0) with hn
  have hnM : M ≤ n := by omega
  have hnN : N0 ≤ n := by omega
  have hbM : M ≤ daviesB n :=
    hnM.trans ((daviesA_ge_self n).trans (daviesA_lt_daviesB n).le)
  refine ⟨daviesB n, hbM, ?_⟩
  obtain ⟨h1, h2⟩ := hN0 n hnN
  have hnone : daviesDirections O α n = none :=
    daviesDirections_even O α n (by omega)
  obtain ⟨N, hN1, hN2⟩ := daviesZ_free_block (x := daviesX α) hnone
  have hbpos : (0 : ℝ) < daviesB n := by
    have h := daviesA_lt_daviesB n
    have h' := daviesA_ge_four n
    exact_mod_cast (by omega : 0 < daviesB n)
  have hab : (daviesA n : ℝ) ≤ ε / 2 * daviesB n := by
    have := (div_lt_iff₀ hbpos).1 h1
    linarith
  have hK := hC (N : ℤ) (daviesA n) (daviesB n) (daviesA_lt_daviesB n).le
    (by
      have : (0 : ℤ) ≤ N := Int.natCast_nonneg N
      have : (0 : ℤ) ≤ 2 ^ daviesA n := by positivity
      omega)
    (by
      have h3 : (N : ℤ) ≤ 2 ^ daviesA n := by exact_mod_cast hN1
      have h4 : (2 : ℤ) ^ daviesA n ≤ 2 ^ (daviesA n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega)
    (by
      rw [← davies_one_div_pow]
      simpa [daviesSecond] using hN2)
  refine hK.trans ?_
  linarith

/-- The Hausdorff dimension of the stage set is at most one. -/
theorem daviesSet_dimH_le_one (O : CountablePredecessorOrder DaviesIndex) :
    dimH (daviesSet O) ≤ 1 := by
  refine (hausdorffLeSupPointDimension (euclideanPresentation 2) (daviesSet O) ∅).trans ?_
  refine iSup₂_le ?_
  rintro _ ⟨α, rfl⟩
  simpa using daviesPoint_dimension_le_one O α

private theorem davies_unit_first : ‖kakeyaPlanePoint 1 0‖ = 1 := by
  have h := kakeyaPlanePoint_norm_sq 1 0
  nlinarith only [h, norm_nonneg (kakeyaPlanePoint 1 0)]

/-- The first coordinates of the stage points are a projection of the stage
set. -/
theorem daviesX_range_subset_projection (O : CountablePredecessorOrder DaviesIndex) :
    Set.range daviesX ⊆ projectionImage (kakeyaPlanePoint 1 0) (daviesSet O) := by
  rintro _ ⟨α, rfl⟩
  refine ⟨daviesPoint O α, ⟨α, rfl⟩, ?_⟩
  simp [projectionScalar, daviesPoint, inner_kakeyaPlanePoint]

/-- The Hausdorff dimension of the stage set is at least one. -/
theorem one_le_dimH_daviesSet (O : CountablePredecessorOrder DaviesIndex) :
    1 ≤ dimH (daviesSet O) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle realPresentation (Set.range daviesX)
  let α0 : DaviesIndex := (A, ⟨0, by norm_num, by norm_num⟩)
  have h1 : ENNReal.ofReal 1 ≤ (staticPointDimensions realPresentation A (daviesX α0)).1 := by
    rw [← staticPointDimensions_real_euclideanOne]
    apply pinnedDyadicLowerDimension_of_eventual
    intro ε hε
    obtain ⟨_, _, C, hC0, hC⟩ := daviesX_spec α0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (dilution_logError_eventually C ε hε)
    refine ⟨N, fun r hr => ?_⟩
    have := hC r
    have := hN r hr
    linarith
  have h2 : ENNReal.ofReal 1 ≤ dimH (Set.range daviesX) :=
    h1.trans ((le_iSup₂ (f := fun x (_ : x ∈ Set.range daviesX) =>
      (staticPointDimensions realPresentation A x).1) (daviesX α0) ⟨α0, rfl⟩).trans hA)
  have h3 : dimH (Set.range daviesX) ≤ dimH (daviesSet O) :=
    (dimH_mono (daviesX_range_subset_projection O)).trans
      (projection_dimH_le _ _ davies_unit_first)
  simpa using h2.trans h3

/-- The Hausdorff dimension of the stage set is one. -/
theorem daviesSet_dimH_eq_one (O : CountablePredecessorOrder DaviesIndex) :
    dimH (daviesSet O) = 1 :=
  le_antisymm (daviesSet_dimH_le_one O) (one_le_dimH_daviesSet O)

end Kolmogorov.PointToSet
