/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceConditionalChain
import EffectiveDimension.Distance.PinnedGoodPartitionDoubling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Kolmogorov.PointToSet

open scoped ENNReal BigOperators

noncomputable section

/-- A local circle-reconstruction budget, including the actual cost of its
finite advice. The observer oracle and the two independent rational
condition centres are those of Stull's three-precision Lemma 12. -/
def PinnedDistanceIntervalReconstruction (A : Set ℕ) (x y : PlanePoint) : Prop :=
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ,
    1 ≤ a → a < b → b ≤ 2 * a → R ≤ b →
    (PinnedDistanceYellowInterval F a b ∨ PinnedDistanceTealInterval F a b) →
    ∃ (σ : BitString) (M : ℕ),
      stullThreePrecisionComplexity B y (dist x y) b b a σ ≤ (M : ENat) ∧
      (M : ℝ) + (oracleComplexity B σ : ℝ) ≤
        (F b - F a) / 2 + δ * (b : ℝ)

/-- Uniformly over scalar condition centres, conditional output
complexity at any output scale at most a fixed scale is bounded.
The bound is chosen before the output and condition scales. -/
theorem pinnedDistance_conditional_bounded_scales
    (B : Set ℕ) (y : PlanePoint) (d : ℝ) (N : ℕ) :
    ∃ D : ℕ, ∀ a r : ℕ, a ≤ N →
      conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        B y (euclideanOne d) a r ≤ D := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le B (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let i := euclideanPointIndex y N
  let w := natBits (euclideanCanonicalIndex 2 i)
  refine ⟨oracleComplexity B w + c, ?_⟩
  intro a r ha
  apply conditionalPrecisionComplexityNat_le_of_approximants
    2 1 (by decide) (by decide) B y (euclideanOne d) a r
  intro j hj
  refine ⟨i, lt_of_lt_of_le (euclideanPointIndex_spec y N)
    (dyadicRadius_antitone ha), ?_⟩
  exact hc w (natBits (euclideanCanonicalIndex 1 j))

/-- The greedy good partition adds the local paid reconstruction bounds
in one fixed fine scalar condition. The profile increments telescope, the
endpoint errors total at most 5δr, and short-scale costs are fixed before
r. No equal conditioning centre at different output scales is assumed. -/
theorem pinnedDistance_conditional_half_of_interval_reconstruction
    (A : Set ℕ) (x y : PlanePoint)
    (hLocal : PinnedDistanceIntervalReconstruction A x y) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        pinnedDistancePrecisionProfile A y r / 2 + ε * (r : ℝ) := by
  intro ε hε
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let δ : ℝ := ε / 20
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R, hR⟩ := hLocal δ hδ
  obtain ⟨c, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((c : ℝ) / δ)
  let L := max R (max 1 L₀)
  obtain ⟨D, hD⟩ := pinnedDistance_conditional_bounded_scales B y (dist x y) L
  obtain ⟨S, hS⟩ := exists_nat_gt ((D : ℝ) / (ε / 2))
  refine ⟨max 1 S, ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := by omega
  let m := pinnedGoodPartitionPieceCount F r hr1
  let a := pinnedGoodPartitionEndpoint F r
  let E := pinnedGoodPartitionEndpointCost F r
  let X := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hFnonneg (n : ℕ) : 0 ≤ F n := by
    dsimp [F, pinnedDistancePrecisionProfile]
    positivity
  have hshort : ∀ n : ℕ, n ≤ L → X n ≤ (D : ℝ) := by
    intro n hn
    dsimp only [X]
    exact_mod_cast (hD n r hn)
  have hinv : ∀ i : ℕ, i ≤ m →
      X (a i) ≤ (D : ℝ) + F (a i) / 2 + (2*δ) * (E i : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 : a 0 = 1 := rfl
      have ha : a 0 ≤ L := by rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hnon : 0 ≤ (2*δ) * (E 0 : ℝ) := by positivity
      linarith only [hshort _ ha, hFnonneg (a 0), hnon]
    | succ i ih =>
      intro hi
      have hil : i < m := by omega
      by_cases hb : L ≤ a (i+1)
      · obtain ⟨hcol, hlt, htwice, hcap⟩ :=
          pinnedGoodPartitionEndpoint_step F r hr1 i hil
        have ha1 : 1 ≤ a i := (pinnedGoodPartitionEndpoint_bounds F r hr1 i).1
        obtain ⟨σ, M, hDec, hPay⟩ :=
          hR (a i) (a (i+1)) ha1 hlt htwice ((le_max_left _ _).trans hb) hcol
        have hstep := hChain y (dist x y) (a i) (a (i+1)) r M σ hcap hDec
        have hstepR : X (a (i+1)) ≤ X (a i) +
            (M : ℝ) + (oracleComplexity B σ : ℝ) + (c : ℝ) := by
          dsimp only [X]
          exact_mod_cast hstep
        have hcoarse := ih (by omega)
        have hbc : L₀ ≤ a (i+1) :=
          (le_trans (le_max_right 1 L₀) (le_max_right R (max 1 L₀))).trans hb
        have hbcR : (L₀ : ℝ) ≤ (a (i+1) : ℝ) := by exact_mod_cast hbc
        have hcharge : (c : ℝ) ≤ δ * (a (i+1) : ℝ) := by
          rw [mul_comm]
          exact ((div_lt_iff₀ hδ).mp (hL₀.trans_le hbcR)).le
        have hs : E (i+1) = E i + a (i+1) := by
          simp [E, a, pinnedGoodPartitionEndpointCost, Finset.sum_range_succ]
        have hsR : (E (i+1) : ℝ) = (E i : ℝ) + (a (i+1) : ℝ) := by exact_mod_cast hs
        rw [hsR, mul_add]
        have htwiceCharge : (2*δ) * (a (i+1) : ℝ) =
            δ * (a (i+1) : ℝ) + δ * (a (i+1) : ℝ) := by ring
        rw [htwiceCharge]
        linarith only [hstepR, hcoarse, hPay, hcharge]
      · have hshort' := hshort (a (i+1)) (by omega)
        have hnon : 0 ≤ (2*δ) * (E (i+1) : ℝ) := by positivity
        linarith only [hshort', hFnonneg (a (i+1)), hnon]
  have hlast : a m = r := pinnedGoodPartitionEndpoint_last F r hr1
  have hsum : E m ≤ 5 * r := pinnedGoodPartitionEndpointCost_le_five F r hr1
  have hsumR : (E m : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast hsum
  have herr : (2 * δ) * (E m : ℝ) ≤ (ε / 2) * (r : ℝ) := by
    calc
      (2 * δ) * (E m : ℝ) ≤ (2 * δ) * (5 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumR (show 0 ≤ 2 * δ by positivity)
      _ = (ε / 2) * (r : ℝ) := by dsimp only [δ]; ring
  have hSR : (S : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_trans (le_max_right 1 S) hr)
  have hεhalf : 0 < ε / 2 := by positivity
  have hconst : (D : ℝ) ≤ (ε / 2) * (r : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hεhalf).mp (hS.trans_le hSR)).le
  have hfinal := hinv m le_rfl
  rw [hlast] at hfinal
  change X r ≤ F r / 2 + ε * (r : ℝ)
  linarith only [hfinal, herr, hconst]

/-- Eventual half-distance information follows from a local paid
reconstruction estimate on the two good-partition interval colours.
This uses C4 from the actual Theorem 28 hypotheses, not strict D2 at
precision one. -/
theorem PinnedDistanceTheorem22Conclusion.of_interval_reconstruction
    {d : ℝ} {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedConditions d A x y)
    (hLocal : PinnedDistanceIntervalReconstruction A x y) :
    PinnedDistanceTheorem22Conclusion A x y :=
  PinnedDistanceTheorem22Conclusion.of_eventual_conditional_half A x y h.1.2.2.2.2
    (pinnedDistance_conditional_half_of_interval_reconstruction A x y hLocal)

end

end Kolmogorov.PointToSet
