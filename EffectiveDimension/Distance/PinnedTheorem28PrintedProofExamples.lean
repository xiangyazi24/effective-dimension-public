/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Projections.NormalRecovery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three inferences in the printed proof of Stull, Theorem 28

Kernel-checked examples showing that three steps of the printed proof
(Stull, arXiv:2207.12501v2, pp. 34--36) do not follow as written: the
cap choice eta = 0 meets the printed upper bound but not the later gain,
a fixed-sign quarter-turn fails the chord estimate, and the arithmetic
before equation (47) gives a different constant. They concern the
printed inferences, not Theorem 28 itself; the repairs are used in
Distance/PinnedTheorem28*.lean.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- For d=3/2 and ε=1/100, the printed pre-Case-1 upper restriction admits
η=0. Under that very cap advice the base-A fine-minus-coarse complexity
difference is eventually strictly smaller than the linear lower estimate
used after (52), for every fixed logarithmic error coefficient.
This refutes the inference from the printed cap restriction, not the
certificate that also imposes a lower bound on ηr. -/
theorem pinned_zeroCap_printedGain_counterexample
    (A : Set ℕ) (y : PlanePoint) :
    (∀ r : ℕ, (0 : ℝ) ≤ (((3 / 2 : ℝ) + 1) / 2 - 4 * (1 / 100)) * r) ∧
    ∀ D : ℝ, 0 ≤ D → ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → t ≤ r →
      let σ := advisedCapAdvice 2 (by decide) A y 0 r
      (advisedPrecisionComplexityNat 2 A y r σ : ℝ) -
        (advisedPrecisionComplexityNat 2 A y t σ : ℝ) <
          (23 / 50 : ℝ) * r - pinned28Log D r := by
  constructor
  · intro r
    norm_num
  intro D hD
  obtain ⟨C, hC, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨N, hN⟩ := pinnedLemma31LogAbsorption_proved
    (C + D) (C + D) (23 / 100) (add_nonneg hC hD) (add_nonneg hC hD) (by norm_num)
  refine ⟨max 1 N, ?_⟩
  intro r t hr _
  let σ := advisedCapAdvice 2 (by decide) A y 0 r
  have hcoarse : 0 ≤ (advisedPrecisionComplexityNat 2 A y t σ : ℝ) := by positivity
  have hnat : 0 ≤ (precisionComplexityNat (euclideanPresentation 2) A y
      (dyadicRadius r) : ℝ) := by positivity
  have hprofile' := (hprofile 0 (by norm_num) r).2 r (le_refl r)
  rw [zero_mul, min_eq_left hnat, sub_zero] at hprofile'
  have hfine : (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
      C * Real.logb 2 ((r : ℝ) + 2) + C := (abs_le.mp hprofile').2
  have ha := hN r (le_trans (le_max_right 1 N) hr)
  rw [add_mul] at ha
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_left 1 N) hr)
  dsimp only [pinned28Log]
  linarith only [hcoarse, hfine, ha, hr1]

end

open scoped ENNReal

noncomputable section

private def pair (a b : ℝ) : PlanePoint := WithLp.toLp 2 ![a, b]

private def direction (x y : PlanePoint) : PlanePoint := ‖y - x‖⁻¹ • (y - x)

private def turn (u : PlanePoint) : PlanePoint := pair (-u 1) (u 0)

private theorem pair_dist_sq (a b c d : ℝ) :
    dist (pair a b) (pair c d) ^ 2 = (a-c)^2 + (b-d)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, pair, Real.dist_eq]

/-- Equal-radius rational points at chord length 10/13 refute the
printed distance estimate with the fixed positive quarter-turn.
The normalized direction is oriented as e'=(y-z)/‖y-z‖. -/
theorem pinned_constantSignQuarterTurn_chord_counterexample :
    ∃ x y z : PlanePoint,
      dist x y = 1 ∧ dist x z = 1 ∧ 0 < dist y z ∧ dist y z < 1 ∧
      dist y z / dist x y <
        dist (pinnedRadialDirection z y) (planarRotation (pinnedRadialDirection x y)) := by
  let x := pair 0 0
  let y := pair 1 0
  let z := pair (119/169) (120/169)
  have hxySq : dist x y ^ 2 = 1 := by
    dsimp [x,y]
    rw [pair_dist_sq]
    norm_num
  have hxzSq : dist x z ^ 2 = 1 := by
    dsimp [x,z]
    rw [pair_dist_sq]
    norm_num
  have hyzSq : dist y z ^ 2 = (10/13 : ℝ)^2 := by
    dsimp [y,z]
    rw [pair_dist_sq]
    norm_num
  have hxy : dist x y = 1 := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hxz : dist x z = 1 := by nlinarith [dist_nonneg (x := x) (y := z)]
  have hyz : dist y z = 10/13 := by nlinarith [dist_nonneg (x := y) (y := z)]
  have huv : direction z y = pair (5/13) (-12/13) := by
    unfold direction
    rw [← dist_eq_norm, hyz]
    ext i
    fin_cases i <;> norm_num [y,z,pair]
  have hturn : turn (direction x y) = pair 0 1 := by
    unfold turn direction
    rw [← dist_eq_norm, dist_comm y x, hxy]
    congr 1 <;> norm_num [x,y,pair]
  have hwrongSq : dist (direction z y) (turn (direction x y)) ^ 2 = 50/13 := by
    rw [huv, hturn, pair_dist_sq]
    norm_num
  refine ⟨x,y,z,hxy,hxz,by rw [hyz]; norm_num,by rw [hyz]; norm_num,?_⟩
  change dist y z / dist x y < dist (direction z y) (turn (direction x y))
  rw [hxy, hyz, div_one]
  nlinarith [dist_nonneg (x := direction z y) (y := turn (direction x y))]

end

/-- The algebraic equality printed in (47) drops one extra εr. -/
theorem pinned_equation47_arithmetic (d ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    ((d + 1) / 2 - 4 * ε) * r < d * r - (d - 1) * r / 2 - 3 * ε * r := by
  have h := mul_pos hε hr
  nlinarith only [h]

end Kolmogorov.PointToSet
