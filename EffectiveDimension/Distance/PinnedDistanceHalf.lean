/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedConditionalLimit
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Line.CompetingLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Simple pinned-distance information and circle geometry


The planar conditions for the simple lower distance-complexity bound
are expressed using a fixed base oracle, the pin's point oracle,
and the maximum-over-condition precision semantics.
Equal-radius chord geometry and the point chain rule provide
finite-precision ingredients for Stull's argument.


Stull, "Pinned Distance Sets Using Effective Dimension",
Theorem 22, Section 4, pages 22–31.
-/


namespace Kolmogorov.PointToSet


open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace


noncomputable section


/-- The unit direction from the second point toward the pin,
with the orientation used in Stull, Theorem 22, page 22. -/
def pinnedOppositeRadialDirection (x y : PlanePoint) : PlanePoint :=
  -pinnedRadialDirection x y


/-- The direction in Stull's Theorem 22 equals the normalized
vector from y to x. Stull (2022), Theorem 22, page 22. -/
theorem pinnedOppositeRadialDirection_eq (x y : PlanePoint) :
    pinnedOppositeRadialDirection x y =
      (‖x - y‖)⁻¹ • (x - y) := by
  simp only [pinnedOppositeRadialDirection, pinnedRadialDirection,
    norm_sub_rev]
  rw [← smul_neg, neg_sub]


/-- The direction of a nondegenerate pinned segment has norm one.
Stull (2022), Theorem 22; Observation 34. -/
theorem pinnedOppositeRadialDirection_unit
    (x y : PlanePoint) (hxy : x ≠ y) :
    ‖pinnedOppositeRadialDirection x y‖ = 1 := by
  rw [pinnedOppositeRadialDirection, norm_neg]
  exact pinnedRadialDirection_unit x y hxy


/-- D1 of Stull, Theorem 22, page 22: the base-oracle
precision complexity of y strictly exceeds r minus a fixed
logarithmic error. Positive integer precisions implement the
paper's positive-precision convention. -/
def PinnedDistanceD1 (A : Set ℕ) (y : PlanePoint)
    (C : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r →
    (r : ℝ) - (C : ℝ) * Real.logb 2 (r : ℝ) <
      (precisionComplexityNat (euclideanPresentation 2)
        A y (dyadicRadius r) : ℝ)


/-- D2 of Stull, Theorem 22, page 22: joining the pin's exact
point oracle reduces the base-relative information of y by
less than the same fixed logarithmic allowance. -/
def PinnedDistanceD2 (A : Set ℕ)
    (x y : PlanePoint) (C : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r →
    (precisionComplexityNat (euclideanPresentation 2)
      A y (dyadicRadius r) : ℝ) -
        (C : ℝ) * Real.logb 2 (r : ℝ) <
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x))
        y (dyadicRadius r) : ℝ)


/-- D3 of Stull, Theorem 22, page 22: the direction toward the
pin has r-o(r) conditional bits given y. The two-sided asymptotic
precision condition uses the canonical project definition of
conditional information. -/
def PinnedDistanceD3 (A : Set ℕ)
    (x y : PlanePoint) : Prop :=
  PinnedConditionC5 A (pinnedOppositeRadialDirection x y) y


/-- The exact positive-precision hypotheses of Stull's
Theorem 22, relativized to one fixed base oracle. The
noncoincidence condition makes the theorem's direction unit.
The same C is used in D1 and D2. -/
def PinnedDistanceTheorem22Hypotheses
    (A : Set ℕ) (x y : PlanePoint) (C : ℕ) : Prop :=
  x ≠ y ∧
    PinnedDistanceD1 A y C ∧
    PinnedDistanceD2 A x y C ∧
    PinnedDistanceD3 A x y


/-- Stull's Theorem 22, page 22, in the canonical
one-coordinate Euclidean presentation. For every positive
rational epsilon, the lower bound applies eventually at
every precision. The joined oracle is fixed before r. -/
def PinnedDistanceTheorem22Conclusion
    (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 2)
        A y (dyadicRadius r) : ℝ) / 2 -
          (ε : ℝ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)


/-- D3 implies the lower conditional direction-information
estimate for every positive real error and all sufficiently
large precisions. Stull (2022), Theorem 22, condition D3. -/
theorem PinnedDistanceD3.lower
    {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedDistanceD3 A x y) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (1 - ε) * (r : ℝ) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A
            (pinnedOppositeRadialDirection x y) y r r : ℝ) := by
  exact PinnedConditionC5.lower h


/-- A strict D2 estimate also gives the ordinary non-strict
retention inequality with the logarithm defined at zero
precision. Stull (2022), Theorem 22, condition D2. -/
theorem PinnedDistanceD2.log_bound
    {A : Set ℕ} {x y : PlanePoint} {C : ℕ}
    (h : PinnedDistanceD2 A x y C)
    (r : ℕ) (hr : 0 < r) :
    (precisionComplexityNat (euclideanPresentation 2)
      A y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x))
        y (dyadicRadius r) : ℝ) +
        (C : ℝ) * Real.logb 2 ((r : ℝ) + 2) := by
  have hlog :
      Real.logb 2 (r : ℝ) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by
        have hrReal : (0 : ℝ) < (r : ℝ) := by
          exact_mod_cast hr
        positivity)
    have hrReal : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hrReal]
  have hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hscaled := mul_le_mul_of_nonneg_left hlog hC
  have hbase := h r hr
  linarith only [hbase, hscaled]


/-- Two points lying on the same circle centered at x determine
an orthogonal chord and radius-to-midpoint bisector. Their
separation is at most twice the radius.
Stull (2022), Observation 34, page 42. -/
theorem pinnedDistance_equidistant_chord
    (x y z : PlanePoint)
    (heq : dist x y = dist x z) :
    ⟪y - z, x - (1 / 2 : ℝ) • (y + z)⟫_ℝ = 0 ∧
      dist y z ≤ 2 * dist x y := by
  constructor
  · exact equidistant_chord_midpoint x y z heq
  · calc
      dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = 2 * dist x y := by
        rw [dist_comm y x, ← heq]
        ring


/-- The radius of any nearby rational or real centre differs
from the common circle radius by at most the centre displacement.
Stull (2022), Observation 35, metric form. -/
theorem pinnedDistance_circle_radius_near
    (x y z q : PlanePoint) (r : ℕ)
    (heq : dist x y = dist x z)
    (hnear : dist z q ≤ dyadicRadius r) :
    |dist x y - dist x q| ≤ dyadicRadius r := by
  rw [heq]
  exact (pinnedDistance_reverse_triangle x z q).trans hnear


/-- Every nonnegative rational or real target radius sufficiently
close to a centre's pinned radius is realized on the exact circle
with the same dyadic error.
Stull (2022), Observation 35, page 43. -/
theorem pinnedDistance_exact_circle_center
    (x q : PlanePoint) (d : ℝ) (hd : 0 ≤ d)
    (r : ℕ)
    (hnear : |d - dist x q| < dyadicRadius r) :
    ∃ z : PlanePoint,
      dist x z = d ∧ dist q z < dyadicRadius r := by
  exact pinned_exact_radius_nearby x q d
    (dyadicRadius r) hd hnear


/-- The oracle-relative Euclidean chain rule splits information
in the joint point and its pinned distance into information in
the distance and the conditional information in the point.
The fixed oracle also contains the pin.
Lutz–Lutz (2018), Theorem 3; Stull (2022), Theorem 22. -/
theorem pinnedDistance_joint_chain_upper
    (A : Set ℕ) (x y : PlanePoint) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 3)
        (oracleJoin A (pointOracle x))
        (euclideanAppend y (euclideanOne (dist x y)))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat
        2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x))
        y (euclideanOne (dist x y)) r r : ℝ) +
      18 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ :=
    euclideanPointChain 2 1 (by decide) (by decide)
      (oracleJoin A (pointOracle x))
      y (euclideanOne (dist x y))
  exact ⟨c, fun r => (hc r).1⟩


/-- The final arithmetic step in Stull's proof: if finite-scale
conditional reconstruction bounds the information of y by the
distance plus half its base information, D2 gives the half-distance
lower bound with the displayed logarithmic remainder.
Stull (2022), Theorem 22, page 31. -/
theorem pinnedDistance_half_of_information_bound
    (A : Set ℕ) (x y : PlanePoint) (C : ℕ)
    (hD2 : PinnedDistanceD2 A x y C)
    (D : ℝ) (r : ℕ) (hr : 0 < r)
    (hInfo :
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x))
        y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) +
      (precisionComplexityNat (euclideanPresentation 2)
        A y (dyadicRadius r) : ℝ) / 2 +
      D * Real.logb 2 ((r : ℝ) + 2) + D) :
    (precisionComplexityNat (euclideanPresentation 2)
      A y (dyadicRadius r) : ℝ) / 2 -
      ((C : ℝ) + D) * Real.logb 2 ((r : ℝ) + 2) - D ≤
    (precisionComplexityNat (euclideanPresentation 1)
      (oracleJoin A (pointOracle x))
      (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  have hRetain := PinnedDistanceD2.log_bound hD2 r hr
  linarith only [hRetain, hInfo]


/-- A uniform logarithmic information bound at every sufficiently
large precision implies the eventual half-distance conclusion.
The information bound is the remaining conditional-distance
estimate of Stull's Theorem 22, Lemmas 23–27. -/
theorem PinnedDistanceTheorem22Conclusion.of_information_bound
    (A : Set ℕ) (x y : PlanePoint) (C : ℕ)
    (hD2 : PinnedDistanceD2 A x y C)
    (D : ℝ) (R : ℕ)
    (hInfo :
      ∀ r : ℕ, R ≤ r →
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x))
        y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) +
      (precisionComplexityNat (euclideanPresentation 2)
        A y (dyadicRadius r) : ℝ) / 2 +
      D * Real.logb 2 ((r : ℝ) + 2) + D) :
    PinnedDistanceTheorem22Conclusion A x y := by
  intro ε hε
  have hεReal : (0 : ℝ) < (ε : ℝ) := by
    exact_mod_cast hε
  let M : ℝ := (C : ℝ) + |D| + 1
  have _hM : 0 ≤ M := by
    dsimp [M]
    positivity
  obtain ⟨RLog, hLog⟩ :=
    eventually_logarithmic_precision_bound
      M (ε : ℝ) hεReal
  refine ⟨max R (max RLog 1), ?_⟩
  intro r hr
  have hrR : R ≤ r := by omega
  have hrLog : RLog ≤ r := by omega
  have hrPos : 0 < r := by omega
  have hPrec :=
    pinnedDistance_half_of_information_bound
      A x y C hD2 D r hrPos (hInfo r hrR)
  have hLogNonneg :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    have hrReal : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hrReal]
  have hCoeff : (C : ℝ) + D ≤ M := by
    dsimp [M]
    linarith only [le_abs_self D]
  have hConst : D ≤ M := by
    dsimp [M]
    have hCN : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    linarith only [le_abs_self D, hCN]
  have hError :
      ((C : ℝ) + D) * Real.logb 2 ((r : ℝ) + 2) + D ≤
      M * Real.logb 2 ((r : ℝ) + 2) + M :=
    add_le_add
      (mul_le_mul_of_nonneg_right hCoeff hLogNonneg)
      hConst
  have hSmall := hLog r hrLog
  change
    (precisionComplexityNat (euclideanPresentation 2)
      A y (dyadicRadius r) : ℝ) / 2 -
      (ε : ℝ) * (r : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 1)
      (oracleJoin A (pointOracle x))
      (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)
  linarith only [hPrec, hError, hSmall]


end


end Kolmogorov.PointToSet
