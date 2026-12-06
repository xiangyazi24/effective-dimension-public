/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceHalf
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Projections.LineSupported
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Precision intervals and pinned-distance information

The precision profile is the oracle-relative Euclidean complexity of
the second point. Its integer-scale yellow and teal intervals are
the restrictions of the intervals in Stull, Section 4.1, pp. 22–27.
These integer conditions are not a replacement for the continuous
piecewise-linear profile used to construct the good partition.

The local rate inequality is one of the inputs to the yellow-interval
argument of Stull, Lemma 23, pp. 23–25. Circle geometry supplies the
quadratic projection relation used in Lemmas 23–24.

The eventual-error form of the last theorem is the arithmetic
information implication in the proof of Stull, Theorem 22,
pp. 30–31. It keeps an o(r) error separate from O(log r).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace

noncomputable section

/-- The lower-dimensional precision profile on integer scales
used in Stull, Section 4, pp. 22–30. -/
noncomputable def pinnedDistancePrecisionProfile
    (A : Set ℕ) (y : PlanePoint) (r : ℕ) : ℝ :=
  (precisionComplexityNat (euclideanPresentation 2)
    A y (dyadicRadius r) : ℝ)

/-- The precision profile is nondecreasing.
Stull, Section 4, p. 22, and the monotonicity of precision
complexity from Lutz–Stull (2020), Lemma 2.6. -/
theorem pinnedDistancePrecisionProfile_monotone
    (A : Set ℕ) (y : PlanePoint) :
    Monotone (pinnedDistancePrecisionProfile A y) := by
  intro a b hab
  have h := euclideanPrecisionComplexityNat_scale_monotone
    2 A y a b hab
  simpa only [pinnedDistancePrecisionProfile, Nat.cast_le] using h

/-- A yellow interval has at least one bit of profile growth
per unit of precision, measured from its left endpoint.
This is the integer-restricted color of Stull, Section 4.1,
p. 23. -/
def PinnedDistanceYellowInterval
    (f : ℕ → ℝ) (a b : ℕ) : Prop :=
  a ≤ b ∧
    ∀ s : ℕ, a ≤ s → s ≤ b →
      (s : ℝ) - (a : ℝ) ≤ f s - f a

/-- A teal interval has at most one bit of profile growth
per unit of precision, measured backward from its right
endpoint. Stull, Section 4.1, p. 23. -/
def PinnedDistanceTealInterval
    (f : ℕ → ℝ) (a b : ℕ) : Prop :=
  a ≤ b ∧
    ∀ s : ℕ, a ≤ s → s ≤ b →
      f b - f s ≤ (b : ℝ) - (s : ℝ)

/-- Every interval between consecutive integer precisions is
yellow or teal. This is the discrete first step in the interval
construction of Stull, Lemma 27, pp. 29–30. It does not assert
the multiplicative separation of a good partition. -/
theorem pinnedDistanceUnitInterval_colored
    (f : ℕ → ℝ) (a : ℕ) :
    PinnedDistanceYellowInterval f a (a + 1) ∨
      PinnedDistanceTealInterval f a (a + 1) := by
  have hstep :
      (((a + 1 : ℕ) : ℝ) - (a : ℝ)) = 1 := by
    push_cast
    ring
  by_cases h : (1 : ℝ) ≤ f (a + 1) - f a
  · left
    refine ⟨Nat.le_succ a, ?_⟩
    intro s has hsb
    have hs : s = a ∨ s = a + 1 := by omega
    rcases hs with rfl | rfl
    · simp
    · rw [hstep]
      exact h
  · right
    refine ⟨Nat.le_succ a, ?_⟩
    intro s has hsb
    have hs : s = a ∨ s = a + 1 := by omega
    rcases hs with rfl | rfl
    · rw [hstep]
      exact le_of_lt (lt_of_not_ge h)
    · simp

/-- The direction-information premise in Stull, Lemmas 23
and 24, pp. 23 and 25. For every s at most r-t, the
mixed-precision conditional complexity of the opposite
radial direction is at least s-epsilon*r/2.
The base oracle is fixed before s,t,r. -/
def PinnedDistanceIntervalDirectionInformation
    (A : Set ℕ) (x y : PlanePoint)
    (t r : ℕ) (ε : ℚ) : Prop :=
  ∀ s : ℕ, s ≤ r - t →
    (s : ℝ) - ((ε : ℝ) * (r : ℝ)) / 2 ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        A (pinnedOppositeRadialDirection x y) y s r : ℝ)

/-- The incremental self-information premise of Stull,
Lemma 23(ii), p. 24: every intermediate s between t and r
has at least s-t-epsilon*r conditional bits. -/
def PinnedDistanceYellowInformation
    (A : Set ℕ) (y : PlanePoint)
    (t r : ℕ) (ε : ℚ) : Prop :=
  ∀ s : ℕ, t ≤ s → s ≤ r →
    (s : ℝ) - (t : ℝ) -
        (ε : ℝ) * (r : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        A y y s t : ℝ)

/-- The incremental self-information premise of Stull,
Lemma 24(ii), p. 25: the complexity of y at precision r,
conditional on precision s, is at most r-s+epsilon*r. -/
def PinnedDistanceTealInformation
    (A : Set ℕ) (y : PlanePoint)
    (t r : ℕ) (ε : ℚ) : Prop :=
  ∀ s : ℕ, t ≤ s → s ≤ r →
    (conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A y y r s : ℝ) ≤
        (r : ℝ) - (s : ℝ) +
          (ε : ℝ) * (r : ℝ)

/-- Yellow profile growth yields the lower self-information
required by Stull, Lemma 23(ii), with one additive constant
depending only on the fixed base oracle, not on the point,
endpoints, intermediate scale, or advice. This follows from
the unconditional two-scale chain inequality.
Stull, Lemma 23, pp. 23–25; Lutz–Stull (2020), Lemma 2.6. -/
theorem pinnedDistanceYellow_self_information
    (A : Set ℕ) :
    ∃ C : ℝ, ∀ (y : PlanePoint) (a b : ℕ),
      PinnedDistanceYellowInterval
        (pinnedDistancePrecisionProfile A y) a b →
      ∀ s : ℕ, a ≤ s → s ≤ b →
        (s : ℝ) - (a : ℝ) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide)
            A y y s a : ℝ) + C := by
  obtain ⟨c, hc⟩ :=
    precisionComplexity_le_coarse_add_conditional
      2 (by decide) A
  refine ⟨|c|, ?_⟩
  intro y a b hyellow s has hsb
  have hprofile := hyellow.2 s has hsb
  have hchain := hc y s a
  have hconst : c ≤ |c| := le_abs_self c
  dsimp only [pinnedDistancePrecisionProfile] at hprofile
  linarith only [hprofile, hchain, hconst]

/-- For each fixed positive error epsilon, the additive loss
in the yellow-interval self-information bound is absorbed by
epsilon times the final precision, uniformly over all y and
all integer intervals ending beyond one fixed threshold.
Stull, Lemma 23(ii), p. 24. -/
theorem pinnedDistanceYellow_self_information_eventually
    (A : Set ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (y : PlanePoint) (a b : ℕ),
      R ≤ b →
      PinnedDistanceYellowInterval
        (pinnedDistancePrecisionProfile A y) a b →
      PinnedDistanceYellowInformation A y a b ε := by
  obtain ⟨C, hC⟩ :=
    pinnedDistanceYellow_self_information A
  have hεReal : (0 : ℝ) < (ε : ℝ) := by
    exact_mod_cast hε
  obtain ⟨R, hR⟩ :=
    exists_nat_gt (C / (ε : ℝ))
  refine ⟨R, ?_⟩
  intro y a b hb hyellow s has hsb
  have hrate := hC y a b hyellow s has hsb
  have hbReal : (R : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hb
  have hquot : C / (ε : ℝ) < (b : ℝ) :=
    lt_of_lt_of_le hR hbReal
  have hsmall : C ≤ (ε : ℝ) * (b : ℝ) :=
    by rw [mul_comm]; exact ((div_lt_iff₀ hεReal).mp hquot).le
  linarith only [hrate, hsmall]

/-- A teal interval directly bounds the profile increment from
any intermediate scale to its right endpoint.
This is the defining algebraic inequality of Stull,
Lemma 24(ii)'s teal regime, p. 25; the additional
conditional-complexity comparison is separate. -/
theorem pinnedDistanceTeal_profile_increment
    (A : Set ℕ) (y : PlanePoint) (a b s : ℕ)
    (h : PinnedDistanceTealInterval
      (pinnedDistancePrecisionProfile A y) a b)
    (has : a ≤ s) (hsb : s ≤ b) :
    (pinnedDistancePrecisionProfile A y b -
      pinnedDistancePrecisionProfile A y s) ≤
      (b : ℝ) - (s : ℝ) :=
  h.2 s has hsb

/-- An exact equal-radius chord satisfies the perpendicular
bisector identity and the elementary separation bound.
These are the geometric inputs in Stull, Lemmas 23 and 24,
pp. 23–26, by Observation 34. -/
theorem pinnedDistanceInterval_chord
    (x y w : PlanePoint)
    (h : dist x y = dist x w) :
    ⟪y - w, x - (1 / 2 : ℝ) • (y + w)⟫_ℝ = 0 ∧
      dist y w ≤ 2 * dist x y :=
  pinnedDistance_equidistant_chord x y w h

/-- If the information of y relative to the pin is bounded by
the information in the distance, half the base complexity of y,
and an arbitrary sublinear precision error, D2 implies the
eventual conclusion of Stull, Theorem 22, pp. 30–31.
This is the asymptotic version of the numerical information
implication and does not assume a uniform logarithmic error.
The base oracle and the pin are fixed before the precision. -/
theorem PinnedDistanceTheorem22Conclusion.of_sublinear_information_bound
    (A : Set ℕ) (x y : PlanePoint) (C : ℕ)
    (hD2 : PinnedDistanceD2 A x y C)
    (hInfo :
      ∀ ζ : ℝ, 0 < ζ →
        ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x))
            y (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (oracleJoin A (pointOracle x))
            (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) +
          (precisionComplexityNat (euclideanPresentation 2)
            A y (dyadicRadius r) : ℝ) / 2 +
          ζ * (r : ℝ)) :
    PinnedDistanceTheorem22Conclusion A x y := by
  intro ε hε
  have hεReal : (0 : ℝ) < (ε : ℝ) := by
    exact_mod_cast hε
  have hhalf : (0 : ℝ) < (ε : ℝ) / 2 := by
    positivity
  obtain ⟨RInfo, hInfoR⟩ := hInfo ((ε : ℝ) / 2) hhalf
  have _hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  obtain ⟨RLog, hLog⟩ :=
    eventually_logarithmic_precision_bound
      (C : ℝ) ((ε : ℝ) / 2) hhalf
  refine ⟨max RInfo (max RLog 1), ?_⟩
  intro r hr
  have hrInfo : RInfo ≤ r := by omega
  have hrLog : RLog ≤ r := by omega
  have hrPos : 0 < r := by omega
  have hRetain := PinnedDistanceD2.log_bound hD2 r hrPos
  have hSmall := hLog r hrLog
  have hBound := hInfoR r hrInfo
  change
    (precisionComplexityNat (euclideanPresentation 2)
      A y (dyadicRadius r) : ℝ) / 2 -
      (ε : ℝ) * (r : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 1)
      (oracleJoin A (pointOracle x))
      (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)
  linarith only [hRetain, hSmall, hBound]

/-- Two independent upper estimates with the same precision
remainder imply their half-information average. This is the
elementary minimum step in Stull, Theorem 22, Eq. (32),
pp. 30–31. -/
theorem pinnedDistance_partition_half_arithmetic
    (X K B err : ℝ)
    (hfirst : X ≤ B + err)
    (hsecond : X ≤ K - B + err) :
    X ≤ K / 2 + err := by
  linarith only [hfirst, hsecond]

end

end Kolmogorov.PointToSet
