/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28Crossing
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Distance.PinnedDistanceHalf
import EffectiveDimension.Distance.PinnedLemma31Grid

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

noncomputable section

/-- The complexity K^A_u(y) of the plane point y at precision u (radius
2^(-u)), relative to the oracle A, as a real number.
Stull, Theorem 28, p. 36. -/
def pinned28PointK (A : Set ℕ) (y : PlanePoint) (u : ℕ) : ℝ :=
  precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius u)

/-- The complexity K^{A,x}_u(|x - y|) of the distance |x - y|,
relative to the join of the oracle A with the point x, at precision u
(radius 2^(-u)), as a real number.
Stull, Theorem 28, p. 36. -/
def pinned28DistanceK (A : Set ℕ) (x y : PlanePoint) (u : ℕ) : ℝ :=
  precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
    (euclideanOne (dist x y)) (dyadicRadius u)

/-- The conditional complexity K^{A,x}_{r,t}(|x - y| | |x - y|) of the
distance |x - y| at precision r given the same distance at precision t,
relative to the join of A with the point x, as a real number.
Stull, Theorem 28, p. 36. -/
def pinned28DistanceSelf (A : Set ℕ) (x y : PlanePoint) (r t : ℕ) : ℝ :=
  conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
    (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
    (euclideanOne (dist x y)) r t

/-- The conditional complexity K^{A,x}_{r,t}(|x - y| | y) of the
distance |x - y| at precision r given the point y at precision t,
relative to the join of A with the point x, as a real number.
Stull, Theorem 28, p. 36. -/
def pinned28DistanceOnPoint (A : Set ℕ) (x y : PlanePoint) (r t : ℕ) : ℝ :=
  conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
    (oracleJoin A (pointOracle x)) (euclideanOne (dist x y)) y r t

/-- A common logarithmic error envelope. -/
def pinned28Log (c : ℝ) (r : ℕ) : ℝ :=
  c * Real.logb 2 ((r : ℝ) + 2) + c

/-- Planar profile refinement (Stull Lemma 2), in the only forms
used for the maximum crossing in Theorem 28, equation (44). -/
def Pinned28ProfileRows (A : Set ℕ) (y : PlanePoint) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ r u : ℕ, u < r →
    pinned28PointK A y (u + 1) ≤ pinned28PointK A y u + pinned28Log c r ∧
    pinned28PointK A y u ≤ 2 * (u : ℝ) + pinned28Log c r

/-- Distance information at a crossing, after circle search, finite-cap retention
and same-advice symmetry, Theorem 28 proof through equation (52).
This intermediate assertion is not a theorem about the lower dimension. -/
def Pinned28CrossingDistanceBound (d : ℝ) (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → ∀ ε : ℚ, 0 < ε → ε < 1 / 40 → ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ,
    ∀ r t : ℕ, N ≤ r → t + 1 < r →
      (d / 4) * (r : ℝ) - pinned28Log c₀ r ≤ (t : ℝ) →
      pinned28PointK A y t ≤ (d / 2) * (r : ℝ) →
      (d / 2) * (r : ℝ) < pinned28PointK A y (t + 1) →
      (1 / 2 - 8 * (ε : ℝ)) * (r : ℝ) - pinned28Log c r ≤
        pinned28DistanceOnPoint A x y r t

/-- The last two comparisons of Theorem 28, p. 36, before taking dimension. -/
def Pinned28DistanceComparisons (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ r t : ℕ, t < r →
    pinned28DistanceOnPoint A x y r t ≤
      pinned28DistanceSelf A x y r t + pinned28Log c r ∧
    pinned28DistanceK A x y t + pinned28DistanceSelf A x y r t ≤
      pinned28DistanceK A x y r + pinned28Log c r

/-- Conditions C1-C5 for the pin follow from C1-C4 together with the
projection uniformity of x, the radial quarter-turn randomness, the
unit-circle precision bound for the radial direction, and the
logarithmic absorption statement. -/
theorem pinned28Lemma31_of_elementary
    {d : ℝ} {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedConditionsC1C4 d A x y)
    (h13 : StullProjectionUniform A x)
    (hquarter : PinnedRadialQuarterTurnRandomness A x y)
    (hunit : PinnedUnitCirclePrecisionBound A (pinnedRadialDirection x y))
    (hlog : PinnedLemma31LogAbsorption) :
    PinnedConditions d A x y := by
  obtain ⟨hxy, h1, h2, h3, h4⟩ := h
  refine ⟨⟨hxy, h1, h2, h3, h4⟩, ?_⟩
  exact pinned_condition_C5_of_C1_C2_C4 A x y h13 h1 h2 h4 hxy hquarter
    (pinnedLemma31_projectionConditionMap A x y hxy)
    (pinnedLemma31_finiteConditionalChain A x y) hunit hlog

private theorem pinned28Log_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    0 ≤ pinned28Log c r := by
  unfold pinned28Log
  apply add_nonneg _ hc
  exact mul_nonneg hc (Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r]))

private theorem pinned28CrossingEventually
    {d : ℝ} {A : Set ℕ} {y : PlanePoint}
    (hd : 1 < d) (h3 : PinnedConditionC3 d A y)
    {c : ℝ}
    (hrows : ∀ r u : ℕ, u < r →
      pinned28PointK A y (u + 1) ≤ pinned28PointK A y u + pinned28Log c r ∧
      pinned28PointK A y u ≤ 2 * (u : ℝ) + pinned28Log c r) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      ∃ t : ℕ, t + 1 < r ∧
        pinned28PointK A y t ≤ (d / 2) * (r : ℝ) ∧
        (d / 2) * (r : ℝ) < pinned28PointK A y (t + 1) ∧
        (d / 2) * (r : ℝ) - pinned28Log c r < pinned28PointK A y t ∧
        (d / 4) * (r : ℝ) - pinned28Log c r ≤ (t : ℝ) := by
  have hdpos : 0 < d := by linarith
  have hdim : ENNReal.ofReal (3 * d / 4) <
      (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (by linarith)) h3
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A y hdim
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (pinned28PointK A y 0 / (d / 2))
  refine ⟨max (N + 1) (max N₀ 4), ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := by omega
  have hr4 : 4 ≤ r := by omega
  have hrN : N ≤ r - 1 := by omega
  have hr0 : (N₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show N₀ ≤ r by omega)
  have hzero : pinned28PointK A y 0 ≤ (d / 2) * (r : ℝ) := by
    have hlt := (div_lt_iff₀ (by linarith : 0 < d / 2)).mp hN₀
    nlinarith
  have hlast : (d / 2) * (r : ℝ) < pinned28PointK A y (r - 1) := by
    have hlarge := hN (r - 1) hrN
    change 3 * d / 4 * ((r - 1 : ℕ) : ℝ) ≤ pinned28PointK A y (r - 1) at hlarge
    rw [Nat.cast_sub hr1, Nat.cast_one] at hlarge
    have hr4' : (4 : ℝ) ≤ r := by exact_mod_cast hr4
    have hprod : 0 ≤ d * ((r : ℝ) - 4) := mul_nonneg hdpos.le (by linarith)
    nlinarith
  obtain ⟨t, ht, hle, hlt, hcross, ht'⟩ :=
    pinnedCrossing_overshoot (pinned28PointK A y) ((d / 2) * (r : ℝ))
      (pinned28Log c r) (pinned28Log c r) r hr1 hzero hlast
      (fun u hu => (hrows r u hu).1) (fun u hu => (hrows r u hu).2)
  exact ⟨t, ht, hle, hlt, hcross, by linarith⟩


/-- Fixed logarithmic losses are eventually smaller than any positive
linear tolerance (Stull, proofs of Lemma 31 and Theorem 28). -/
theorem pinnedLemma31LogAbsorption_proved : PinnedLemma31LogAbsorption := by
  intro a b ε ha hb hε
  let q := ε * Real.log 2 / (4 * (a + 1))
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden : 0 < 4 * (a + 1) := by positivity
  have hq : 0 < q := div_pos (mul_pos hε hlog2) hden
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hq)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt X
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (b / (ε / 2))
  refine ⟨max 2 (max N₁ N₂), ?_⟩
  intro r hr
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
  have hr1 : (N₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show N₁ ≤ r by omega)
  have hrN₂ : (N₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show N₂ ≤ r by omega)
  have hpos : 0 < (r : ℝ) + 2 := by linarith
  have hraw := hX ((r : ℝ) + 2) (by linarith)
  change ‖Real.log ((r : ℝ) + 2)‖ ≤ q * ‖(r : ℝ) + 2‖ at hraw
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos.le] at hraw
  have hlogle : Real.log ((r : ℝ) + 2) ≤ q * (2 * (r : ℝ)) := by
    have he := le_abs_self (Real.log ((r : ℝ) + 2))
    have hq' := mul_le_mul_of_nonneg_left (show (r : ℝ) + 2 ≤ 2 * r by linarith) hq.le
    linarith only [he, hq', hraw]
  have hqa : q * 4 * (a + 1) = ε * Real.log 2 := by
    dsimp only [q]
    field_simp [show a + 1 ≠ 0 by positivity]
  have hupper : a * Real.log ((r : ℝ) + 2) ≤
      (ε / 2 * (r : ℝ)) * Real.log 2 := by
    have he := mul_le_mul_of_nonneg_left hlogle ha
    have hnonce := mul_nonneg hq.le (show (0 : ℝ) ≤ r by positivity)
    calc
      _ ≤ a * (q * (2 * (r : ℝ))) := he
      _ ≤ (q * 4 * (a + 1)) * (r : ℝ) / 2 := by nlinarith only [hnonce]
      _ = _ := by rw [hqa]; ring
  have hab : b ≤ ε / 2 * (r : ℝ) := by
    have hx := (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp hN₂
    have hh := mul_le_mul_of_nonneg_left hrN₂ (show 0 ≤ ε / 2 by positivity)
    nlinarith only [hx, hh]
  have hquot : a * Real.logb 2 ((r : ℝ) + 2) ≤ ε / 2 * (r : ℝ) := by
    rw [Real.logb, ← mul_div_assoc]
    exact (div_le_iff₀ hlog2).mpr hupper
  linarith only [hquot, hab]

/-- Stull Theorem 28, conditional on the displayed finite-precision rows.
The conclusion is the exact pointwise field consumed by the main
theorem; no choice of oracle or point depends on the precision. -/
theorem pinnedTheorem28_of_finiteRows
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint)
    (hd : 1 < d) (h : PinnedConditions d A x y)
    (hhalf : PinnedDistanceTheorem22Conclusion A x y)
    (hprofile : Pinned28ProfileRows A y)
    (hresidual : Pinned28CrossingDistanceBound d A x y)
    (hfinal : Pinned28DistanceComparisons A x y)
    (hlog : PinnedLemma31LogAbsorption) :
    ENNReal.ofReal (d / 4 + 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 := by
  apply pinnedDyadicLowerDimension_of_eventual
  intro ε hε
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < min (ε / 20) (1 / 40) by positivity)
  have hqpos : 0 < q := by exact_mod_cast hq0
  have hqsmall : q < 1 / 40 := by
    have hqsmallReal : (q : ℝ) < ((1 / 40 : ℚ) : ℝ) := by
      push_cast
      exact hq.trans_le (min_le_right (ε / 20) (1 / 40))
    exact_mod_cast hqsmallReal
  obtain ⟨c, hc, hrows⟩ := hprofile
  obtain ⟨a, ha, Na, hres⟩ := hresidual c hc q hqpos hqsmall
  obtain ⟨b, hb, hfinish⟩ := hfinal
  obtain ⟨Nhalf, hh⟩ := hhalf q hqpos
  obtain ⟨Nc, hcross⟩ := pinned28CrossingEventually hd h.1.2.2.2.1 hrows
  obtain ⟨Nlong, hlong⟩ := hlog c c (d / 8) hc hc (by linarith)
  let C := c + a + b + b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨Ne, hNe⟩ := hlog C C (ε / 2) hC hC (by linarith)
  refine ⟨max (max Na Nc) (max Ne (max Nlong (8 * Nhalf))), ?_⟩
  intro r hr
  have hrNa : Na ≤ r := by omega
  have hrNc : Nc ≤ r := by omega
  have hrNe : Ne ≤ r := by omega
  have hrLong : Nlong ≤ r := by omega
  have hrHalf : 8 * Nhalf ≤ r := by omega
  obtain ⟨t, ht, htle, htlt, hunder, htLong⟩ := hcross r hrNc
  have htr : t < r := by omega
  have ht' : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr.le
  have hrHalf' : 8 * (Nhalf : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrHalf
  have htHalf : Nhalf ≤ t := by
    have hlogr := hlong r hrLong
    change pinned28Log c r ≤ (d / 8) * (r : ℝ) at hlogr
    have hn := Nat.cast_nonneg (α := ℝ) Nhalf
    have hmul := mul_nonneg (show 0 ≤ d - 1 by linarith) hn
    exact_mod_cast (show (Nhalf : ℝ) ≤ (t : ℝ) by nlinarith)
  have hh' := hh t htHalf
  change pinned28PointK A y t / 2 - (q : ℝ) * (t : ℝ) ≤
    pinned28DistanceK A x y t at hh'
  have hr' := hres r t hrNa ht htLong htle htlt
  obtain ⟨hf1, hf2⟩ := hfinish r t htr
  have hsmall := hNe r hrNe
  have hlogs : pinned28Log c r + pinned28Log a r +
      pinned28Log b r + pinned28Log b r ≤ ε / 2 * (r : ℝ) := by
    simpa only [C, pinned28Log, add_mul, add_assoc, add_left_comm, add_comm] using hsmall
  have hc0 := pinned28Log_nonneg hc r
  have hr0 := Nat.cast_nonneg (α := ℝ) r
  have hqt := mul_le_mul_of_nonneg_left ht' hq0.le
  have hqscale := mul_le_mul_of_nonneg_right (hq.le.trans (min_le_left _ _)) hr0
  change (d / 4 + 1 / 2 - ε) * (r : ℝ) ≤ pinned28DistanceK A x y r
  have hcoarse : (d / 4) * (r : ℝ) - pinned28Log c r -
      (q : ℝ) * (r : ℝ) ≤ pinned28DistanceK A x y t := by
    have hdiv := (div_lt_div_of_pos_right hunder (by norm_num : (0 : ℝ) < 2)).le
    have heq : (d / 2 * (r : ℝ) - pinned28Log c r) / 2 =
        d / 4 * (r : ℝ) - pinned28Log c r / 2 := by ring
    rw [heq] at hdiv
    linarith only [hdiv, hh', hqt, hc0]
  have hpre : (d / 4) * (r : ℝ) - pinned28Log c r - (q : ℝ) * (r : ℝ) +
      ((1 / 2 - 8 * (q : ℝ)) * (r : ℝ) - pinned28Log a r) ≤
      pinned28DistanceK A x y r + (pinned28Log b r + pinned28Log b r) :=
    (add_le_add hcoarse (hr'.trans hf1)).trans (by linarith only [hf2])
  have heq : (d / 4) * (r : ℝ) - pinned28Log c r - (q : ℝ) * (r : ℝ) +
      ((1 / 2 - 8 * (q : ℝ)) * (r : ℝ) - pinned28Log a r) =
      (d / 4 + 1 / 2) * (r : ℝ) - 9 * ((q : ℝ) * (r : ℝ)) -
      (pinned28Log c r + pinned28Log a r) := by ring
  rw [heq] at hpre
  have hεmul : 0 ≤ ε * (r : ℝ) := mul_nonneg hε.le hr0
  have hεeq : ε / 20 * (r : ℝ) = (ε * (r : ℝ)) / 20 := by ring
  rw [hεeq] at hqscale
  have hεeq' : ε / 2 * (r : ℝ) = (ε * (r : ℝ)) / 2 := by ring
  rw [hεeq'] at hlogs
  rw [sub_mul]
  linarith only [hpre, hlogs, hqscale, hεmul]


end

end Kolmogorov.PointToSet
