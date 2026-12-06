/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-partition arithmetic for Stull's projection theorem

This module isolates the arithmetic of the two cases in the proof of
Stull, Theorem 13, printed pp. 19–21. A finite ordered sequence of
interval endpoints and a three-valued color tag provide the partition.
The local yellow and teal conditional-cost estimates, planar growth,
green increment comparison and summation inequality are explicit
hypotheses; no notion of Kolmogorov complexity occurs in the module.

The error in the upper projection estimate is added, not subtracted.
In the red–green–blue case the unknown yellow-only length is eliminated
between the two estimates of Stull, Theorem 13, equations (3.12)
and (3.15) of the partition-repair calculation.
-/

namespace Kolmogorov.PointToSet

/-- The yellow-only, teal-only, and simultaneously yellow-and-teal
classes of Stull, Theorem 13, Section 3.3, printed pp. 19–21. -/
inductive StullBootstrapColor where
  | yellow
  | teal
  | green
  deriving DecidableEq

/-- A finite ordered partition of [0,r], with each interval of
length at most t, as in Stull, Lemma 18 and Theorem 13.
The finite list is represented by its consecutive boundary indices. -/
structure StullBootstrapPartition
    (F : ℝ → ℝ) (r t : ℝ) where
  /-- Number of intervals, Stull, Lemma 18. -/
  count : ℕ
  /-- Indexed interval boundaries, Stull, Lemma 18. -/
  point : ℕ → ℝ
  /-- Yellow-only, teal-only or green tag, Stull, Theorem 13. -/
  color : ℕ → StullBootstrapColor
  /-- Left endpoint of the partition, Stull, Lemma 18. -/
  first : point 0 = 0
  /-- Right endpoint of the partition, Stull, Lemma 18. -/
  last : point count = r
  /-- Every interval has positive length, Stull, Lemma 18. -/
  step_pos : ∀ i : ℕ, i < count → point i < point (i + 1)
  /-- Every interval has length at most t, Stull, Lemma 18. -/
  step_bound : ∀ i : ℕ, i < count →
    point (i + 1) - point i ≤ t

namespace StullBootstrapPartition

variable {F : ℝ → ℝ} {r t : ℝ}
variable (P : StullBootstrapPartition F r t)

/-- Length of the indexed interval, Stull, Theorem 13,
equations (3.5) and (3.11) of the partition-repair calculation. -/
def length (i : ℕ) : ℝ :=
  P.point (i + 1) - P.point i

/-- Profile increment across an indexed interval, Stull,
Theorem 13, equations (3.2) and (3.3). -/
def increment (i : ℕ) : ℝ :=
  F (P.point (i + 1)) - F (P.point i)

/-- Length charged as bad precisely on yellow-only intervals,
Stull, Theorem 13, equation (3.11). -/
def badPart (i : ℕ) : ℝ :=
  if P.color i = .yellow then P.length i else 0

/-- Profile increment charged on yellow-only intervals, Stull,
Theorem 13, equations (3.13)–(3.14). -/
def badIncrementPart (i : ℕ) : ℝ :=
  if P.color i = .yellow then P.increment i else 0

/-- Yellow-only excess profile increment over interval length,
Stull, Lemma 17 and Theorem 13, equation (3.1). -/
def badContribution (i : ℕ) : ℝ :=
  if P.color i = .yellow then P.increment i - P.length i else 0

/-- Yellow length includes both yellow-only and green pieces,
Stull, Lemma 21 and Theorem 13, equation (3.5). -/
def yellowPart (i : ℕ) : ℝ :=
  if P.color i = .teal then 0 else P.length i

/-- Non-yellow length is precisely the teal-only length,
Stull, Lemma 21, printed pp. 17–18. -/
def nonYellowPart (i : ℕ) : ℝ :=
  if P.color i = .teal then P.length i else 0

/-- Green length, counted only on pieces that are both yellow
and teal, Stull, Observation 20 and Theorem 13, equation (3.11). -/
def greenPart (i : ℕ) : ℝ :=
  if P.color i = .green then P.length i else 0

/-- Total bad length, Stull, Theorem 13, equation (3.11). -/
def badLength : ℝ :=
  ∑ i ∈ Finset.range P.count, P.badPart i

/-- Total increment on bad pieces, Stull, Theorem 13,
equation (3.14). -/
def badIncrement : ℝ :=
  ∑ i ∈ Finset.range P.count, P.badIncrementPart i

/-- Sum of the yellow-only excess increments, Stull,
Lemma 17 and Theorem 13, equation (3.1). -/
def badExcess : ℝ :=
  ∑ i ∈ Finset.range P.count, P.badContribution i

/-- Total yellow length, Stull, Theorem 13, equation (3.5). -/
def yellowLength : ℝ :=
  ∑ i ∈ Finset.range P.count, P.yellowPart i

/-- Total non-yellow length, Stull, Lemma 21 and Theorem 13,
equations (3.5)–(3.9). -/
def nonYellowLength : ℝ :=
  ∑ i ∈ Finset.range P.count, P.nonYellowPart i

/-- Total green length, Stull, Observation 20 and Theorem 13,
equation (3.11). -/
def greenLength : ℝ :=
  ∑ i ∈ Finset.range P.count, P.greenPart i

/-- The interval lengths telescope to r. Stull, Lemma 18,
and Theorem 13, equation (3.5). -/
theorem length_sum :
    (∑ i ∈ Finset.range P.count, P.length i) = r := by
  have h : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, P.length i) =
        P.point n - P.point 0 := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [length]
        ring
  rw [h P.count, P.last, P.first]
  ring

/-- Profile increments telescope to F(r)-F(0).
Stull, Theorem 13, equation (3.7). -/
theorem increment_sum :
    (∑ i ∈ Finset.range P.count, P.increment i) =
      F r - F 0 := by
  have h : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, P.increment i) =
        F (P.point n) - F (P.point 0) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [increment]
        ring
  rw [h P.count, P.last, P.first]

/-- The profile increment of every piece is nonnegative if F
is nondecreasing. Stull, Theorem 13, equation (3.7). -/
theorem increment_nonneg (hF : Monotone F)
    (i : ℕ) (hi : i < P.count) :
    0 ≤ P.increment i := by
  dsimp [increment]
  exact sub_nonneg.mpr (hF (le_of_lt (P.step_pos i hi)))

/-- Yellow length plus non-yellow length is the full precision
range. Stull, Lemma 21, equation (3.5). -/
theorem yellow_add_nonYellow :
    P.yellowLength + P.nonYellowLength = r := by
  calc
    P.yellowLength + P.nonYellowLength =
        ∑ i ∈ Finset.range P.count, P.length i := by
      change
        (∑ i ∈ Finset.range P.count, P.yellowPart i) +
        (∑ i ∈ Finset.range P.count, P.nonYellowPart i) =
          ∑ i ∈ Finset.range P.count, P.length i
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      cases h : P.color i <;>
        simp [yellowPart, nonYellowPart, h]
    _ = r := P.length_sum

/-- The bad excess is bad increment minus bad length,
Stull, Theorem 13, equation (3.14). -/
theorem badExcess_eq_increment_sub_length :
    P.badExcess = P.badIncrement - P.badLength := by
  change
    (∑ i ∈ Finset.range P.count, P.badContribution i) =
      (∑ i ∈ Finset.range P.count, P.badIncrementPart i) -
      (∑ i ∈ Finset.range P.count, P.badPart i)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : P.color i <;>
    simp [badContribution, badIncrementPart, badPart, h]

end StullBootstrapPartition

/-- A constant contribution on each of n intervals sums to n
times that constant; Stull, Lemma 17, fixed-piece summation. -/
private theorem stull_sum_range_const (n : ℕ) (c : ℝ) :
    (∑ _i ∈ Finset.range n, c) = (n : ℝ) * c := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Abstract local yellow, teal and green estimates and the
global conditional-cost chain, as in Stull, Lemmas 14–17 and
Theorem 13, equations (3.1)–(3.4). Green is also teal and
therefore satisfies the cheap teal conditional-cost row. -/
structure StullBootstrapRows
    {F : ℝ → ℝ} {r t : ℝ}
    (P : StullBootstrapPartition F r t)
    (H η κ γ χ : ℝ) where
  /-- A conditional cost for each piece, Stull, Lemma 17. -/
  cost : ℕ → ℝ
  /-- The global cost is bounded by the sum of local costs
  plus chain error χ, Stull, Lemma 17. -/
  chain : H ≤ (∑ i ∈ Finset.range P.count, cost i) + χ
  /-- Yellow-only cost row, Stull, Lemma 14. -/
  yellow : ∀ i : ℕ, i < P.count →
    P.color i = .yellow →
      cost i ≤ P.increment i - P.length i + η
  /-- Teal-only cost row, Stull, Lemma 15. -/
  teal : ∀ i : ℕ, i < P.count →
    P.color i = .teal → cost i ≤ η
  /-- Green pieces use the teal cost row, Stull, Lemma 15
  and the green definition in Theorem 13. -/
  green : ∀ i : ℕ, i < P.count →
    P.color i = .green → cost i ≤ η
  /-- Planar upper increment bound with per-piece remainder κ,
  Stull, Theorem 13, equation (3.2). -/
  growth : ∀ i : ℕ, i < P.count →
    P.increment i ≤ 2 * P.length i + κ
  /-- Green increments equal their length up to γ,
  Stull, Theorem 13, equation (3.3). -/
  green_increment : ∀ i : ℕ, i < P.count →
    P.color i = .green →
      |P.increment i - P.length i| ≤ γ

namespace StullBootstrapRows

variable {F : ℝ → ℝ} {r t : ℝ}
variable {P : StullBootstrapPartition F r t}
variable {H η κ γ χ : ℝ}

/-- Stull, Theorem 13, equation (3.1): sum the local yellow
and teal rows over the finite partition. -/
theorem localSummation
    (R : StullBootstrapRows P H η κ γ χ) :
    H ≤ P.badExcess + (P.count : ℝ) * η + χ := by
  have hs :
      (∑ i ∈ Finset.range P.count, R.cost i) ≤
        (∑ i ∈ Finset.range P.count,
          (P.badContribution i + η)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hip : i < P.count := Finset.mem_range.mp hi
    cases h : P.color i with
    | yellow =>
        simpa [StullBootstrapPartition.badContribution, h] using
          (R.yellow i hip h)
    | teal =>
        simpa [StullBootstrapPartition.badContribution, h] using
          (R.teal i hip h)
    | green =>
        simpa [StullBootstrapPartition.badContribution, h] using
          (R.green i hip h)
  have heq :
      (∑ i ∈ Finset.range P.count,
        (P.badContribution i + η)) =
          P.badExcess + (P.count : ℝ) * η := by
    rw [Finset.sum_add_distrib, stull_sum_range_const]
    rfl
  have hsum :
      (∑ i ∈ Finset.range P.count, R.cost i) ≤
        P.badExcess + (P.count : ℝ) * η :=
    hs.trans_eq heq
  exact R.chain.trans (add_le_add hsum le_rfl)

/-- Stull, Theorem 13, equations (3.7)–(3.8):
yellow-only excess plus all yellow length is paid for
by the total profile increment and the green errors. -/
theorem yellowAccounting
    (R : StullBootstrapRows P H η κ γ χ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0)
    (hγ : 0 ≤ γ) :
    P.badExcess + P.yellowLength ≤
      F r + (P.count : ℝ) * γ := by
  have hs :
      (∑ i ∈ Finset.range P.count,
        (P.badContribution i + P.yellowPart i)) ≤
      (∑ i ∈ Finset.range P.count,
        (P.increment i + γ)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hip : i < P.count := Finset.mem_range.mp hi
    cases h : P.color i with
    | yellow =>
        simp [StullBootstrapPartition.badContribution,
          StullBootstrapPartition.yellowPart, h]
        linarith
    | teal =>
        have hnonneg := P.increment_nonneg hF i hip
        simp [StullBootstrapPartition.badContribution,
          StullBootstrapPartition.yellowPart, h]
        linarith
    | green =>
        have hlow := (abs_le.mp (R.green_increment i hip h)).1
        simp [StullBootstrapPartition.badContribution,
          StullBootstrapPartition.yellowPart, h]
        linarith
  have hl :
      (∑ i ∈ Finset.range P.count,
        (P.badContribution i + P.yellowPart i)) =
        P.badExcess + P.yellowLength := by
    rw [Finset.sum_add_distrib]
    rfl
  have hr :
      (∑ i ∈ Finset.range P.count,
        (P.increment i + γ)) =
        F r - F 0 + (P.count : ℝ) * γ := by
    rw [Finset.sum_add_distrib, P.increment_sum,
      stull_sum_range_const]
  rw [hl, hr] at hs
  linarith

/-- Stull, Theorem 13, equation (3.9): if total non-yellow
length is bounded by sStar, the conditional upper estimate
saves all but that short initial region. -/
theorem noSequenceBound
    (R : StullBootstrapRows P H η κ γ χ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0)
    (hγ : 0 ≤ γ) (sStar : ℝ)
    (hsmall : P.nonYellowLength ≤ sStar) :
    H ≤ F r - r + sStar +
      (P.count : ℝ) * η + (P.count : ℝ) * γ + χ := by
  have hsum := R.localSummation
  have hacc := R.yellowAccounting hF hF0 hγ
  have hlen := P.yellow_add_nonYellow
  linarith

/-- Stull, Theorem 13, equation (3.12): the planar upper
increment bound controls the yellow-only excess by bad
length B, plus one growth remainder per piece. -/
theorem badExcessGrowth
    (R : StullBootstrapRows P H η κ γ χ)
    (hκ : 0 ≤ κ) :
    P.badExcess ≤ P.badLength + (P.count : ℝ) * κ := by
  have hs :
      (∑ i ∈ Finset.range P.count, P.badContribution i) ≤
      (∑ i ∈ Finset.range P.count,
        (P.badPart i + κ)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hip : i < P.count := Finset.mem_range.mp hi
    cases h : P.color i with
    | yellow =>
        have hiGrowth := R.growth i hip
        simp [StullBootstrapPartition.badContribution,
          StullBootstrapPartition.badPart, h]
        linarith
    | teal =>
        simp [StullBootstrapPartition.badContribution,
          StullBootstrapPartition.badPart, h]
        linarith
    | green =>
        simp [StullBootstrapPartition.badContribution,
          StullBootstrapPartition.badPart, h]
        linarith
  have hr :
      (∑ i ∈ Finset.range P.count,
        (P.badPart i + κ)) =
        P.badLength + (P.count : ℝ) * κ := by
    rw [Finset.sum_add_distrib, stull_sum_range_const]
    rfl
  change P.badExcess ≤
    (∑ i ∈ Finset.range P.count,
      (P.badPart i + κ)) at hs
  rw [hr] at hs
  exact hs

/-- Stull, Theorem 13, equation (3.12): the first upper
bound H ≤ B + errors in the red–green–blue case. -/
theorem boundByBadLength
    (R : StullBootstrapRows P H η κ γ χ)
    (hκ : 0 ≤ κ) :
    H ≤ P.badLength + (P.count : ℝ) * η +
      (P.count : ℝ) * κ + χ := by
  have hsum := R.localSummation
  have hgrowth := R.badExcessGrowth hκ
  linarith

/-- Stull, Theorem 13, equation (3.13): the profile pays
for the green length L and all bad profile increments. -/
theorem greenProfileAccounting
    (R : StullBootstrapRows P H η κ γ χ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0)
    (hγ : 0 ≤ γ) :
    P.badIncrement + P.greenLength ≤
      F r + (P.count : ℝ) * γ := by
  have hs :
      (∑ i ∈ Finset.range P.count,
        (P.badIncrementPart i + P.greenPart i)) ≤
      (∑ i ∈ Finset.range P.count,
        (P.increment i + γ)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hip : i < P.count := Finset.mem_range.mp hi
    cases h : P.color i with
    | yellow =>
        simp [StullBootstrapPartition.badIncrementPart,
          StullBootstrapPartition.greenPart, h]
        linarith
    | teal =>
        have hnonneg := P.increment_nonneg hF i hip
        simp [StullBootstrapPartition.badIncrementPart,
          StullBootstrapPartition.greenPart, h]
        linarith
    | green =>
        have hlow := (abs_le.mp (R.green_increment i hip h)).1
        simp [StullBootstrapPartition.badIncrementPart,
          StullBootstrapPartition.greenPart, h]
        linarith
  have hl :
      (∑ i ∈ Finset.range P.count,
        (P.badIncrementPart i + P.greenPart i)) =
        P.badIncrement + P.greenLength := by
    rw [Finset.sum_add_distrib]
    rfl
  have hr :
      (∑ i ∈ Finset.range P.count,
        (P.increment i + γ)) =
        F r - F 0 + (P.count : ℝ) * γ := by
    rw [Finset.sum_add_distrib, P.increment_sum,
      stull_sum_range_const]
  rw [hl, hr] at hs
  linarith

/-- Stull, Theorem 13, equation (3.14): the summed yellow
row puts the bad increment above H+B, up to errors. -/
theorem badIncrementLower
    (R : StullBootstrapRows P H η κ γ χ) :
    H + P.badLength ≤
      P.badIncrement + (P.count : ℝ) * η + χ := by
  have hsum := R.localSummation
  rw [P.badExcess_eq_increment_sub_length] at hsum
  linarith

/-- Stull, Theorem 13, equation (3.15): use the green
increment lower bound to obtain the second upper bound,
H ≤ F(r)-L-B+errors. -/
theorem boundAfterGreen
    (R : StullBootstrapRows P H η κ γ χ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0)
    (hγ : 0 ≤ γ) :
    H ≤ F r - P.greenLength - P.badLength +
      (P.count : ℝ) * η + (P.count : ℝ) * γ + χ := by
  have hlower := R.badIncrementLower
  have haccount := R.greenProfileAccounting hF hF0 hγ
  linarith

/-- Stull, Theorem 13, equation (3.16): eliminate bad
length B between equations (3.12) and (3.15). -/
theorem eliminateBadLength
    (R : StullBootstrapRows P H η κ γ χ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
    2 * H ≤ F r - P.greenLength +
      (P.count : ℝ) * κ + (P.count : ℝ) * γ +
      2 * (P.count : ℝ) * η + 2 * χ := by
  have hfirst := R.boundByBadLength hκ
  have hsecond := R.boundAfterGreen hF hF0 hγ
  linarith

/-- Stull, Theorem 13, equations (3.17)–(3.18):
green length at least t and F(r) ≥ r-q convert the
half-profile bound into F(r)-(r+t)/2 plus errors. -/
theorem redGreenBlueBound
    (R : StullBootstrapRows P H η κ γ χ)
    (hF : Monotone F) (hF0 : 0 ≤ F 0)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (q : ℝ) (hprofile : r - q ≤ F r)
    (hgreen : t ≤ P.greenLength) :
    H ≤ F r - (r + t) / 2 +
      (P.count : ℝ) * η +
      ((P.count : ℝ) * κ) / 2 +
      ((P.count : ℝ) * γ) / 2 + χ + q / 2 := by
  have helim := R.eliminateBadLength hF hF0 hκ hγ
  linarith

end StullBootstrapRows

/-- The local tolerance εr/(2M), chosen with M before
precision r, as in Stull, Lemma 17 and Theorem 13,
Section 3.1 of the partition-repair calculation. -/
noncomputable def stullBootstrapLocalError
    (M : ℕ) (ε r : ℝ) : ℝ :=
  ε * r / (2 * (M : ℝ))

/-- Stull, Lemma 17, Section 3.1: at most M local errors
of size εr/(2M) total at most εr/2. -/
theorem stullBootstrapLocalError_budget
    (M n : ℕ) (ε r : ℝ)
    (hM : 0 < M) (hn : n ≤ M)
    (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    (n : ℝ) * stullBootstrapLocalError M ε r ≤
      ε * r / 2 := by
  have hMr : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hMc : (n : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hn
  have hη : 0 ≤ stullBootstrapLocalError M ε r := by
    unfold stullBootstrapLocalError
    exact div_nonneg (mul_nonneg hε hr) (by positivity)
  have hle := mul_le_mul_of_nonneg_right hMc hη
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMr
  have hmul :
      (M : ℝ) * stullBootstrapLocalError M ε r =
        ε * r / 2 := by
    unfold stullBootstrapLocalError
    field_simp [hMne]
  calc
    (n : ℝ) * stullBootstrapLocalError M ε r ≤
      (M : ℝ) * stullBootstrapLocalError M ε r := hle
    _ = ε * r / 2 := hmul

/-- Stull, Theorem 13, equations (3.9)–(3.10):
with M and all error coefficients fixed before r, the
no-red–green–blue branch saves r minus the bounded
non-yellow length, including its explicit error budget. -/
theorem stullBootstrap_noSequence
    (M : ℕ) (sStar ε κ γ χ : ℝ)
    (hM : 0 < M) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (F : ℝ → ℝ) (hF : Monotone F) (hF0 : 0 ≤ F 0) :
    ∀ (r t H : ℝ), 0 ≤ r →
      ∀ P : StullBootstrapPartition F r t,
        P.count ≤ M →
        P.nonYellowLength ≤ sStar →
        StullBootstrapRows P H
          (stullBootstrapLocalError M ε r) κ γ χ →
        H ≤ F r - r + sStar + ε * r / 2 +
          (M : ℝ) * γ + χ := by
  intro r t H hr P hcount hnonYellow R
  have hmain := R.noSequenceBound hF hF0 hγ sStar hnonYellow
  have hbudget :=
    stullBootstrapLocalError_budget
      M P.count ε r hM hcount hε hr
  have hcast : (P.count : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hcount
  have hgreenBudget := mul_le_mul_of_nonneg_right hcast hγ
  linarith

/-- Stull, Theorem 13, equations (3.12)–(3.18):
with constants chosen before r, green length at least t
gives the projected cost saving (r+t)/2, with added,
not subtracted, local and profile errors. -/
theorem stullBootstrap_redGreenBlue
    (M : ℕ) (ε κ γ χ q : ℝ)
    (hM : 0 < M) (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (F : ℝ → ℝ) (hF : Monotone F) (hF0 : 0 ≤ F 0) :
    ∀ (r t H : ℝ), 0 ≤ r →
      ∀ P : StullBootstrapPartition F r t,
        P.count ≤ M →
        t ≤ P.greenLength →
        r - q ≤ F r →
        StullBootstrapRows P H
          (stullBootstrapLocalError M ε r) κ γ χ →
        H ≤ F r - (r + t) / 2 + ε * r / 2 +
          (M : ℝ) * κ / 2 + (M : ℝ) * γ / 2 +
          χ + q / 2 := by
  intro r t H hr P hcount hgreen hprofile R
  have hmain :=
    R.redGreenBlueBound hF hF0 hκ hγ q hprofile hgreen
  have hbudget :=
    stullBootstrapLocalError_budget
      M P.count ε r hM hcount hε hr
  have hcast : (P.count : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hcount
  have hgrowthBudget := mul_le_mul_of_nonneg_right hcast hκ
  have hgreenBudget := mul_le_mul_of_nonneg_right hcast hγ
  linarith

/-- Stull, Theorem 13, equation (3.10): if the previously
fixed error budget is at most δr, the no-sequence branch
has the usual F(r)-r+δr form. -/
theorem stullBootstrap_noSequence_error
    (M : ℕ) (sStar ε κ γ χ δ : ℝ)
    (hM : 0 < M) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (F : ℝ → ℝ) (hF : Monotone F) (hF0 : 0 ≤ F 0) :
    ∀ (r t H : ℝ), 0 ≤ r →
      ∀ P : StullBootstrapPartition F r t,
        P.count ≤ M →
        P.nonYellowLength ≤ sStar →
        StullBootstrapRows P H
          (stullBootstrapLocalError M ε r) κ γ χ →
        sStar + ε * r / 2 + (M : ℝ) * γ + χ ≤ δ * r →
        H ≤ F r - r + δ * r := by
  intro r t H hr P hcount hnonYellow R hbudget
  have hmain :=
    stullBootstrap_noSequence
      M sStar ε κ γ χ hM hε hγ F hF hF0
      r t H hr P hcount hnonYellow R
  linarith

/-- Stull, Theorem 13, equation (3.18): when its explicit
error budget is bounded by δr, the green-case arithmetic
has the target F(r)-(r+t)/2+δr form. -/
theorem stullBootstrap_redGreenBlue_error
    (M : ℕ) (ε κ γ χ q δ : ℝ)
    (hM : 0 < M) (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (F : ℝ → ℝ) (hF : Monotone F) (hF0 : 0 ≤ F 0) :
    ∀ (r t H : ℝ), 0 ≤ r →
      ∀ P : StullBootstrapPartition F r t,
        P.count ≤ M →
        t ≤ P.greenLength →
        r - q ≤ F r →
        StullBootstrapRows P H
          (stullBootstrapLocalError M ε r) κ γ χ →
        ε * r / 2 + (M : ℝ) * κ / 2 +
          (M : ℝ) * γ / 2 + χ + q / 2 ≤ δ * r →
        H ≤ F r - (r + t) / 2 + δ * r := by
  intro r t H hr P hcount hgreen hprofile R hbudget
  have hmain :=
    stullBootstrap_redGreenBlue
      M ε κ γ χ q hM hε hκ hγ F hF hF0
      r t H hr P hcount hgreen hprofile R
  linarith

/-- Stull, Theorem 13, equations (3.16)–(3.18):
the requested version with a negative error is false.
For r=2, t=1, M=2, F(u)=u, two unit green pieces,
H=0 and local error 1, the claimed right side
2-(2+1)/2-2 is negative. This theorem checks only that
arithmetic; the rows for that instance are not formalized here. -/
theorem stullBootstrap_negativeError_counterexample :
    ¬ ((0 : ℝ) ≤
      (2 : ℝ) - ((2 : ℝ) + (1 : ℝ)) / 2 -
        (2 : ℝ) * (1 : ℝ)) := by
  norm_num

end Kolmogorov.PointToSet

