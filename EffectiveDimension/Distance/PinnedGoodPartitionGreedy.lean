/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedIntervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy integer partitions into yellow and teal intervals

The endpoint rule is the largest admissible integer not exceeding
the smaller of twice the current endpoint and the terminal scale.
The integer colors are exactly those of PinnedIntervals.

Reference: Stull, Lemma 27, pp. 29–30; integer-endpoint formulation.

This module proves the step rule, its bounds (G1, G2) and the alternating
profile's colours; the doubling property a_{i+2} ≥ 2 a_i (G3) and the
piece-count bounds are proved separately.
-/

namespace Kolmogorov.PointToSet

open Classical

noncomputable section

/-- The integer endpoints available at a step of the greedy
construction are those in the interval from a+1 to min(2a,r)
whose interval from a has one of the two Stull colors.
Stull, Lemma 27, pp. 29–30. -/
def pinnedGoodPartitionCandidates
    (f : ℕ → ℝ) (a r : ℕ) : Finset ℕ :=
  (Finset.Icc (a + 1) (min (2 * a) r)).filter
    (fun b =>
      PinnedDistanceYellowInterval f a b ∨
        PinnedDistanceTealInterval f a b)

/-- The next endpoint is the largest admissible colored endpoint.
The maximum is over a nonempty finite set whenever 1 ≤ a < r.
Stull, Lemma 27, greedy integer construction. -/
def pinnedGoodPartitionNext
    (f : ℕ → ℝ) (a r : ℕ) (h : 1 ≤ a ∧ a < r) : ℕ :=
  (pinnedGoodPartitionCandidates f a r).max'
    (by
      have hunit :=
        pinnedDistanceUnitInterval_colored f a
      have hupper : a + 1 ≤ min (2 * a) r := by omega
      refine ⟨a + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hupper⟩, ?_⟩⟩
      rcases hunit with hy | ht
      · exact Or.inl hy
      · exact Or.inr ht)

/-- The maximal endpoint is itself a colored admissible candidate.
Stull, Lemma 27, greedy maximality. -/
theorem pinnedGoodPartitionNext_mem
    (f : ℕ → ℝ) (a r : ℕ) (h : 1 ≤ a ∧ a < r) :
    pinnedGoodPartitionNext f a r h ∈
      pinnedGoodPartitionCandidates f a r :=
  Finset.max'_mem _ _

/-- Every greedy step strictly advances and does not pass either
the doubled endpoint or the terminal scale.
Stull, Lemma 27, G1 and G2. -/
theorem pinnedGoodPartitionNext_bounds
    (f : ℕ → ℝ) (a r : ℕ) (h : 1 ≤ a ∧ a < r) :
    a < pinnedGoodPartitionNext f a r h ∧
      pinnedGoodPartitionNext f a r h ≤ 2 * a ∧
      pinnedGoodPartitionNext f a r h ≤ r := by
  have hm := pinnedGoodPartitionNext_mem f a r h
  have hIcc := (Finset.mem_filter.mp hm).1
  have hIcc' := Finset.mem_Icc.mp hIcc
  constructor
  · omega
  constructor
  · have := hIcc'.2
    exact (Nat.le_min.mp this).1.trans (by omega)
  · have := hIcc'.2
    exact (Nat.le_min.mp this).2

/-- The greedy partition lists successive endpoints, beginning
at a and stopping when it reaches r. Its recursion decreases
the remaining distance r-a.
Stull, Lemma 27, termination measure. -/
def pinnedGoodPartitionFrom
    (f : ℕ → ℝ) (r : ℕ) (a : ℕ) (ha : 1 ≤ a) (har : a ≤ r) :
    List ℕ :=
  let _ := har
  if h : a < r then
    let b := pinnedGoodPartitionNext f a r ⟨ha, h⟩
    b :: pinnedGoodPartitionFrom f r b
      (by
        have hb := pinnedGoodPartitionNext_bounds f a r ⟨ha, h⟩
        omega)
      (by
        have hb := pinnedGoodPartitionNext_bounds f a r ⟨ha, h⟩
        omega)
  else
    []
termination_by r - a
decreasing_by
  have hb := pinnedGoodPartitionNext_bounds f a r ⟨ha, h⟩
  omega

/-- The endpoint list after the initial endpoint 1 is the greedy
partition of [1,r]. For r=1 it is empty.
Stull, Lemma 27, integer partition convention. -/
def pinnedGoodPartition
    (f : ℕ → ℝ) (r : ℕ) : List ℕ :=
  if hr : 1 ≤ r then
    pinnedGoodPartitionFrom f r 1 (by omega) (by omega)
  else
    []

/-- Every chosen endpoint is larger than the preceding endpoint
and at most twice it, and never exceeds r.
Stull, Lemma 27, G2. -/
theorem pinnedGoodPartition_step_bounds
    (f : ℕ → ℝ) (r a : ℕ) (ha : 1 ≤ a) (har : a < r) :
    a < pinnedGoodPartitionNext f a r ⟨ha, har⟩ ∧
      pinnedGoodPartitionNext f a r ⟨ha, har⟩ ≤ 2 * a ∧
      pinnedGoodPartitionNext f a r ⟨ha, har⟩ ≤ r :=
  pinnedGoodPartitionNext_bounds f a r ⟨ha, har⟩

/-- A monotone or nonmonotone profile has a colored unit interval:
one of its two endpoint increments is nonnegative.
Stull, Lemma 27, initial admissibility; no monotonicity hypothesis. -/
theorem pinnedGoodPartition_unit_interval
    (f : ℕ → ℝ) (a : ℕ) :
    PinnedDistanceYellowInterval f a (a + 1) ∨
      PinnedDistanceTealInterval f a (a + 1) :=
  pinnedDistanceUnitInterval_colored f a

/-- The alternating integer-valued profile on [1,4] has the
successive values 1,2,2,4. Stull, Lemma 27, failure of strict
two-step doubling on the integer lattice. -/
def pinnedGoodPartitionAlternatingProfile (n : ℕ) : ℝ :=
  if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 2 else 4

/-- The four values of the alternating profile are 1,2,2,4.
Stull, Lemma 27, alternating example. -/
theorem pinnedGoodPartitionAlternating_values :
    pinnedGoodPartitionAlternatingProfile 1 = 1 ∧
    pinnedGoodPartitionAlternatingProfile 2 = 2 ∧
    pinnedGoodPartitionAlternatingProfile 3 = 2 ∧
    pinnedGoodPartitionAlternatingProfile 4 = 4 := by
  norm_num [pinnedGoodPartitionAlternatingProfile]

/-- The first unit interval in the alternating example is yellow
(and teal). Stull, Lemma 27, alternating example. -/
theorem pinnedGoodPartitionAlternating_first :
    PinnedDistanceYellowInterval
      pinnedGoodPartitionAlternatingProfile 1 2 ∧
    PinnedDistanceTealInterval
      pinnedGoodPartitionAlternatingProfile 1 2 := by
  constructor <;> constructor <;> norm_num [PinnedDistanceYellowInterval,
    PinnedDistanceTealInterval, pinnedGoodPartitionAlternatingProfile] <;>
    intro s hs₁ hs₂ <;> interval_cases s <;> norm_num
      [pinnedGoodPartitionAlternatingProfile]

/-- The middle unit interval in the alternating example is teal
but not yellow. Stull, Lemma 27, alternating example. -/
theorem pinnedGoodPartitionAlternating_middle :
    PinnedDistanceTealInterval
      pinnedGoodPartitionAlternatingProfile 2 3 ∧
    ¬ PinnedDistanceYellowInterval
      pinnedGoodPartitionAlternatingProfile 2 3 := by
  constructor
  · constructor
    · omega
    · intro s hs₁ hs₂
      interval_cases s <;> norm_num
        [PinnedDistanceTealInterval, pinnedGoodPartitionAlternatingProfile]
  · intro hy
    have h := hy.2 3 (by omega) (by omega)
    norm_num [pinnedGoodPartitionAlternatingProfile] at h

/-- The final unit interval in the alternating example is yellow.
Stull, Lemma 27, alternating example. -/
theorem pinnedGoodPartitionAlternating_last :
    PinnedDistanceYellowInterval
      pinnedGoodPartitionAlternatingProfile 3 4 := by
  constructor
  · omega
  · intro s hs₁ hs₂
    interval_cases s <;> norm_num
      [PinnedDistanceYellowInterval, pinnedGoodPartitionAlternatingProfile]

end

end Kolmogorov.PointToSet

