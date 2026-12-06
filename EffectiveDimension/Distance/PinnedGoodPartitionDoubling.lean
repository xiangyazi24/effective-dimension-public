/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGoodPartitionGreedy
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integer greedy partitions: terminal doubling and complexity summation

The maximal coloured integer endpoint can stop one step short of the
terminal precision. In that case its next two-step endpoint is at
least the minimum of the doubled left endpoint and the terminal
precision. All strictly interior two-step pairs double without
requiring monotonicity of the profile.

The terminal exception changes the geometric endpoint sum from the
claimed coefficient four to the sharp uniform coefficient five.

Stull, Lemma 27, pp. 29–30; integer-endpoint colour predicates and
the two-step greedy construction.
-/

namespace Kolmogorov.PointToSet

open Classical
open scoped BigOperators

noncomputable section

/-- Subtracting the integer precision makes the yellow and teal
properties minimum comparisons. Stull, Lemma 27. -/
private def pinnedGoodPartitionHeight (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - (n : ℝ)

/-- A yellow interval begins at a minimum of the adjusted profile.
Stull, Lemma 27, yellow intervals. -/
private theorem pinnedGoodPartitionYellow_height
    (f : ℕ → ℝ) (a b : ℕ) :
    PinnedDistanceYellowInterval f a b ↔
      a ≤ b ∧ ∀ s : ℕ, a ≤ s → s ≤ b →
        pinnedGoodPartitionHeight f a ≤ pinnedGoodPartitionHeight f s := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_⟩
    intro s has hsb
    have hs := h s has hsb
    dsimp only [pinnedGoodPartitionHeight]
    linarith only [hs]
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_⟩
    intro s has hsb
    have hs := h s has hsb
    dsimp only [pinnedGoodPartitionHeight] at hs
    linarith only [hs]

/-- A teal interval ends at a minimum of the adjusted profile.
Stull, Lemma 27, teal intervals. -/
private theorem pinnedGoodPartitionTeal_height
    (f : ℕ → ℝ) (a b : ℕ) :
    PinnedDistanceTealInterval f a b ↔
      a ≤ b ∧ ∀ s : ℕ, a ≤ s → s ≤ b →
        pinnedGoodPartitionHeight f b ≤ pinnedGoodPartitionHeight f s := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_⟩
    intro s has hsb
    have hs := h s has hsb
    dsimp only [pinnedGoodPartitionHeight]
    linarith only [hs]
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_⟩
    intro s has hsb
    have hs := h s has hsb
    dsimp only [pinnedGoodPartitionHeight] at hs
    linarith only [hs]

/-- If the rightmost allowed endpoint is yellow, greedy maximality
chooses it. Stull, Lemma 27, maximality of a coloured step. -/
private theorem pinnedGoodPartitionNext_eq_cap
    (f : ℕ → ℝ) (a r : ℕ) (ha : 1 ≤ a ∧ a < r)
    (hy : PinnedDistanceYellowInterval f a (min (2 * a) r)) :
    pinnedGoodPartitionNext f a r ha = min (2 * a) r := by
  have hb := pinnedGoodPartitionNext_bounds f a r ha
  have hcap : a + 1 ≤ min (2 * a) r := by omega
  have hmem :
      min (2 * a) r ∈ pinnedGoodPartitionCandidates f a r :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hcap, le_rfl⟩, Or.inl hy⟩
  have hmax :
      min (2 * a) r ≤ pinnedGoodPartitionNext f a r ha := by
    unfold pinnedGoodPartitionNext
    exact Finset.le_max' (pinnedGoodPartitionCandidates f a r)
      (min (2 * a) r) hmem
  have hupper :
      pinnedGoodPartitionNext f a r ha ≤ min (2 * a) r :=
    Nat.le_min.mpr ⟨hb.2.1, hb.2.2⟩
  exact le_antisymm hupper hmax

/-- Once a yellow interval has been chosen, maximality forces
its right endpoint to be the entire admissible doubling cap.
Stull, Lemma 27, two-step doubling, yellow case. -/
private theorem pinnedGoodPartitionNext_yellow_cap
    (f : ℕ → ℝ) (a r : ℕ) (ha : 1 ≤ a ∧ a < r)
    (hy : PinnedDistanceYellowInterval f a
      (pinnedGoodPartitionNext f a r ha)) :
    pinnedGoodPartitionNext f a r ha = min (2 * a) r := by
  let b := pinnedGoodPartitionNext f a r ha
  let q := min (2 * a) r
  have hb := pinnedGoodPartitionNext_bounds f a r ha
  have hbq : b ≤ q := by
    dsimp only [b, q]
    omega
  by_contra hneq
  have hshort : b < q := by omega
  have hbnext : b + 1 ≤ q := by omega
  have hYellow := (pinnedGoodPartitionYellow_height f a b).1 hy
  have hcol :
      PinnedDistanceYellowInterval f a (b + 1) ∨
        PinnedDistanceTealInterval f a (b + 1) := by
    by_cases hval :
        pinnedGoodPartitionHeight f a ≤ pinnedGoodPartitionHeight f (b + 1)
    · left
      apply (pinnedGoodPartitionYellow_height f a (b + 1)).2
      refine ⟨by omega, ?_⟩
      intro s has hsb
      by_cases hs : s ≤ b
      · exact hYellow.2 s has hs
      · have heq : s = b + 1 := by omega
        simpa only [heq] using hval
    · right
      apply (pinnedGoodPartitionTeal_height f a (b + 1)).2
      refine ⟨by omega, ?_⟩
      intro s has hsb
      by_cases hs : s ≤ b
      · exact (le_of_lt (lt_of_not_ge hval)).trans
          (hYellow.2 s has hs)
      · have heq : s = b + 1 := by omega
        simp only [heq, le_refl]
  have hmem : b + 1 ∈ pinnedGoodPartitionCandidates f a r :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hbnext⟩, hcol⟩
  have hmax :
      b + 1 ≤ pinnedGoodPartitionNext f a r ha :=
    Finset.le_max' _ _ hmem
  dsimp only [b] at hmax
  omega

/-- When a maximal short step is teal rather than yellow, the
adjusted profile cannot return to or below its selected minimum
before the original doubling cap. A least-counterexample argument
therefore makes the interval from the chosen endpoint to the cap
yellow. Stull, Lemma 27, two-step doubling, teal case. -/
private theorem pinnedGoodPartitionNext_teal_cap_yellow
    (f : ℕ → ℝ) (a b r : ℕ)
    (ha : 1 ≤ a ∧ a < r)
    (hnext : b = pinnedGoodPartitionNext f a r ha)
    (ht : PinnedDistanceTealInterval f a b)
    (hshort : b < min (2 * a) r) :
    PinnedDistanceYellowInterval f b (min (2 * a) r) := by
  let q := min (2 * a) r
  have hb := pinnedGoodPartitionNext_bounds f a r ha
  have hab : a < b := by rw [hnext]; exact hb.1
  have htHeight := (pinnedGoodPartitionTeal_height f a b).1 ht
  apply (pinnedGoodPartitionYellow_height f b q).2
  refine ⟨by omega, ?_⟩
  intro s hbs hsq
  by_contra hnot
  have hsLow :
      pinnedGoodPartitionHeight f s < pinnedGoodPartitionHeight f b :=
    lt_of_not_ge hnot
  have hbsStrict : b < s := by
    by_contra hle
    have heq : s = b := by omega
    subst s
    exact (lt_irrefl _) hsLow
  let P : ℕ → Prop := fun u =>
    b < u ∧ u ≤ q ∧
      pinnedGoodPartitionHeight f u ≤ pinnedGoodPartitionHeight f b
  have hP : ∃ u : ℕ, P u :=
    ⟨s, hbsStrict, hsq, hsLow.le⟩
  let u : ℕ := Nat.find hP
  have hu : b < u ∧ u ≤ q ∧
      pinnedGoodPartitionHeight f u ≤ pinnedGoodPartitionHeight f b := by
    exact Nat.find_spec hP
  have hTeal : PinnedDistanceTealInterval f a u := by
    apply (pinnedGoodPartitionTeal_height f a u).2
    refine ⟨by omega, ?_⟩
    intro v hav hvu
    by_cases hvb : v ≤ b
    · exact hu.2.2.trans (htHeight.2 v hav hvb)
    · by_cases hvu : v = u
      · subst v
        exact le_rfl
      · have hvlt : v < u := by omega
        have hnotP : ¬ P v := Nat.find_min hP hvlt
        have hgreater :
            pinnedGoodPartitionHeight f b <
              pinnedGoodPartitionHeight f v := by
          by_contra hnotgreater
          apply hnotP
          refine ⟨by omega, by omega, ?_⟩
          exact le_of_not_gt hnotgreater
        exact hu.2.2.trans hgreater.le
  have hmem : u ∈ pinnedGoodPartitionCandidates f a r :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by
          change u ≤ min (2 * a) r
          exact hu.2.1⟩, Or.inr hTeal⟩
  have hmax : u ≤ pinnedGoodPartitionNext f a r ha :=
    Finset.le_max' _ _ hmem
  rw [← hnext] at hmax
  omega

/-- Two successive greedy steps reach the original doubling cap
or the terminal precision, whichever comes first. The terminal
minimum cannot be omitted.
Stull, Lemma 27, two-step doubling with terminal endpoint. -/
theorem pinnedGoodPartitionNext_two_step
    (f : ℕ → ℝ) (a b r : ℕ)
    (ha : 1 ≤ a ∧ a < r) (hb : 1 ≤ b ∧ b < r)
    (hnext : b = pinnedGoodPartitionNext f a r ha) :
    min (2 * a) r ≤ pinnedGoodPartitionNext f b r hb := by
  have hab := pinnedGoodPartitionNext_bounds f a r ha
  have hab' : a < b ∧ b ≤ 2 * a ∧ b ≤ r := by
    rw [hnext]
    exact hab
  have hcolor :
      PinnedDistanceYellowInterval f a b ∨
        PinnedDistanceTealInterval f a b := by
    have h := (Finset.mem_filter.mp
      (pinnedGoodPartitionNext_mem f a r ha)).2
    simpa only [← hnext] using h
  by_cases hcap : b = min (2 * a) r
  · have hbc := (pinnedGoodPartitionNext_bounds f b r hb).1
    omega
  · have hshort : b < min (2 * a) r := by omega
    have ht : PinnedDistanceTealInterval f a b := by
      rcases hcolor with hy | ht
      · have hy' : PinnedDistanceYellowInterval f a
            (pinnedGoodPartitionNext f a r ha) := by
          simpa only [hnext] using hy
        have hreach :=
          pinnedGoodPartitionNext_yellow_cap f a r ha hy'
        omega
      · exact ht
    have hYellow :=
      pinnedGoodPartitionNext_teal_cap_yellow f a b r ha
        hnext ht hshort
    have hcapB : min (2 * a) r ≤ min (2 * b) r := by omega
    have hmem :
        min (2 * a) r ∈ pinnedGoodPartitionCandidates f b r :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hcapB⟩,
          Or.inl hYellow⟩
    exact Finset.le_max' _ _ hmem

/-- Continue the greedy endpoint at the terminal precision by a
stationary step. Stull, Lemma 27, finite greedy iteration. -/
def pinnedGoodPartitionAdvance
    (f : ℕ → ℝ) (r a : ℕ) : ℕ :=
  if h : 1 ≤ a ∧ a < r then pinnedGoodPartitionNext f a r h else a

/-- The greedy endpoint sequence, starting at precision one and
iterating the maximal coloured step. After the terminal precision
the sequence is stationary. Stull, Lemma 27. -/
def pinnedGoodPartitionEndpoint
    (f : ℕ → ℝ) (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => pinnedGoodPartitionAdvance f r
      (pinnedGoodPartitionEndpoint f r i)

/-- The first endpoint is precision one. Stull, Lemma 27. -/
@[simp] theorem pinnedGoodPartitionEndpoint_zero
    (f : ℕ → ℝ) (r : ℕ) :
    pinnedGoodPartitionEndpoint f r 0 = 1 := rfl

/-- The next endpoint is obtained by the greedy step.
Stull, Lemma 27. -/
@[simp] theorem pinnedGoodPartitionEndpoint_succ
    (f : ℕ → ℝ) (r i : ℕ) :
    pinnedGoodPartitionEndpoint f r (i + 1) =
      pinnedGoodPartitionAdvance f r
        (pinnedGoodPartitionEndpoint f r i) := rfl

/-- A nonterminal step increases the endpoint, while every step
stays between its starting point and the terminal precision.
Stull, Lemma 27, properties G1–G2. -/
private theorem pinnedGoodPartitionAdvance_bounds
    (f : ℕ → ℝ) (r a : ℕ) (ha : 1 ≤ a) (har : a ≤ r) :
    a ≤ pinnedGoodPartitionAdvance f r a ∧
      pinnedGoodPartitionAdvance f r a ≤ r ∧
      (a < r → a < pinnedGoodPartitionAdvance f r a) := by
  by_cases h : a < r
  · have hvalid : 1 ≤ a ∧ a < r := ⟨ha, h⟩
    have hnext :
        pinnedGoodPartitionAdvance f r a =
          pinnedGoodPartitionNext f a r hvalid := by
      simp only [pinnedGoodPartitionAdvance, dite_eq_left hvalid]
    rw [hnext]
    have hbound := pinnedGoodPartitionNext_bounds f a r hvalid
    exact ⟨hbound.1.le, hbound.2.2, fun _ => hbound.1⟩
  · have heq : a = r := by omega
    simp [pinnedGoodPartitionAdvance, heq]

/-- Iterated endpoints stay within the positive terminal interval.
Stull, Lemma 27, greedy termination. -/
theorem pinnedGoodPartitionEndpoint_bounds
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∀ i : ℕ, 1 ≤ pinnedGoodPartitionEndpoint f r i ∧
      pinnedGoodPartitionEndpoint f r i ≤ r := by
  intro i
  induction i with
  | zero =>
      simp only [pinnedGoodPartitionEndpoint_zero]
      omega
  | succ i ih =>
      have hstep :=
        pinnedGoodPartitionAdvance_bounds f r
          (pinnedGoodPartitionEndpoint f r i) ih.1 ih.2
      rw [pinnedGoodPartitionEndpoint_succ]
      constructor
      · exact ih.1.trans hstep.1
      · exact hstep.2.1

/-- Before reaching the terminal endpoint, each greedy step
increases the precision by at least one. Consequently iteration
reaches r in at most r steps. Stull, Lemma 27. -/
private theorem pinnedGoodPartitionEndpoint_min_lower
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∀ i : ℕ,
      min (i + 1) r ≤ pinnedGoodPartitionEndpoint f r i := by
  intro i
  induction i with
  | zero =>
      simp only [pinnedGoodPartitionEndpoint_zero]
      omega
  | succ i ih =>
      have hbounds := pinnedGoodPartitionEndpoint_bounds f r hr i
      have hstep :=
        pinnedGoodPartitionAdvance_bounds f r
          (pinnedGoodPartitionEndpoint f r i)
          hbounds.1 hbounds.2
      rw [pinnedGoodPartitionEndpoint_succ]
      by_cases hlt : pinnedGoodPartitionEndpoint f r i < r
      · have hgrow := hstep.2.2 hlt
        omega
      · have heq : pinnedGoodPartitionEndpoint f r i = r := by
          omega
        have hfix :
            pinnedGoodPartitionAdvance f r
                (pinnedGoodPartitionEndpoint f r i) = r := by
          simp [pinnedGoodPartitionAdvance, heq]
        rw [hfix]
        omega

/-- The terminal precision is attained by the greedy endpoint
sequence at a finite index. Stull, Lemma 27. -/
private theorem pinnedGoodPartitionEndpoint_at_r
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    pinnedGoodPartitionEndpoint f r r = r := by
  have hlow := pinnedGoodPartitionEndpoint_min_lower f r hr r
  have hhigh := (pinnedGoodPartitionEndpoint_bounds f r hr r).2
  omega

/-- The endpoint sequence attains the terminal scale at some
natural-number index. The predicate searched is indexed by the
position of the endpoint, not its value.
Stull, Lemma 27, greedy termination. -/
private theorem pinnedGoodPartitionEndpoint_reaches
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ i : ℕ, pinnedGoodPartitionEndpoint f r i = r :=
  ⟨r, pinnedGoodPartitionEndpoint_at_r f r hr⟩

/-- The piece count is the least index at which the greedy endpoint
sequence reaches r. Thus the function includes precisely m pieces
before its first terminal endpoint.
Stull, Lemma 27, integer greedy partition. -/
noncomputable def pinnedGoodPartitionPieceCount
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) : ℕ :=
  Nat.find (pinnedGoodPartitionEndpoint_reaches f r hr)

/-- At the piece-count index the endpoint is r.
Stull, Lemma 27, terminal endpoint. -/
theorem pinnedGoodPartitionEndpoint_last
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    pinnedGoodPartitionEndpoint f r
      (pinnedGoodPartitionPieceCount f r hr) = r := by
  unfold pinnedGoodPartitionPieceCount
  exact Nat.find_spec (pinnedGoodPartitionEndpoint_reaches f r hr)

/-- Every endpoint before the piece-count index is strictly
smaller than r. Stull, Lemma 27, minimal termination index. -/
theorem pinnedGoodPartitionEndpoint_before_last
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (i : ℕ) (hi : i < pinnedGoodPartitionPieceCount f r hr) :
    pinnedGoodPartitionEndpoint f r i < r := by
  have hnot :
      pinnedGoodPartitionEndpoint f r i ≠ r := by
    have hi' :
        i < Nat.find (pinnedGoodPartitionEndpoint_reaches f r hr) := by
      simpa only [pinnedGoodPartitionPieceCount] using hi
    exact Nat.find_min (pinnedGoodPartitionEndpoint_reaches f r hr) hi'
  have hle := (pinnedGoodPartitionEndpoint_bounds f r hr i).2
  omega

/-- Every nonterminal endpoint is followed by its actual maximal
coloured successor. Stull, Lemma 27, G1–G2. -/
private theorem pinnedGoodPartitionEndpoint_next
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (i : ℕ) (hi : i < pinnedGoodPartitionPieceCount f r hr) :
    pinnedGoodPartitionEndpoint f r (i + 1) =
      pinnedGoodPartitionNext f (pinnedGoodPartitionEndpoint f r i) r
        ⟨(pinnedGoodPartitionEndpoint_bounds f r hr i).1,
          pinnedGoodPartitionEndpoint_before_last f r hr i hi⟩ := by
  rw [pinnedGoodPartitionEndpoint_succ]
  simp [pinnedGoodPartitionAdvance,
    (pinnedGoodPartitionEndpoint_bounds f r hr i).1,
    pinnedGoodPartitionEndpoint_before_last f r hr i hi]

/-- Every piece is yellow or teal and strictly increases, with
right endpoint at most twice the left endpoint and at most r.
Stull, Lemma 27, G1–G2. -/
theorem pinnedGoodPartitionEndpoint_step
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (i : ℕ) (hi : i < pinnedGoodPartitionPieceCount f r hr) :
    (PinnedDistanceYellowInterval f
        (pinnedGoodPartitionEndpoint f r i)
        (pinnedGoodPartitionEndpoint f r (i + 1)) ∨
      PinnedDistanceTealInterval f
        (pinnedGoodPartitionEndpoint f r i)
        (pinnedGoodPartitionEndpoint f r (i + 1))) ∧
    pinnedGoodPartitionEndpoint f r i <
      pinnedGoodPartitionEndpoint f r (i + 1) ∧
    pinnedGoodPartitionEndpoint f r (i + 1) ≤
      2 * pinnedGoodPartitionEndpoint f r i ∧
    pinnedGoodPartitionEndpoint f r (i + 1) ≤ r := by
  have hnext := pinnedGoodPartitionEndpoint_next f r hr i hi
  have hpos := (pinnedGoodPartitionEndpoint_bounds f r hr i).1
  have hlt := pinnedGoodPartitionEndpoint_before_last f r hr i hi
  have hcol :=
    (Finset.mem_filter.mp
      (pinnedGoodPartitionNext_mem f
        (pinnedGoodPartitionEndpoint f r i) r ⟨hpos, hlt⟩)).2
  have hb :=
    pinnedGoodPartitionNext_bounds f
      (pinnedGoodPartitionEndpoint f r i) r ⟨hpos, hlt⟩
  rw [hnext]
  exact ⟨hcol, hb.1, hb.2.1, hb.2.2⟩

/-- Two successive greedy steps reach at least the terminal-capped
doubling target. There is no monotonicity hypothesis on f.
Stull, Lemma 27, terminal-capped G3. -/
theorem pinnedGoodPartitionEndpoint_two_step
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (i : ℕ)
    (hi : i + 2 ≤ pinnedGoodPartitionPieceCount f r hr) :
    min (2 * pinnedGoodPartitionEndpoint f r i) r ≤
      pinnedGoodPartitionEndpoint f r (i + 2) := by
  have hi0 : i < pinnedGoodPartitionPieceCount f r hr := by omega
  have hi1 : i + 1 < pinnedGoodPartitionPieceCount f r hr := by omega
  have hn0 := pinnedGoodPartitionEndpoint_next f r hr i hi0
  have hn1 := pinnedGoodPartitionEndpoint_next f r hr (i + 1) hi1
  have hpos0 := (pinnedGoodPartitionEndpoint_bounds f r hr i).1
  have hpos1 := (pinnedGoodPartitionEndpoint_bounds f r hr (i + 1)).1
  have hlt0 := pinnedGoodPartitionEndpoint_before_last f r hr i hi0
  have hlt1 := pinnedGoodPartitionEndpoint_before_last f r hr (i + 1) hi1
  have htwostep :=
    pinnedGoodPartitionNext_two_step f
      (pinnedGoodPartitionEndpoint f r i)
      (pinnedGoodPartitionEndpoint f r (i + 1)) r
      ⟨hpos0, hlt0⟩ ⟨hpos1, hlt1⟩ hn0
  have hsuccessor :
      min (2 * pinnedGoodPartitionEndpoint f r i) r ≤
        pinnedGoodPartitionEndpoint f r ((i + 1) + 1) := by
    rw [hn1]
    exact htwostep
  have hiadd : (i + 1) + 1 = i + 2 := by omega
  rw [hiadd] at hsuccessor
  exact hsuccessor

/-- Every two-step pair whose second endpoint remains strictly
before r has the ordinary factor-two growth. Only the terminal
pair can escape this inequality.
Stull, Lemma 27, interior G3. -/
theorem pinnedGoodPartitionEndpoint_double_interior
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (i : ℕ)
    (hi : i + 2 < pinnedGoodPartitionPieceCount f r hr) :
    2 * pinnedGoodPartitionEndpoint f r i ≤
      pinnedGoodPartitionEndpoint f r (i + 2) := by
  have hmin := pinnedGoodPartitionEndpoint_two_step f r hr i (by omega)
  have hlt :=
    pinnedGoodPartitionEndpoint_before_last f r hr (i + 2) hi
  by_cases hcap : 2 * pinnedGoodPartitionEndpoint f r i ≤ r
  · simpa only [min_eq_left hcap] using hmin
  · have hcap' : r ≤ 2 * pinnedGoodPartitionEndpoint f r i :=
      Nat.le_of_lt (lt_of_not_ge hcap)
    rw [min_eq_right hcap'] at hmin
    omega

/-- All nonterminal endpoint indices grow at least as powers of
two, using strict growth for the first step and two-step doubling
for subsequent steps. Stull, Lemma 27, piece count. -/
private theorem pinnedGoodPartitionEndpoint_pow_lower
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (i : ℕ) (hi : i < pinnedGoodPartitionPieceCount f r hr) :
    (2 : ℕ) ^ ((i + 1) / 2) ≤
      pinnedGoodPartitionEndpoint f r i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
      by_cases h0 : i = 0
      · subst i
        simp
      by_cases h1 : i = 1
      · subst i
        have hzero : 0 < pinnedGoodPartitionPieceCount f r hr := by omega
        have hb := (pinnedGoodPartitionEndpoint_step f r hr 0 hzero).2.1
        have hroot : pinnedGoodPartitionEndpoint f r 0 = 1 := rfl
        norm_num at hb ⊢
        omega
      have hi2 : 2 ≤ i := by omega
      have hpre := ih (i - 2) (by omega) (by omega)
      have hdouble :=
        pinnedGoodPartitionEndpoint_double_interior f r hr (i - 2)
          (by omega)
      have hid : i - 2 + 2 = i := by omega
      rw [hid] at hdouble
      have hexp : (i + 1) / 2 = (i - 2 + 1) / 2 + 1 := by omega
      rw [hexp, pow_succ]
      omega

/-- The greedy piece count remains at most twice the binary integer
logarithm plus one. Terminal saturation does not alter the bound.
Stull, Lemma 27, piece count. -/
theorem pinnedGoodPartitionPieceCount_log_bound
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    pinnedGoodPartitionPieceCount f r hr ≤
      2 * Nat.log 2 r + 1 := by
  by_contra hfalse
  have hi :
      2 * Nat.log 2 r + 1 <
        pinnedGoodPartitionPieceCount f r hr := by omega
  have hpow :=
    pinnedGoodPartitionEndpoint_pow_lower f r hr
      (2 * Nat.log 2 r + 1) hi
  have hexp :
      (2 * Nat.log 2 r + 1 + 1) / 2 =
        Nat.log 2 r + 1 := by omega
  rw [hexp] at hpow
  have hlt :=
    pinnedGoodPartitionEndpoint_before_last f r hr
      (2 * Nat.log 2 r + 1) hi
  have hrpos : r ≠ 0 := by omega
  have hrpow : r < 2 ^ (Nat.log 2 r + 1) :=
    (Nat.log_lt_iff_lt_pow
      (by norm_num : 1 < (2 : ℕ)) hrpos).mp
      (Nat.lt_succ_self (Nat.log 2 r))
  omega

/-- The sum of the right endpoints of the first k pieces.
Stull, Lemma 27, error summation. -/
def pinnedGoodPartitionEndpointCost
    (f : ℕ → ℝ) (r k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, pinnedGoodPartitionEndpoint f r (i + 1)

/-- One further greedy endpoint adds its value to the endpoint
sum. Stull, Lemma 27, finite summation. -/
private theorem pinnedGoodPartitionEndpointCost_succ
    (f : ℕ → ℝ) (r k : ℕ) :
    pinnedGoodPartitionEndpointCost f r (k + 1) =
      pinnedGoodPartitionEndpointCost f r k +
        pinnedGoodPartitionEndpoint f r (k + 1) := by
  simp [pinnedGoodPartitionEndpointCost, Finset.sum_range_succ]

/-- Two further endpoints add the two consecutive endpoint values.
Stull, Lemma 27, finite summation. -/
private theorem pinnedGoodPartitionEndpointCost_two
    (f : ℕ → ℝ) (r k : ℕ) :
    pinnedGoodPartitionEndpointCost f r (k + 2) =
      pinnedGoodPartitionEndpointCost f r k +
        pinnedGoodPartitionEndpoint f r (k + 1) +
        pinnedGoodPartitionEndpoint f r (k + 2) := by
  have h1 := pinnedGoodPartitionEndpointCost_succ f r (k + 1)
  have h2 := pinnedGoodPartitionEndpointCost_succ f r k
  have hk : k + 1 + 1 = k + 2 := by omega
  rw [hk] at h1
  rw [h2] at h1
  exact h1

/-- Before the terminal piece, the endpoint sum is bounded by
twice the last two endpoint values. This follows from the
two-step geometric growth in the two parity classes.
Stull, Lemma 27, summation estimate. -/
private theorem pinnedGoodPartitionEndpointCost_interior
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (k : ℕ) (hk : k < pinnedGoodPartitionPieceCount f r hr) :
    pinnedGoodPartitionEndpointCost f r k ≤
      2 * (pinnedGoodPartitionEndpoint f r (k - 1) +
        pinnedGoodPartitionEndpoint f r k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases h0 : k = 0
      · subst k
        simp [pinnedGoodPartitionEndpointCost]
      by_cases h1 : k = 1
      · subst k
        rw [pinnedGoodPartitionEndpointCost_succ]
        simp [pinnedGoodPartitionEndpointCost]
        omega
      by_cases h2 : k = 2
      · subst k
        have hcost0 : pinnedGoodPartitionEndpointCost f r 0 = 0 := by
          simp [pinnedGoodPartitionEndpointCost]
        have hsum :
            pinnedGoodPartitionEndpointCost f r 2 =
              pinnedGoodPartitionEndpoint f r 1 +
                pinnedGoodPartitionEndpoint f r 2 := by
          simpa only [hcost0, Nat.zero_add] using
            (pinnedGoodPartitionEndpointCost_two f r 0)
        rw [hsum]
        have hidx : (2 - 1 : ℕ) = 1 := by omega
        rw [hidx]
        omega
      have hk3 : 3 ≤ k := by omega
      have hprevious := ih (k - 2) (by omega) (by omega)
      have hdouble1 :=
        pinnedGoodPartitionEndpoint_double_interior f r hr
          (k - 3) (by omega)
      have hdouble2 :=
        pinnedGoodPartitionEndpoint_double_interior f r hr
          (k - 2) (by omega)
      have hcost := pinnedGoodPartitionEndpointCost_two f r (k - 2)
      have hidx1 : k - 3 + 2 = k - 1 := by omega
      have hidx2 : k - 2 + 2 = k := by omega
      have hidx3 : k - 2 + 1 = k - 1 := by omega
      have hidx4 : (k - 2) - 1 = k - 3 := by omega
      rw [hidx1] at hdouble1
      rw [hidx2] at hdouble2 hcost
      rw [hidx3] at hcost
      rw [hidx4] at hprevious
      omega

/-- The endpoint sum has the terminal-uniform estimate 5r.
The stronger coefficient 4 is false for the integer greedy rule.
Stull, Lemma 27, endpoint summation. -/
theorem pinnedGoodPartitionEndpointCost_le_five
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    pinnedGoodPartitionEndpointCost f r
        (pinnedGoodPartitionPieceCount f r hr) ≤ 5 * r := by
  let m := pinnedGoodPartitionPieceCount f r hr
  by_cases hm : m = 0
  · simp [m, hm, pinnedGoodPartitionEndpointCost]
  have hbefore : m - 1 < m := by omega
  have hprefix :=
    pinnedGoodPartitionEndpointCost_interior f r hr (m - 1) hbefore
  have hlast := pinnedGoodPartitionEndpoint_last f r hr
  have hbeforeBound :=
    (pinnedGoodPartitionEndpoint_bounds f r hr (m - 1)).2
  have hpreviousBound :=
    (pinnedGoodPartitionEndpoint_bounds f r hr ((m - 1) - 1)).2
  have hsum := pinnedGoodPartitionEndpointCost_succ f r (m - 1)
  have hsuc : m - 1 + 1 = m := by omega
  rw [hsuc] at hsum
  dsimp only [m] at *
  omega

/-- Every logarithmic endpoint charge is at most the logarithm
of the terminal precision, so their sum has the usual
piece-count factor. Stull, Lemma 27, coding overhead. -/
theorem pinnedGoodPartitionEndpoint_log_sum
    (f : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ Finset.range (pinnedGoodPartitionPieceCount f r hr),
        Real.logb 2
          ((pinnedGoodPartitionEndpoint f r (i + 1) : ℝ) + 2)) ≤
      (pinnedGoodPartitionPieceCount f r hr : ℝ) *
        Real.logb 2 ((r : ℝ) + 2) := by
  have hterm (i : ℕ)
      (hi : i ∈ Finset.range (pinnedGoodPartitionPieceCount f r hr)) :
      Real.logb 2
          ((pinnedGoodPartitionEndpoint f r (i + 1) : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    have hle :=
      (pinnedGoodPartitionEndpoint_bounds f r hr (i + 1)).2
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hleReal :
        (pinnedGoodPartitionEndpoint f r (i + 1) : ℝ) ≤
          (r : ℝ) := by exact_mod_cast hle
    linarith only [hleReal]
  calc
    (∑ i ∈ Finset.range (pinnedGoodPartitionPieceCount f r hr),
        Real.logb 2
          ((pinnedGoodPartitionEndpoint f r (i + 1) : ℝ) + 2)) ≤
        ∑ _i ∈ Finset.range (pinnedGoodPartitionPieceCount f r hr),
          Real.logb 2 ((r : ℝ) + 2) := by
            apply Finset.sum_le_sum
            intro i hi
            exact hterm i hi
    _ = (pinnedGoodPartitionPieceCount f r hr : ℝ) *
          Real.logb 2 ((r : ℝ) + 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]

/-- A sparse alternating adjusted profile with dips at precisions
five, eleven, and twenty-three. Its increments are zero, one,
or two, so it is a monotone integer-valued example.
Stull, Lemma 27, terminal-endpoint obstruction. -/
def pinnedGoodPartitionSparseProfile (n : ℕ) : ℝ :=
  if n = 5 ∨ n = 11 ∨ n = 23 then (n : ℝ) - 1 else (n : ℝ)

/-- The adjusted profile of the sparse example takes values zero
and minus one. Stull, Lemma 27, integer counterexample. -/
private theorem pinnedGoodPartitionSparse_height (n : ℕ) :
    pinnedGoodPartitionHeight pinnedGoodPartitionSparseProfile n =
      if n = 5 ∨ n = 11 ∨ n = 23 then (-1 : ℝ) else 0 := by
  simp only [pinnedGoodPartitionHeight, pinnedGoodPartitionSparseProfile]
  split_ifs <;> ring

/-- Every adjusted value of the sparse profile is at least minus
one. Stull, Lemma 27, integer counterexample. -/
private theorem pinnedGoodPartitionSparse_height_lower (n : ℕ) :
    (-1 : ℝ) ≤
      pinnedGoodPartitionHeight pinnedGoodPartitionSparseProfile n := by
  rw [pinnedGoodPartitionSparse_height]
  split_ifs <;> norm_num

/-- A short greedy step is forced by an adjusted-profile valley
whose immediate successor is the unique minimum before the
doubling cap. Stull, Lemma 27, maximality. -/
private theorem pinnedGoodPartitionNext_valley
    (f : ℕ → ℝ) (a r : ℕ) (ha : 1 ≤ a ∧ a < r)
    (hstart : pinnedGoodPartitionHeight f a = 0)
    (hvalley : pinnedGoodPartitionHeight f (a + 1) = -1)
    (hrest : ∀ s : ℕ, a + 1 < s → s ≤ min (2 * a) r →
      pinnedGoodPartitionHeight f s = 0) :
    pinnedGoodPartitionNext f a r ha = a + 1 := by
  let b := pinnedGoodPartitionNext f a r ha
  have hb := pinnedGoodPartitionNext_bounds f a r ha
  have hlow : a + 1 ≤ b := by dsimp only [b]; omega
  have hupper : b ≤ min (2 * a) r := by dsimp only [b]; omega
  by_contra hneq
  have hstrict : a + 1 < b := by omega
  have hbheight : pinnedGoodPartitionHeight f b = 0 :=
    hrest b hstrict hupper
  have hcolor :
      PinnedDistanceYellowInterval f a b ∨
        PinnedDistanceTealInterval f a b := by
    have h := (Finset.mem_filter.mp
      (pinnedGoodPartitionNext_mem f a r ha)).2
    exact h
  rcases hcolor with hy | ht
  · have hh :=
      ((pinnedGoodPartitionYellow_height f a b).1 hy).2
        (a + 1) (by omega) (by omega)
    rw [hstart, hvalley] at hh
    norm_num at hh
  · have hh :=
      ((pinnedGoodPartitionTeal_height f a b).1 ht).2
        (a + 1) (by omega) (by omega)
    rw [hbheight, hvalley] at hh
    norm_num at hh

/-- The sparse profile has its indicated zero heights away from
the three dips. Stull, Lemma 27, integer counterexample. -/
private theorem pinnedGoodPartitionSparse_height_zero
    (n : ℕ) (h5 : n ≠ 5) (h11 : n ≠ 11) (h23 : n ≠ 23) :
    pinnedGoodPartitionHeight pinnedGoodPartitionSparseProfile n = 0 := by
  rw [pinnedGoodPartitionSparse_height]
  simp [h5, h11, h23]

/-- A sparse-profile interval starting at adjusted height minus
one is yellow. Stull, Lemma 27. -/
private theorem pinnedGoodPartitionSparse_yellow
    (a b : ℕ) (hab : a ≤ b)
    (ha : pinnedGoodPartitionHeight pinnedGoodPartitionSparseProfile a = -1) :
    PinnedDistanceYellowInterval pinnedGoodPartitionSparseProfile a b := by
  apply (pinnedGoodPartitionYellow_height _ a b).2
  refine ⟨hab, ?_⟩
  intro s has hsb
  rw [ha]
  exact pinnedGoodPartitionSparse_height_lower s

/-- The sparse example begins with greedy endpoints one, two and
four. Stull, Lemma 27, integer counterexample. -/
private theorem pinnedGoodPartitionSparse_initial :
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 1 24
        (by norm_num) = 2 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 2 24
        (by norm_num) = 4 := by
  constructor
  · have hb := pinnedGoodPartitionNext_bounds
      pinnedGoodPartitionSparseProfile 1 24 (by norm_num)
    omega
  · apply pinnedGoodPartitionNext_eq_cap
    apply (pinnedGoodPartitionYellow_height _ 2 4).2
    refine ⟨by omega, ?_⟩
    intro s hs hsb
    have h2 := pinnedGoodPartitionSparse_height_zero 2
      (by omega) (by omega) (by omega)
    have hS := pinnedGoodPartitionSparse_height_zero s
      (by omega) (by omega) (by omega)
    rw [h2, hS]

/-- The sparse example's short step from four to five occurs
at both terminal precisions six and twenty-four.
Stull, Lemma 27, counterexamples. -/
private theorem pinnedGoodPartitionSparse_four_five (r : ℕ)
    (hr : r = 6 ∨ r = 24) :
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 4 r
      (by rcases hr with rfl | rfl <;> norm_num) = 5 := by
  apply pinnedGoodPartitionNext_valley
  · exact pinnedGoodPartitionSparse_height_zero 4
      (by omega) (by omega) (by omega)
  · simp [pinnedGoodPartitionSparse_height]
  · intro s hs hcap
    have h6 : s ≤ 8 := by omega
    exact pinnedGoodPartitionSparse_height_zero s
      (by omega) (by omega) (by omega)

/-- The sparse-profile terminal precision six has the greedy
endpoints one, two, four, five, six.
Stull, Lemma 27, terminal-cap counterexample. -/
private theorem pinnedGoodPartitionSparse_six_steps :
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 1 6
        (by norm_num) = 2 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 2 6
        (by norm_num) = 4 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 4 6
        (by norm_num) = 5 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 5 6
        (by norm_num) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb := pinnedGoodPartitionNext_bounds
      pinnedGoodPartitionSparseProfile 1 6 (by norm_num)
    omega
  · apply pinnedGoodPartitionNext_eq_cap
    apply (pinnedGoodPartitionYellow_height _ 2 4).2
    refine ⟨by omega, ?_⟩
    intro s hs hsb
    have h2 := pinnedGoodPartitionSparse_height_zero 2
      (by omega) (by omega) (by omega)
    have hS := pinnedGoodPartitionSparse_height_zero s
      (by omega) (by omega) (by omega)
    rw [h2, hS]
  · exact pinnedGoodPartitionSparse_four_five 6 (Or.inl rfl)
  · apply pinnedGoodPartitionNext_eq_cap
    apply pinnedGoodPartitionSparse_yellow
    · omega
    · simp [pinnedGoodPartitionSparse_height]

/-- The sparse profile has the indicated greedy transitions up to
the terminal precision twenty-four.
Stull, Lemma 27, endpoint summation counterexample. -/
private theorem pinnedGoodPartitionSparse_twentyfour_steps :
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 1 24
        (by norm_num) = 2 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 2 24
        (by norm_num) = 4 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 4 24
        (by norm_num) = 5 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 5 24
        (by norm_num) = 10 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 10 24
        (by norm_num) = 11 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 11 24
        (by norm_num) = 22 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 22 24
        (by norm_num) = 23 ∧
    pinnedGoodPartitionNext pinnedGoodPartitionSparseProfile 23 24
        (by norm_num) = 24 := by
  refine ⟨(pinnedGoodPartitionSparse_initial).1,
    (pinnedGoodPartitionSparse_initial).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pinnedGoodPartitionSparse_four_five 24 (Or.inr rfl)
  · apply pinnedGoodPartitionNext_eq_cap
    apply pinnedGoodPartitionSparse_yellow
    · omega
    · simp [pinnedGoodPartitionSparse_height]
  · apply pinnedGoodPartitionNext_valley
    · exact pinnedGoodPartitionSparse_height_zero 10
        (by omega) (by omega) (by omega)
    · simp [pinnedGoodPartitionSparse_height]
    · intro s hs hcap
      exact pinnedGoodPartitionSparse_height_zero s
        (by omega) (by omega) (by omega)
  · apply pinnedGoodPartitionNext_eq_cap
    apply pinnedGoodPartitionSparse_yellow
    · omega
    · simp [pinnedGoodPartitionSparse_height]
  · apply pinnedGoodPartitionNext_valley
    · exact pinnedGoodPartitionSparse_height_zero 22
        (by omega) (by omega) (by omega)
    · simp [pinnedGoodPartitionSparse_height]
    · intro s hs hcap
      exact pinnedGoodPartitionSparse_height_zero s
        (by omega) (by omega) (by omega)
  · apply pinnedGoodPartitionNext_eq_cap
    apply pinnedGoodPartitionSparse_yellow
    · omega
    · simp [pinnedGoodPartitionSparse_height]

/-- If an explicit maximal coloured step is known, it computes
the corresponding next endpoint in the iteration.
Stull, Lemma 27, endpoint sequence. -/
private theorem pinnedGoodPartitionEndpoint_of_step
    (f : ℕ → ℝ) (r i a b : ℕ)
    (ha : pinnedGoodPartitionEndpoint f r i = a)
    (hvalid : 1 ≤ a ∧ a < r)
    (hnext : pinnedGoodPartitionNext f a r hvalid = b) :
    pinnedGoodPartitionEndpoint f r (i + 1) = b := by
  rw [pinnedGoodPartitionEndpoint_succ, ha]
  simp only [pinnedGoodPartitionAdvance, dite_eq_left hvalid]
  exact hnext

/-- The sparse profile has the displayed terminal-cap endpoints,
and hence violates untruncated two-step doubling.
Stull, Lemma 27, terminal integer example. -/
theorem pinnedGoodPartitionSparse_terminal_counterexample :
    pinnedGoodPartitionEndpoint pinnedGoodPartitionSparseProfile 6 2 = 4 ∧
    pinnedGoodPartitionEndpoint pinnedGoodPartitionSparseProfile 6 4 = 6 ∧
    pinnedGoodPartitionEndpoint pinnedGoodPartitionSparseProfile 6 4 <
      2 * pinnedGoodPartitionEndpoint pinnedGoodPartitionSparseProfile 6 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := pinnedGoodPartitionSparse_six_steps
  have h0 :
      pinnedGoodPartitionEndpoint pinnedGoodPartitionSparseProfile 6 0 = 1 := rfl
  have ha1 :=
    pinnedGoodPartitionEndpoint_of_step _ 6 0 1 2 h0
      (by norm_num) h1
  have ha2 :=
    pinnedGoodPartitionEndpoint_of_step _ 6 1 2 4 ha1
      (by norm_num) h2
  have ha3 :=
    pinnedGoodPartitionEndpoint_of_step _ 6 2 4 5 ha2
      (by norm_num) h3
  have ha4 :=
    pinnedGoodPartitionEndpoint_of_step _ 6 3 5 6 ha3
      (by norm_num) h4
  rw [ha2, ha4]
  norm_num

/-- The sparse-profile terminal precision twenty-four has its
eight greedy pieces with total right-endpoint sum 101, exceeding
four times the terminal precision.
Stull, Lemma 27, failure of the coefficient-four summation. -/
theorem pinnedGoodPartitionSparse_sum_counterexample :
    4 * 24 <
      pinnedGoodPartitionEndpointCost pinnedGoodPartitionSparseProfile 24
        (pinnedGoodPartitionPieceCount
          pinnedGoodPartitionSparseProfile 24 (by norm_num)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    pinnedGoodPartitionSparse_twentyfour_steps
  have h0 :
      pinnedGoodPartitionEndpoint pinnedGoodPartitionSparseProfile 24 0 = 1 := rfl
  have a1 := pinnedGoodPartitionEndpoint_of_step _ 24 0 1 2 h0
      (by norm_num) h1
  have a2 := pinnedGoodPartitionEndpoint_of_step _ 24 1 2 4 a1
      (by norm_num) h2
  have a3 := pinnedGoodPartitionEndpoint_of_step _ 24 2 4 5 a2
      (by norm_num) h3
  have a4 := pinnedGoodPartitionEndpoint_of_step _ 24 3 5 10 a3
      (by norm_num) h4
  have a5 := pinnedGoodPartitionEndpoint_of_step _ 24 4 10 11 a4
      (by norm_num) h5
  have a6 := pinnedGoodPartitionEndpoint_of_step _ 24 5 11 22 a5
      (by norm_num) h6
  have a7 := pinnedGoodPartitionEndpoint_of_step _ 24 6 22 23 a6
      (by norm_num) h7
  have a8 := pinnedGoodPartitionEndpoint_of_step _ 24 7 23 24 a7
      (by norm_num) h8
  have hmUpper :
      pinnedGoodPartitionPieceCount
          pinnedGoodPartitionSparseProfile 24 (by norm_num) ≤ 8 := by
    unfold pinnedGoodPartitionPieceCount
    exact Nat.find_min'
      (pinnedGoodPartitionEndpoint_reaches
        pinnedGoodPartitionSparseProfile 24 (by norm_num))
      (by simpa only [Nat.reduceAdd] using a8)
  have hmLower :
      8 ≤ pinnedGoodPartitionPieceCount
        pinnedGoodPartitionSparseProfile 24 (by norm_num) := by
    by_contra hnot
    have hlt :
        pinnedGoodPartitionPieceCount
            pinnedGoodPartitionSparseProfile 24 (by norm_num) < 8 := by omega
    have hbad :=
      pinnedGoodPartitionEndpoint_last
        pinnedGoodPartitionSparseProfile 24 (by norm_num)
    generalize heq :
      pinnedGoodPartitionPieceCount
          pinnedGoodPartitionSparseProfile 24 (by norm_num) = j at hbad hlt
    interval_cases j <;>
      simp only [h0, a1, a2, a3, a4, a5, a6, a7] at hbad <;>
      omega
  have hm :
      pinnedGoodPartitionPieceCount
          pinnedGoodPartitionSparseProfile 24 (by norm_num) = 8 := by omega
  rw [hm]
  have hsum :
      pinnedGoodPartitionEndpointCost
        pinnedGoodPartitionSparseProfile 24 8 = 101 := by
    simp only [pinnedGoodPartitionEndpointCost,
      Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.zero_add, Nat.reduceAdd,
      a1, a2, a3, a4, a5, a6, a7, a8]
  rw [hsum]
  norm_num

/-- The alternating integer profile forces the greedy sequence
one, two, three, four, attaining equality in the non-strict
two-step doubling relation. Stull, Lemma 27, alternating example. -/
theorem pinnedGoodPartitionAlternating_endpoints :
    pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 0 = 1 ∧
    pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 1 = 2 ∧
    pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 2 = 3 ∧
    pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 3 = 4 := by
  have hstep1 :
      pinnedGoodPartitionNext pinnedGoodPartitionAlternatingProfile 1 4
        (by norm_num) = 2 := by
    have hb := pinnedGoodPartitionNext_bounds
      pinnedGoodPartitionAlternatingProfile 1 4 (by norm_num)
    omega
  have hstep2 :
      pinnedGoodPartitionNext pinnedGoodPartitionAlternatingProfile 2 4
        (by norm_num) = 3 := by
    apply pinnedGoodPartitionNext_valley
    · norm_num [pinnedGoodPartitionHeight,
        pinnedGoodPartitionAlternatingProfile]
    · norm_num [pinnedGoodPartitionHeight,
        pinnedGoodPartitionAlternatingProfile]
    · intro s hs hcap
      have heq : s = 4 := by omega
      subst s
      norm_num [pinnedGoodPartitionHeight,
        pinnedGoodPartitionAlternatingProfile]
  have hstep3 :
      pinnedGoodPartitionNext pinnedGoodPartitionAlternatingProfile 3 4
        (by norm_num) = 4 := by
    apply pinnedGoodPartitionNext_eq_cap
    exact pinnedGoodPartitionAlternating_last
  have h0 :
      pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 0 = 1 := rfl
  have h1 := pinnedGoodPartitionEndpoint_of_step _ 4 0 1 2 h0
    (by norm_num) hstep1
  have h2 := pinnedGoodPartitionEndpoint_of_step _ 4 1 2 3 h1
    (by norm_num) hstep2
  have h3 := pinnedGoodPartitionEndpoint_of_step _ 4 2 3 4 h2
    (by norm_num) hstep3
  exact ⟨h0, h1, h2, h3⟩

/-- In the alternating example the third endpoint is exactly
twice the first step's endpoint, so strict doubling fails while
the non-strict assertion holds.
Stull, Lemma 27, optimal integer doubling slack. -/
theorem pinnedGoodPartitionAlternating_doubling_eq :
    pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 3 =
      2 * pinnedGoodPartitionEndpoint pinnedGoodPartitionAlternatingProfile 4 1 := by
  obtain ⟨_, h1, _, h3⟩ := pinnedGoodPartitionAlternating_endpoints
  rw [h1, h3]

end

end Kolmogorov.PointToSet
