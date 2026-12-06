/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SetTheory.CountablePredecessorJoins
import EffectiveDimension.Euclidean.RelativeRandomReal
import EffectiveDimension.Spectrum.SlopeRandomness
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The schedule and transfinite construction for Stull's Hausdorff example

The natural-number index n represents the paper's block index n + 1.
The endpoints satisfy a 0 = 2, b n = floor (a n / s), and
a (n + 1) = (b n)^2. Their ratios give the required density and
negligible earlier-block lengths.

Each source is chosen relative to the current oracle and the countable
join of earlier oracles and sources. Repeated predecessor enumerations
specify copied blocks; a stage without predecessors uses zero blocks.
Binary stream position k corresponds to the paper's digit position k + 1.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18 and the construction used in Lemmas 19 and 20.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology Computability

universe u

/-- The left endpoints of the blocks in Stull, Lemmas 18 and 19,
with the first block indexed by zero. -/
noncomputable def stullBlockStart (s : ℝ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => Nat.floor ((stullBlockStart s n : ℝ) / s) ^ 2

/-- The right endpoints of the blocks in Stull, Lemmas 18 and 19. -/
noncomputable def stullBlockEnd (s : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((stullBlockStart s n : ℝ) / s)

/-- The initial left endpoint in Stull, Lemma 18. -/
@[simp] theorem stullBlockStart_zero (s : ℝ) :
    stullBlockStart s 0 = 2 := rfl

/-- The initial right endpoint in Stull, Lemma 18. -/
@[simp] theorem stullBlockEnd_zero (s : ℝ) :
    stullBlockEnd s 0 = Nat.floor (2 / s) := by
  simp [stullBlockEnd]

/-- The square recurrence for the block endpoints in Stull, Lemma 18. -/
theorem stullBlockStart_succ (s : ℝ) (n : ℕ) :
    stullBlockStart s (n + 1) = stullBlockEnd s n ^ 2 := rfl

/-- The left endpoint does not exceed the right endpoint in
Stull, Lemmas 18 and 19. Initial blocks may be empty. -/
theorem stullBlockStart_le_end {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    stullBlockStart s n ≤ stullBlockEnd s n := by
  apply Nat.le_floor
  apply (le_div_iff₀ hs).2
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hsone.le
      (Nat.cast_nonneg (stullBlockStart s n) : (0 : ℝ) ≤ _)

/-- Every left endpoint is at least two in Stull, Lemma 18. -/
theorem stullBlockStart_two_le {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    2 ≤ stullBlockStart s n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stullBlockStart_succ]
      have h : 2 ≤ stullBlockEnd s n :=
        ih.trans (stullBlockStart_le_end hs hsone n)
      calc
        2 ≤ 2 * 2 := by norm_num
        _ ≤ stullBlockEnd s n * stullBlockEnd s n := Nat.mul_le_mul h h
        _ = stullBlockEnd s n ^ 2 := (pow_two _).symm

/-- Every right endpoint is at least two in Stull, Lemma 18. -/
theorem stullBlockEnd_two_le {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    2 ≤ stullBlockEnd s n :=
  (stullBlockStart_two_le hs hsone n).trans
    (stullBlockStart_le_end hs hsone n)

/-- The left endpoints are positive in Stull, Lemmas 18 and 19. -/
theorem stullBlockStart_pos {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    0 < stullBlockStart s n := by
  have h := stullBlockStart_two_le hs hsone n
  omega

/-- The right endpoints are positive in Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_pos {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    0 < stullBlockEnd s n := by
  have h := stullBlockEnd_two_le hs hsone n
  omega

/-- Each right endpoint precedes the next left endpoint in
Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_lt_start_succ {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    stullBlockEnd s n < stullBlockStart s (n + 1) := by
  rw [stullBlockStart_succ]
  have htwo : 1 < stullBlockEnd s n := by
    have h := stullBlockEnd_two_le hs hsone n
    omega
  have h : stullBlockEnd s n * 1 <
      stullBlockEnd s n * stullBlockEnd s n :=
    mul_lt_mul_of_pos_left htwo (stullBlockEnd_pos hs hsone n)
  simpa only [mul_one, pow_two] using h

/-- The left endpoints strictly increase in Stull, Lemma 18. -/
theorem stullBlockStart_strictMono {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    StrictMono (stullBlockStart s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (stullBlockStart_le_end hs hsone n).trans_lt
    (stullBlockEnd_lt_start_succ hs hsone n)

/-- The right endpoints strictly increase in Stull, Lemma 18. -/
theorem stullBlockEnd_strictMono {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    StrictMono (stullBlockEnd s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (stullBlockEnd_lt_start_succ hs hsone n).trans_le
    (stullBlockStart_le_end hs hsone (n + 1))

/-- An explicit unboundedness estimate for the left endpoints in
Stull, Lemma 18. -/
theorem stullBlockStart_index_le {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    n + 2 ≤ stullBlockStart s n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep :
          stullBlockStart s n + 1 ≤ stullBlockStart s n.succ :=
        Nat.succ_le_of_lt
          (stullBlockStart_strictMono hs hsone (Nat.lt_succ_self n))
      calc
        n.succ + 2 = (n + 2) + 1 := by omega
        _ ≤ stullBlockStart s n + 1 := Nat.add_le_add_right ih 1
        _ ≤ stullBlockStart s n.succ := hstep

/-- Every earlier block ends before a later block starts in
Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_lt_start_of_lt {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) {n m : ℕ} (hnm : n < m) :
    stullBlockEnd s n < stullBlockStart s m := by
  apply (stullBlockEnd_lt_start_succ hs hsone n).trans_le
  exact (stullBlockStart_strictMono hs hsone).monotone
    (by omega : n + 1 ≤ m)

/-- A digit belongs to at most one copying block in
Stull, Lemmas 18 and 19. -/
theorem stullBlock_index_unique {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) {n m r : ℕ}
    (hnleft : stullBlockStart s n < r)
    (hnright : r ≤ stullBlockEnd s n)
    (hmleft : stullBlockStart s m < r)
    (hmright : r ≤ stullBlockEnd s m) :
    n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := stullBlockEnd_lt_start_of_lt hs hsone hlt
    omega
  · have h := stullBlockEnd_lt_start_of_lt hs hsone hgt
    omega

/-- The floor error is strictly less than one before multiplication
by the density parameter. Stull, Lemmas 18 and 19. -/
theorem stullBlock_floor_bounds {s : ℝ}
    (hs : 0 < s) (n : ℕ) :
    s * (stullBlockEnd s n : ℝ) ≤ (stullBlockStart s n : ℝ) ∧
      (stullBlockStart s n : ℝ) < s * ((stullBlockEnd s n : ℝ) + 1) := by
  have hl : (stullBlockEnd s n : ℝ) ≤
      (stullBlockStart s n : ℝ) / s :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hs.le)
  have hu : (stullBlockStart s n : ℝ) / s <
      (stullBlockEnd s n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · have h := (le_div_iff₀ hs).1 hl
    nlinarith
  · have h := (div_lt_iff₀ hs).1 hu
    nlinarith

/-- Explicit bounds for the endpoint density in
Stull, Lemmas 18 and 19. -/
theorem stullBlock_ratio_bounds {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    s ≤ (stullBlockStart s n : ℝ) / (stullBlockEnd s n : ℝ) ∧
      (stullBlockStart s n : ℝ) / (stullBlockEnd s n : ℝ) <
        s + s / (stullBlockEnd s n : ℝ) := by
  have hb : (0 : ℝ) < (stullBlockEnd s n : ℝ) :=
    Nat.cast_pos.mpr (stullBlockEnd_pos hs hsone n)
  obtain ⟨hl, hu⟩ := stullBlock_floor_bounds hs n
  constructor
  · exact (le_div_iff₀ hb).2 hl
  · apply (div_lt_iff₀ hb).2
    rw [add_mul, div_mul_cancel₀ _ hb.ne']
    nlinarith

/-- The natural-number left endpoints tend to infinity in
Stull, Lemma 18. -/
theorem stullBlockStart_tendsto_atTop {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto (stullBlockStart s) atTop atTop :=
  (stullBlockStart_strictMono hs hsone).tendsto_atTop

/-- The natural-number right endpoints tend to infinity in
Stull, Lemma 18. -/
theorem stullBlockEnd_tendsto_atTop {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto (stullBlockEnd s) atTop atTop :=
  (stullBlockEnd_strictMono hs hsone).tendsto_atTop

/-- The real-valued left endpoints tend to infinity in
Stull, Lemmas 18 and 19. -/
theorem stullBlockStart_real_tendsto_atTop {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto (fun n => (stullBlockStart s n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (stullBlockStart_tendsto_atTop hs hsone)

/-- The real-valued right endpoints tend to infinity in
Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_real_tendsto_atTop {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto (fun n => (stullBlockEnd s n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (stullBlockEnd_tendsto_atTop hs hsone)

/-- The endpoint ratio tends to the prescribed density in
Stull, Lemmas 18 and 19. -/
theorem stullBlock_ratio_tendsto {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto
      (fun n => (stullBlockStart s n : ℝ) / (stullBlockEnd s n : ℝ))
      atTop (𝓝 s) := by
  have hu :
      Tendsto (fun n => s + s / (stullBlockEnd s n : ℝ)) atTop (𝓝 s) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := s)).add
        ((stullBlockEnd_real_tendsto_atTop hs hsone).const_div_atTop s)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu
    (fun n => (stullBlock_ratio_bounds hs hsone n).1)
    (fun n => (stullBlock_ratio_bounds hs hsone n).2.le)

/-- The ratio of a right endpoint to the next left endpoint is its
reciprocal. Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_div_start_succ {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    (stullBlockEnd s n : ℝ) / (stullBlockStart s (n + 1) : ℝ) =
      1 / (stullBlockEnd s n : ℝ) := by
  have hb : (stullBlockEnd s n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (stullBlockEnd_pos hs hsone n) :
      (0 : ℝ) < (stullBlockEnd s n : ℝ)).ne'
  rw [stullBlockStart_succ, Nat.cast_pow]
  field_simp [hb]

/-- The ratio of a right endpoint to the next left endpoint tends
to zero in Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_div_start_succ_tendsto {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto
      (fun n => (stullBlockEnd s n : ℝ) /
        (stullBlockStart s (n + 1) : ℝ))
      atTop (𝓝 0) :=
  ((stullBlockEnd_real_tendsto_atTop hs hsone).const_div_atTop 1).congr
    (fun n => (stullBlockEnd_div_start_succ hs hsone n).symm)

/-- The preceding right endpoint is negligible relative to the
current left endpoint in Stull, Lemmas 18 and 19. -/
theorem stullBlockEnd_previous_ratio_tendsto {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    Tendsto
      (fun n => (stullBlockEnd s (n - 1) : ℝ) /
        (stullBlockStart s n : ℝ))
      atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [Nat.add_sub_cancel] using
    stullBlockEnd_div_start_succ_tendsto hs hsone

/-- The earlier endpoint error is little-o of the current block
start in Stull, Lemma 19. -/
theorem stullBlockEnd_previous_isLittleO {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) :
    (fun n => (stullBlockEnd s (n - 1) : ℝ)) =o[atTop]
      (fun n => (stullBlockStart s n : ℝ)) := by
  have hz : ∀ n, (stullBlockStart s n : ℝ) = 0 →
      (stullBlockEnd s (n - 1) : ℝ) = 0 := by
    intro n hn
    have hp : (0 : ℝ) < (stullBlockStart s n : ℝ) :=
      Nat.cast_pos.mpr (stullBlockStart_pos hs hsone n)
    exact False.elim (hp.ne' hn)
  exact (Asymptotics.isLittleO_iff_tendsto hz).2
    (stullBlockEnd_previous_ratio_tendsto hs hsone)

/-- The available information before a copying block has the required
density throughout that block. Stull, Lemma 19. -/
theorem stullBlock_copy_interval_bound {s : ℝ}
    (hs : 0 < s) (n r : ℕ) (hr : r ≤ stullBlockEnd s n) :
    s * (r : ℝ) ≤ (stullBlockStart s n : ℝ) :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hs.le).trans
    (stullBlock_floor_bounds hs n).1

/-- Fresh digits beyond a block preserve the required density in
the second interval regime of Stull, Lemma 19. -/
theorem stullBlock_fresh_interval_bound {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (n r : ℕ)
    (hr : stullBlockEnd s n ≤ r) :
    s * (r : ℝ) ≤
      (stullBlockStart s n : ℝ) + (r : ℝ) - (stullBlockEnd s n : ℝ) := by
  have hfloor := (stullBlock_floor_bounds hs n).1
  have hr' : (stullBlockEnd s n : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  have hprod := mul_nonneg (sub_nonneg.mpr hsone.le) (sub_nonneg.mpr hr')
  nlinarith

/-- Choices of relatively random reals for every oracle.
Stull, Lemma 18. -/
structure StullRelativeChoices where
  /-- The real selected relative to an oracle. Stull, Lemma 18. -/
  point : Set ℕ → EuclideanSpace ℝ (Fin 1)
  /-- Every selected real satisfies the uniform randomness estimate.
  Stull, Lemma 18. -/
  point_random :
    ∀ B : Set ℕ, IsRelativePrefixRandom B (point B)

/-- Relative random choices supplied by the existence theorem and
classical choice. Stull, Lemma 18. -/
noncomputable def stullRelativeChoices : StullRelativeChoices :=
  { point := fun B =>
      Classical.choose (exists_isRelativePrefixRandom B)
    point_random := fun B =>
      Classical.choose_spec (exists_isRelativePrefixRandom B) }

/-- The oracle encoding the canonical binary digits of a real source.
Stull, Lemma 18. -/
noncomputable def stullBinaryOracle
    (x : EuclideanSpace ℝ (Fin 1)) : Set ℕ :=
  {k | signedBinaryBit (x 0) k = true}

/-- The current oracle joined with all earlier oracle and source
components. Stull, Lemma 18. -/
noncomputable def stullRandomnessOracle {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1)) (a : α) : Set ℕ :=
  oracleJoin (A a)
    (predecessorOracle O
      (fun b => oracleJoin (A b) (stullBinaryOracle (X b))) a)

private noncomputable def stullPriorComponents {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (a : α)
    (earlier : ∀ b : α, O.r b a → EuclideanSpace ℝ (Fin 1)) :
    α → Set ℕ := by
  classical
  exact fun b =>
    if h : O.r b a then
      oracleJoin (A b) (stullBinaryOracle (earlier b h))
    else ∅

private theorem stullPriorComponents_join {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1)) (a : α) :
    predecessorOracle O
        (stullPriorComponents O A a (fun b _ => X b)) a =
      predecessorOracle O
        (fun b => oracleJoin (A b) (stullBinaryOracle (X b))) a := by
  unfold predecessorOracle
  congr 1
  funext n
  cases h : O.predecessorCode a n with
  | none =>
      simp
  | some b =>
      simp [stullPriorComponents, b.property]

private noncomputable def stullSourceStep {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (choices : StullRelativeChoices) (a : α)
    (earlier : ∀ b : α, O.r b a → EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  choices.point
    (oracleJoin (A a)
      (predecessorOracle O (stullPriorComponents O A a earlier) a))

/-- Well-founded recursion choosing every random source from the
earlier stages only. Stull, Lemma 18. -/
noncomputable def stullSource {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (choices : StullRelativeChoices) :
    α → EuclideanSpace ℝ (Fin 1) :=
  O.wellFounded.fix (stullSourceStep O A choices)

/-- The recursive source equation identifies the precise oracle
relative to which the source is chosen. Stull, Lemma 18. -/
theorem stullSource_eq {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (choices : StullRelativeChoices) (a : α) :
    stullSource O A choices a =
      choices.point
        (stullRandomnessOracle O A (stullSource O A choices) a) := by
  calc
    stullSource O A choices a =
        stullSourceStep O A choices a
          (fun b _ => stullSource O A choices b) :=
      WellFounded.fix_eq O.wellFounded
        (stullSourceStep O A choices) a
    _ = choices.point
        (stullRandomnessOracle O A (stullSource O A choices) a) := by
      unfold stullSourceStep stullRandomnessOracle
      rw [stullPriorComponents_join]

/-- Every recursively selected source is random relative to the
current and earlier data, with one constant for all precisions.
Stull, Lemma 18. -/
theorem stullSource_isRelativePrefixRandom {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (choices : StullRelativeChoices) (a : α) :
    IsRelativePrefixRandom
      (stullRandomnessOracle O A (stullSource O A choices) a)
      (stullSource O A choices a) := by
  rw [stullSource_eq O A choices a]
  exact choices.point_random _

/-- The canonical digits of a selected source reconstruct that real.
Stull, Lemma 18. -/
theorem stullSource_binaryReal {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (choices : StullRelativeChoices) (a : α) :
    binaryReal (signedBinaryBit (stullSource O A choices a 0)) =
      stullSource O A choices a 0 := by
  have h := stullSource_isRelativePrefixRandom O A choices a
  exact binaryReal_signedBinaryBit _ h.1 h.2.1

/-- The source's randomness oracle computes the current oracle.
Stull, Lemma 18. -/
theorem stullRandomnessOracle_computes_current {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1)) (a : α) :
    charOracle (A a) ≤ᵀ
      charOracle (stullRandomnessOracle O A X a) :=
  oracle_joins _ _

/-- The source's randomness oracle computes every earlier oracle.
Stull, Lemma 18. -/
theorem stullRandomnessOracle_computes_prior {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a b : α) (hba : O.r b a) :
    charOracle (A b) ≤ᵀ
      charOracle (stullRandomnessOracle O A X a) :=
  (oracle_joins (A b) (stullBinaryOracle (X b))).trans
    ((predecessorOracle_computes O
      (fun c => oracleJoin (A c) (stullBinaryOracle (X c)))
      a b hba).trans (oracle_joins_right _ _))

/-- The source's randomness oracle computes the canonical bits of
every earlier source. Stull, Lemma 18. -/
theorem stullRandomnessOracle_computes_source {α : Type u}
    (O : CountablePredecessorOrder α) (A : α → Set ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a b : α) (hba : O.r b a) :
    charOracle (stullBinaryOracle (X b)) ≤ᵀ
      charOracle (stullRandomnessOracle O A X a) :=
  (oracle_joins_right (A b) (stullBinaryOracle (X b))).trans
    ((predecessorOracle_computes O
      (fun c => oracleJoin (A c) (stullBinaryOracle (X c)))
      a b hba).trans (oracle_joins_right _ _))

private noncomputable def stullFilledPredecessor {α : Type u}
    (O : CountablePredecessorOrder α) (a : α) (n : ℕ) :
    Option {b : α // O.r b a} := by
  classical
  exact
    match O.predecessorCode a n with
    | some b => some b
    | none =>
        if h : Nonempty {b : α // O.r b a} then
          some (Classical.choice h)
        else none

/-- A repeated predecessor enumeration, with empty values exactly
at stages having no predecessors. Stull, Lemma 18. -/
noncomputable def stullPredecessorRepeat {α : Type u}
    (O : CountablePredecessorOrder α) (a : α) (n : ℕ) :
    Option {b : α // O.r b a} :=
  stullFilledPredecessor O a (Nat.unpair n).1

/-- Every predecessor occurs beyond every natural-number bound in
the repeated enumeration. Stull, Lemma 18. -/
theorem stullPredecessorRepeat_often {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ stullPredecessorRepeat O a n = some b := by
  obtain ⟨k, hk⟩ := O.predecessorCode_complete a b
  refine ⟨Nat.pair k N, Nat.right_le_pair k N, ?_⟩
  simp [stullPredecessorRepeat, stullFilledPredecessor, hk]

/-- A noninitial stage assigns a predecessor to every block.
Stull, Lemma 18. -/
theorem stullPredecessorRepeat_some {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (hpred : Nonempty {b : α // O.r b a}) (n : ℕ) :
    ∃ b, stullPredecessorRepeat O a n = some b := by
  cases h : O.predecessorCode a (Nat.unpair n).1 with
  | none =>
      refine ⟨Classical.choice hpred, ?_⟩
      simp [stullPredecessorRepeat, stullFilledPredecessor, h, hpred]
  | some b =>
      exact ⟨b, by
        simp [stullPredecessorRepeat, stullFilledPredecessor, h]⟩

/-- A stage without predecessors has no copied predecessor source.
Stull, Lemma 18, first-stage convention. -/
theorem stullPredecessorRepeat_none {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (hpred : ¬ Nonempty {b : α // O.r b a}) (n : ℕ) :
    stullPredecessorRepeat O a n = none := by
  cases h : O.predecessorCode a (Nat.unpair n).1 with
  | none =>
      simp [stullPredecessorRepeat, stullFilledPredecessor, h, hpred]
  | some b =>
      exact (hpred ⟨b⟩).elim

private theorem stullBlock_unique
    (lower upper : ℕ → ℕ)
    (hsep : ∀ i j : ℕ, i < j → upper i ≤ lower j)
    {i j k : ℕ}
    (hi : lower i ≤ k ∧ k < upper i)
    (hj : lower j ≤ k ∧ k < upper j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hs := hsep i j h
    omega
  · exact h
  · have hs := hsep j i h
    omega

/-- The binary sequence copying a selected predecessor on each
designated block and the current source elsewhere. Zero-based bit
indices in a block satisfy lower n ≤ k < upper n.
Stull, Lemma 18. -/
noncomputable def stullSplicedBits {α : Type u}
    (O : CountablePredecessorOrder α)
    (lower upper : ℕ → ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1)) (a : α) (k : ℕ) : Bool := by
  classical
  exact
    if h : ∃ n : ℕ, lower n ≤ k ∧ k < upper n then
      match stullPredecessorRepeat O a (Classical.choose h) with
      | none => false
      | some b => signedBinaryBit (X b.1 0) k
    else signedBinaryBit (X a 0) k

/-- Inside a separated block the sequence uses precisely the
assigned predecessor's digits, or zeros at an initial stage.
Stull, Lemma 18. -/
theorem stullSplicedBits_on_block {α : Type u}
    (O : CountablePredecessorOrder α)
    (lower upper : ℕ → ℕ)
    (hsep : ∀ i j : ℕ, i < j → upper i ≤ lower j)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (n k : ℕ) (hk : lower n ≤ k ∧ k < upper n) :
    stullSplicedBits O lower upper X a k =
      match stullPredecessorRepeat O a n with
      | none => false
      | some b => signedBinaryBit (X b.1 0) k := by
  have hex : ∃ m : ℕ, lower m ≤ k ∧ k < upper m := ⟨n, hk⟩
  have hindex : Classical.choose hex = n :=
    stullBlock_unique lower upper hsep
      (Classical.choose_spec hex) hk
  simp only [stullSplicedBits, dite_eq_left hex, hindex]

/-- Outside the copied blocks all digits remain those of the current
source. Stull, Lemma 18. -/
theorem stullSplicedBits_off_blocks {α : Type u}
    (O : CountablePredecessorOrder α)
    (lower upper : ℕ → ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (k : ℕ)
    (hk : ¬ ∃ n : ℕ, lower n ≤ k ∧ k < upper n) :
    stullSplicedBits O lower upper X a k =
      signedBinaryBit (X a 0) k := by
  simp only [stullSplicedBits, dite_eq_right hk]

/-- An initial stage has zero digits on every designated block.
Stull, Lemmas 18 and 19, first-stage convention. -/
theorem stullSplicedBits_initial_block {α : Type u}
    (O : CountablePredecessorOrder α)
    (lower upper : ℕ → ℕ)
    (hsep : ∀ i j : ℕ, i < j → upper i ≤ lower j)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (hpred : ¬ Nonempty {b : α // O.r b a})
    (n k : ℕ) (hk : lower n ≤ k ∧ k < upper n) :
    stullSplicedBits O lower upper X a k = false := by
  rw [stullSplicedBits_on_block O lower upper hsep X a n k hk,
    stullPredecessorRepeat_none O a hpred n]

/-- The real set consisting of the spliced binary sequences.
Stull, Lemma 18. -/
noncomputable def stullSplicedSet {α : Type u}
    (O : CountablePredecessorOrder α)
    (lower upper : ℕ → ℕ)
    (X : α → EuclideanSpace ℝ (Fin 1)) : Set ℝ :=
  Set.range (fun a => binaryReal (stullSplicedBits O lower upper X a))

/-- CH supplies the order on all oracles and a recursively constructed
family random relative to each current oracle and its earlier data.
Stull, Lemma 18. -/
theorem exists_stullSource_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ O : CountablePredecessorOrder (Set ℕ),
      ∃ X : Set ℕ → EuclideanSpace ℝ (Fin 1),
        ∀ A : Set ℕ,
          IsRelativePrefixRandom
            (stullRandomnessOracle O (fun B => B) X A) (X A) := by
  obtain ⟨O⟩ := countablePredecessorOrder_sets_of_CH CH
  refine ⟨O, stullSource O (fun B => B) stullRelativeChoices, ?_⟩
  intro A
  exact stullSource_isRelativePrefixRandom
    O (fun B => B) stullRelativeChoices A

/-- A nonempty index order has a stage without predecessors.
Stull, Lemma 18, initial stage. -/
theorem exists_stullInitialStage {α : Type u} [Nonempty α]
    (O : CountablePredecessorOrder α) :
    ∃ a : α, ¬ Nonempty {b : α // O.r b a} := by
  obtain ⟨a, _, ha⟩ :=
    O.wellFounded.has_min Set.univ Set.univ_nonempty
  refine ⟨a, ?_⟩
  rintro ⟨b⟩
  exact ha b.1 (Set.mem_univ b.1) b.2

/-- A block of the floor-and-square schedule copies the assigned
predecessor at the same digit positions. Stull, Lemma 18. -/
theorem stullSplicedBits_schedule_copy {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (b : {b : α // O.r b a}) (n k : ℕ)
    (hassign : stullPredecessorRepeat O a n = some b)
    (hk : stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a k =
      signedBinaryBit (X b.1 0) k := by
  rw [stullSplicedBits_on_block O (stullBlockStart s) (stullBlockEnd s)
    (fun i j hij => (stullBlockEnd_lt_start_of_lt hs hsone hij).le)
    X a n k hk, hassign]

/-- Every predecessor is assigned arbitrarily late blocks of the
floor-and-square schedule. Stull, Lemmas 18, 19 and 20. -/
theorem stullSplicedBits_schedule_often {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (b : {b : α // O.r b a}) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      ∀ k : ℕ, stullBlockStart s n ≤ k → k < stullBlockEnd s n →
        stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a k =
          signedBinaryBit (X b.1 0) k := by
  obtain ⟨n, hn, hassign⟩ := stullPredecessorRepeat_often O a b N
  refine ⟨n, hn, ?_⟩
  intro k hleft hright
  exact stullSplicedBits_schedule_copy
    hs hsone O X a b n k hassign ⟨hleft, hright⟩

/-- The first stage uses zeros on the blocks of the floor-and-square
schedule. Stull, Lemmas 18 and 19. -/
theorem stullSplicedBits_schedule_initial {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (hpred : ¬ Nonempty {b : α // O.r b a})
    (n k : ℕ)
    (hk : stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a k = false :=
  stullSplicedBits_initial_block O (stullBlockStart s) (stullBlockEnd s)
    (fun _ _ hij => (stullBlockEnd_lt_start_of_lt hs hsone hij).le)
    X a hpred n k hk

/-- The set of real values of the recursively constructed binary
streams indexed by all oracles. Stull, Lemma 18. -/
noncomputable def stullSet (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (choices : StullRelativeChoices) : Set ℝ :=
  stullSplicedSet O (stullBlockStart s) (stullBlockEnd s)
    (stullSource O (fun A => A) choices)

/-- The construction contains the point indexed by the empty oracle.
Stull, Lemma 18. -/
theorem stullSet_nonempty (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (choices : StullRelativeChoices) :
    (stullSet s O choices).Nonempty := by
  exact ⟨_, ⟨(∅ : Set ℕ), rfl⟩⟩

/-- Every real in the construction lies in the unit interval.
Stull, Lemma 18. -/
theorem stullSet_subset_Icc (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (choices : StullRelativeChoices) :
    stullSet s O choices ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨A, rfl⟩
  change binaryReal
      (stullSplicedBits O (stullBlockStart s) (stullBlockEnd s)
        (stullSource O (fun A => A) choices) A) ∈ Set.Icc (0 : ℝ) 1
  rw [binaryReal_eq_cantorReal]
  exact Kolmogorov.cantorReal_mem_Icc _

/-- CH supplies the order and relative random choices for the
nonempty real set defined by the block construction.
Stull, Lemma 18. -/
theorem exists_stullConstruction_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1) (s : ℝ) :
    ∃ O : CountablePredecessorOrder (Set ℕ),
      ∃ choices : StullRelativeChoices,
        (∀ A : Set ℕ,
          IsRelativePrefixRandom
            (stullRandomnessOracle O (fun B => B)
              (stullSource O (fun B => B) choices) A)
            (stullSource O (fun B => B) choices A)) ∧
        (stullSet s O choices).Nonempty ∧
        stullSet s O choices ⊆ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨O⟩ := countablePredecessorOrder_sets_of_CH CH
  refine ⟨O, stullRelativeChoices, ?_, ?_, ?_⟩
  · intro A
    exact stullSource_isRelativePrefixRandom
      O (fun B => B) stullRelativeChoices A
  · exact stullSet_nonempty s O stullRelativeChoices
  · exact stullSet_subset_Icc s O stullRelativeChoices

end Kolmogorov.PointToSet
