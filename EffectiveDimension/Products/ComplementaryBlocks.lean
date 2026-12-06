/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryScales
import EffectiveDimension.Products.InterleavedBinaryComplexity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complementary finite blocks and their coherent point

The construction fixes a positive coordinate count, a base oracle, a
chosen interleaved expansion of the selected point, and a geometric
scale ratio. At each scale it compares the base-oracle complexity of
the two accumulated prefixes with the current threshold. It then
appends either a zero block or one block that is conditionally
incompressible relative to the join with the selected point oracle.

The stage words are interpolated to all precisions, producing a
coherent interleaved word and a Euclidean point in the unit cube.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, construction preceding Lemmas 11 and 12.
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

/-- The fixed data for the complementary-block construction. The
selected point is represented by a chosen coherent interleaved binary
expansion; the expansion itself need not be canonical.
N. Lutz, Section 6, complementary-point construction. -/
structure ComplementaryBlockParameters (n : ℕ) where
  /-- The ambient coordinate count is positive. -/
  positive : 0 < n
  /-- The oracle relative to which the pair threshold is measured. -/
  baseOracle : Set ℕ
  /-- A chosen interleaved expansion of the selected point. -/
  sourceWords : CoherentInterleavedWords n
  /-- The ratio increment in the geometric precision schedule. -/
  ratio : ℝ
  /-- The ratio increment is positive. -/
  ratio_pos : 0 < ratio
  /-- The ratio increment is smaller than one. -/
  ratio_lt_one : ratio < 1

/-- The selected Euclidean point represented by the chosen source
interleaving. N. Lutz, Section 6, the point whose prefixes are `X_j`. -/
noncomputable def complementarySourcePoint {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    EuclideanSpace ℝ (Fin n) :=
  coherentInterleavedPoint P.positive P.sourceWords

/-- The selected point lies coordinatewise in the unit cube.
N. Lutz, Section 6, binary realization of the first factor point. -/
theorem complementarySourcePoint_mem_unitCube {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    IsUnitCubePoint (complementarySourcePoint P) :=
  coherentInterleavedPoint_mem_unitCube P.positive P.sourceWords

/-- The oracle used to choose incompressible blocks is the join of the
base oracle with the selected point oracle.
N. Lutz, Section 6.1, information available during block selection. -/
def complementaryJoinedOracle {n : ℕ}
    (P : ComplementaryBlockParameters n) : Set ℕ :=
  oracleJoin P.baseOracle
    (euclideanPointOracle n (complementarySourcePoint P))

/-- The precision at stage `j`.
N. Lutz, Section 6, floor-geometric block boundaries. -/
def complementaryStageScale {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : ℕ :=
  complementaryScale P.ratio j

/-- The coordinate precision gained by stage `j`.
N. Lutz, Section 6, one complementary block interval. -/
def complementaryBlockGap {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : ℕ :=
  complementaryStageScale P (j + 1) - complementaryStageScale P j

/-- The number of interleaved bits in stage `j`'s block.
N. Lutz, Section 6, block length `n(r_{j+1}-r_j)`. -/
def complementaryBlockBitLength {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : ℕ :=
  n * complementaryBlockGap P j

/-- The selected point prefix `X_j` at the current geometric scale.
N. Lutz, Section 6.1, finite information supplied by the first point. -/
def complementarySourceStageWord {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : BitString :=
  P.sourceWords.word (complementaryStageScale P j)

/-- The threshold `n r_j` in the stage switch.
N. Lutz, Section 6, finite-state branch threshold. -/
def complementaryStageThreshold {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : ℕ :=
  n * complementaryStageScale P j

/-- The base-oracle complexity used by the finite-state selector when
the currently accumulated second prefix is `Y`.
N. Lutz, Section 6, finite replacement for the displayed ball test. -/
noncomputable def complementaryStageJointComplexity {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ)
    (Y : BitString) : ℕ :=
  oracleComplexity P.baseOracle
    (pairCode (complementarySourceStageWord P j) Y)

/-- One oracle-dependent prefix-deficiency constant for all random
blocks selected during the construction.
N. Lutz, Section 6, equation (31). -/
noncomputable def complementaryIncompressibilityConstant {n : ℕ}
    (P : ComplementaryBlockParameters n) : ℝ :=
  Classical.choose
    (exists_oracle_incompressible_block (complementaryJoinedOracle P))

private theorem complementaryIncompressibility_spec {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    0 ≤ complementaryIncompressibilityConstant P ∧
      ∀ (context : BitString) (ell : ℕ),
        ∃ v : BitString,
          v.length = ell ∧
          ell ≤ oraclePrefixComplexityNat
            (complementaryJoinedOracle P) v context ∧
          ∀ t : ℕ, t ≤ ell →
            (t : ℝ) - complementaryIncompressibilityConstant P *
                Real.logb 2 ((ell : ℝ) + 2) -
                complementaryIncompressibilityConstant P ≤
              (oraclePrefixComplexityNat
                (complementaryJoinedOracle P) (v.take t) context : ℝ) :=
  Classical.choose_spec
    (exists_oracle_incompressible_block (complementaryJoinedOracle P))

/-- The selected prefix-deficiency constant is nonnegative.
N. Lutz, Section 6, uniform random-block prefix loss. -/
theorem complementaryIncompressibilityConstant_nonneg {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    0 ≤ complementaryIncompressibilityConstant P :=
  (complementaryIncompressibility_spec P).1

/-- The chosen incompressible word for a finite condition and length.
The choice is classical and is allowed to depend on the stage state.
N. Lutz, Section 6, equation (31). -/
noncomputable def complementaryRandomBlock {n : ℕ}
    (P : ComplementaryBlockParameters n)
    (context : BitString) (ell : ℕ) : BitString :=
  Classical.choose
    ((complementaryIncompressibility_spec P).2 context ell)

/-- The predicate recording all properties of a selected random block,
including the uniform bounds for every prefix of the same block.
N. Lutz, Section 6, equation (31) and Lemma 11. -/
def IsComplementaryIncompressibleBlock {n : ℕ}
    (P : ComplementaryBlockParameters n)
    (context : BitString) (ell : ℕ) (v : BitString) : Prop :=
  v.length = ell ∧
    ell ≤ oraclePrefixComplexityNat
      (complementaryJoinedOracle P) v context ∧
    ∀ t : ℕ, t ≤ ell →
      (t : ℝ) - complementaryIncompressibilityConstant P *
          Real.logb 2 ((ell : ℝ) + 2) -
          complementaryIncompressibilityConstant P ≤
        (oraclePrefixComplexityNat
          (complementaryJoinedOracle P) (v.take t) context : ℝ)

/-- Every chosen random block has the prescribed length, full
incompressibility, and all-prefix lower bounds.
N. Lutz, Section 6, equation (31). -/
theorem complementaryRandomBlock_spec {n : ℕ}
    (P : ComplementaryBlockParameters n)
    (context : BitString) (ell : ℕ) :
    IsComplementaryIncompressibleBlock P context ell
      (complementaryRandomBlock P context ell) :=
  Classical.choose_spec
    ((complementaryIncompressibility_spec P).2 context ell)

private noncomputable def complementaryStageBlockFrom {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ)
    (Y : BitString) : BitString :=
  if complementaryStageThreshold P j <
      complementaryStageJointComplexity P j Y then
    List.replicate (complementaryBlockBitLength P j) false
  else
    complementaryRandomBlock P Y (complementaryBlockBitLength P j)

private theorem complementaryStageBlockFrom_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ)
    (Y : BitString) :
    (complementaryStageBlockFrom P j Y).length =
      complementaryBlockBitLength P j := by
  unfold complementaryStageBlockFrom
  split_ifs
  · simp
  · exact (complementaryRandomBlock_spec P Y
      (complementaryBlockBitLength P j)).1

/-- The accumulated second prefix at every construction stage.
Stage zero contains the first `n r_0 = n` zero bits.
N. Lutz, Section 6, finite-state complementary recursion. -/
noncomputable def complementaryStageWord {n : ℕ}
    (P : ComplementaryBlockParameters n) : ℕ → BitString
  | 0 => List.replicate n false
  | j + 1 => complementaryStageWord P j ++
      complementaryStageBlockFrom P j (complementaryStageWord P j)

/-- The block appended between stages `j` and `j+1`.
N. Lutz, Section 6, zero-or-incompressible stage block. -/
noncomputable def complementaryStageBlock {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : BitString :=
  complementaryStageBlockFrom P j (complementaryStageWord P j)

/-- The proposition that stage `j` uses the zero branch.
N. Lutz, Section 6, the switch `J_j > n r_j`. -/
def complementaryStageUsesZero {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : Prop :=
  complementaryStageThreshold P j <
    complementaryStageJointComplexity P j (complementaryStageWord P j)

/-- The initial accumulated word is exactly `n` zeros.
N. Lutz, Section 6, initialization at `r_0 = 1`. -/
@[simp] theorem complementaryStageWord_zero {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    complementaryStageWord P 0 = List.replicate n false := rfl

/-- Each successor stage is its predecessor followed by its selected
block. N. Lutz, Section 6, finite-state recursion equation. -/
@[simp] theorem complementaryStageWord_succ {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    complementaryStageWord P (j + 1) =
      complementaryStageWord P j ++ complementaryStageBlock P j := rfl

/-- Every stage block has exactly `n(r_{j+1}-r_j)` bits.
N. Lutz, Section 6, block-length bookkeeping. -/
theorem complementaryStageBlock_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    (complementaryStageBlock P j).length =
      complementaryBlockBitLength P j :=
  complementaryStageBlockFrom_length P j (complementaryStageWord P j)

/-- The first geometric gap is empty, so the first appended block is
empty independently of the branch decision.
N. Lutz, Section 6, repeated initial scale convention. -/
theorem complementaryStageBlock_initial {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    complementaryStageBlock P 0 = [] := by
  apply List.length_eq_zero_iff.mp
  rw [complementaryStageBlock_length]
  simp [complementaryBlockBitLength, complementaryBlockGap,
    complementaryStageScale,
    complementaryScale_one P.ratio P.ratio_pos P.ratio_lt_one]

/-- The accumulated word at stage `j` has exactly `n r_j` bits.
N. Lutz, Section 6, finite-state length invariant. -/
theorem complementaryStageWord_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    (complementaryStageWord P j).length =
      n * complementaryStageScale P j := by
  induction j with
  | zero =>
      rw [complementaryStageWord_zero, List.length_replicate,
        complementaryStageScale, complementaryScale_zero]
      exact (Nat.mul_one n).symm
  | succ j ih =>
      rw [complementaryStageWord_succ, List.length_append, ih,
        complementaryStageBlock_length, complementaryBlockBitLength,
        complementaryBlockGap]
      have hle :
          complementaryStageScale P j ≤
            complementaryStageScale P (j + 1) :=
        complementaryScale_monotone P.ratio P.ratio_pos
          (Nat.le_succ j)
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]

/-- Every stage word is a prefix of its successor.
N. Lutz, Section 6, coherence at consecutive boundaries. -/
theorem complementaryStageWord_isPrefix_succ {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    List.IsPrefix (complementaryStageWord P j)
      (complementaryStageWord P (j + 1)) :=
  ⟨complementaryStageBlock P j,
    (complementaryStageWord_succ P j).symm⟩

/-- Earlier stage words are prefixes of all later stage words.
N. Lutz, Section 6, coherence of the finite-state recursion. -/
theorem complementaryStageWord_isPrefix {n : ℕ}
    (P : ComplementaryBlockParameters n) {j k : ℕ}
    (hjk : j ≤ k) :
    List.IsPrefix (complementaryStageWord P j)
      (complementaryStageWord P k) := by
  induction hjk with
  | refl => exact List.prefix_rfl
  | @step k hjk ih =>
      exact ih.trans (complementaryStageWord_isPrefix_succ P k)

/-- The selected stage block is zero exactly on the strict-threshold
branch, and otherwise is the chosen incompressible block.
N. Lutz, Section 6, finite-state branch alternatives. -/
theorem complementaryStageBlock_cases {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    (complementaryStageJointComplexity P j (complementaryStageWord P j) >
        complementaryStageThreshold P j ∧
      complementaryStageBlock P j =
        List.replicate (complementaryBlockBitLength P j) false) ∨
    (complementaryStageJointComplexity P j (complementaryStageWord P j) ≤
        complementaryStageThreshold P j ∧
      IsComplementaryIncompressibleBlock P
        (complementaryStageWord P j)
        (complementaryBlockBitLength P j)
        (complementaryStageBlock P j)) := by
  by_cases hcond :
      complementaryStageThreshold P j <
        complementaryStageJointComplexity P j (complementaryStageWord P j)
  · left
    refine ⟨hcond, ?_⟩
    unfold complementaryStageBlock complementaryStageBlockFrom
    rw [ite_eq_left hcond]
  · right
    refine ⟨Nat.le_of_not_gt hcond, ?_⟩
    unfold complementaryStageBlock complementaryStageBlockFrom
    rw [ite_eq_right hcond]
    exact complementaryRandomBlock_spec P (complementaryStageWord P j)
      (complementaryBlockBitLength P j)

/-- The bundled stage facts used by the later finite-complexity
arguments. N. Lutz, Section 6, finite construction state. -/
structure ComplementaryStageDescription {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) : Prop where
  /-- The accumulated context has length `n r_j`. -/
  context_length :
    (complementaryStageWord P j).length =
      complementaryStageThreshold P j
  /-- The selected block has the prescribed gap length. -/
  block_length :
    (complementaryStageBlock P j).length =
      complementaryBlockBitLength P j
  /-- Appending the block gives the next stage. -/
  next_word :
    complementaryStageWord P (j + 1) =
      complementaryStageWord P j ++ complementaryStageBlock P j
  /-- The branch inequality determines the zero or random block. -/
  alternatives :
    (complementaryStageJointComplexity P j (complementaryStageWord P j) >
        complementaryStageThreshold P j ∧
      complementaryStageBlock P j =
        List.replicate (complementaryBlockBitLength P j) false) ∨
    (complementaryStageJointComplexity P j (complementaryStageWord P j) ≤
        complementaryStageThreshold P j ∧
      IsComplementaryIncompressibleBlock P
        (complementaryStageWord P j)
        (complementaryBlockBitLength P j)
        (complementaryStageBlock P j))

/-- Every stage has one complete zero-or-incompressible description.
N. Lutz, Section 6, interface for the later block estimates. -/
theorem complementaryStage_description {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    ComplementaryStageDescription P j where
  context_length := by
    rw [complementaryStageWord_length]
    rfl
  block_length := complementaryStageBlock_length P j
  next_word := complementaryStageWord_succ P j
  alternatives := complementaryStageBlock_cases P j

private theorem complementaryStage_exists {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) :
    ∃ j : ℕ, r ≤ complementaryStageScale P j := by
  have htop := complementaryScale_tendsto P.ratio P.ratio_pos
  exact (htop.eventually_ge_atTop r).exists

private noncomputable def complementaryStageAt {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) : ℕ :=
  Nat.find (complementaryStage_exists P r)

private theorem complementaryStageAt_spec {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) :
    r ≤ complementaryStageScale P (complementaryStageAt P r) :=
  Nat.find_spec (complementaryStage_exists P r)

private theorem complementaryStageAt_mono {n : ℕ}
    (P : ComplementaryBlockParameters n) {r s : ℕ} (hrs : r ≤ s) :
    complementaryStageAt P r ≤ complementaryStageAt P s := by
  apply Nat.find_min'
  exact hrs.trans (complementaryStageAt_spec P s)

private theorem take_eq_of_isPrefix {α : Type*}
    {u v : List α} (h : List.IsPrefix u v) {k : ℕ}
    (hk : k ≤ u.length) :
    u.take k = v.take k := by
  have heq := List.prefix_iff_eq_take.mp h
  rw [heq, List.take_take, min_eq_left hk]

private noncomputable def complementaryInterpolatedWord {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) : BitString :=
  (complementaryStageWord P (complementaryStageAt P r)).take (n * r)

private theorem complementaryInterpolatedWord_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) :
    (complementaryInterpolatedWord P r).length = n * r := by
  unfold complementaryInterpolatedWord
  rw [List.length_take, complementaryStageWord_length]
  have hle := Nat.mul_le_mul_left n (complementaryStageAt_spec P r)
  rw [min_eq_left hle]

private theorem complementaryInterpolatedWord_isPrefix {n : ℕ}
    (P : ComplementaryBlockParameters n) {r s : ℕ} (hrs : r ≤ s) :
    List.IsPrefix (complementaryInterpolatedWord P r)
      (complementaryInterpolatedWord P s) := by
  apply List.prefix_iff_eq_take.mpr
  rw [complementaryInterpolatedWord_length]
  unfold complementaryInterpolatedWord
  rw [List.take_take,
    min_eq_left (Nat.mul_le_mul_left n hrs)]
  have hstage := complementaryStageWord_isPrefix P
    (complementaryStageAt_mono P hrs)
  apply take_eq_of_isPrefix hstage
  rw [complementaryStageWord_length]
  exact Nat.mul_le_mul_left n (complementaryStageAt_spec P r)

private theorem complementaryInterpolatedWord_stage {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    complementaryInterpolatedWord P (complementaryStageScale P j) =
      complementaryStageWord P j := by
  have hk :
      complementaryStageAt P (complementaryStageScale P j) ≤ j := by
    apply Nat.find_min'
    exact le_rfl
  have hprefix := complementaryStageWord_isPrefix P hk
  have hge := complementaryStageAt_spec P (complementaryStageScale P j)
  have hle := complementaryScale_monotone P.ratio P.ratio_pos hk
  have hscale :
      complementaryStageScale P
          (complementaryStageAt P (complementaryStageScale P j)) =
        complementaryStageScale P j :=
    le_antisymm hle hge
  have hlength :
      (complementaryStageWord P
          (complementaryStageAt P (complementaryStageScale P j))).length =
        (complementaryStageWord P j).length := by
    rw [complementaryStageWord_length, complementaryStageWord_length,
      hscale]
  have hword := hprefix.eq_of_length hlength
  unfold complementaryInterpolatedWord
  rw [hword, ← complementaryStageWord_length P j, List.take_length]

/-- The coherent family obtained by interpolating the stage words to
every coordinate precision.
N. Lutz, Section 6, passage from finite stages to an infinite word. -/
noncomputable def complementaryCoherentWords {n : ℕ}
    (P : ComplementaryBlockParameters n) : CoherentInterleavedWords n where
  word := complementaryInterpolatedWord P
  word_length := complementaryInterpolatedWord_length P
  word_isPrefix := fun h => complementaryInterpolatedWord_isPrefix P h

/-- At every geometric boundary, the coherent family is exactly the
finite state produced by the recursion.
N. Lutz, Section 6, recovery of the construction from the point. -/
theorem complementaryCoherentWords_stage {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    (complementaryCoherentWords P).word (complementaryStageScale P j) =
      complementaryStageWord P j :=
  complementaryInterpolatedWord_stage P j

/-- The interval slice between consecutive geometric boundaries is
exactly the selected stage block.
N. Lutz, Section 6, zero-or-random block structure. -/
theorem complementaryCoherentWords_stageSlice {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    ((complementaryCoherentWords P).word
      (complementaryStageScale P (j + 1))).drop
        (n * complementaryStageScale P j) =
      complementaryStageBlock P j := by
  rw [complementaryCoherentWords_stage,
    complementaryStageWord_succ,
    ← complementaryStageWord_length P j, List.drop_left]

/-- The infinite interleaved bit stream determined by the construction.
N. Lutz, Section 6, the complementary binary word. -/
def complementaryInfiniteWord {n : ℕ}
    (P : ComplementaryBlockParameters n) : ℕ → Bool :=
  coherentInterleavedWord P.positive (complementaryCoherentWords P)

/-- The Euclidean point determined by the complementary interleaving.
N. Lutz, Section 6, the constructed point `y`. -/
noncomputable def complementaryPoint {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    EuclideanSpace ℝ (Fin n) :=
  coherentInterleavedPoint P.positive (complementaryCoherentWords P)

/-- The constructed complementary point lies in the coordinatewise
unit cube. N. Lutz, Section 6, binary realization of `y`. -/
theorem complementaryPoint_mem_unitCube {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    IsUnitCubePoint (complementaryPoint P) :=
  coherentInterleavedPoint_mem_unitCube P.positive
    (complementaryCoherentWords P)

/-- The length-`n r_j` prefix of the infinite complementary word is
the accumulated stage word `Y_j`.
N. Lutz, Section 6, finite stages read from the constructed point. -/
theorem complementaryInfiniteWord_stagePrefix {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    binaryPrefix (complementaryInfiniteWord P)
        (n * complementaryStageScale P j) =
      complementaryStageWord P j := by
  unfold complementaryInfiniteWord
  rw [binaryPrefix_coherentInterleavedWord,
    complementaryCoherentWords_stage]

end

end Kolmogorov.PointToSet
