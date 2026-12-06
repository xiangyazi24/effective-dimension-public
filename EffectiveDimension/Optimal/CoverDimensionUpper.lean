/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverSplice
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hausdorff upper bounds from zero blocks in finite-word tables

For a fixed slope in (0,1), a table with arbitrarily late all-zero
blocks produces arbitrarily late zero intervals in every splice. The
copied-block point-dimension estimate applies to these intervals by
using the computable zero stream as the block source. Consequently the
lower point dimension is at most the slope, for every oracle. The
point-to-set principle gives the corresponding upper bound for every
set whose points admit such splice representations.

This is the zero-block case of D. M. Stull, *Optimal Oracles for
Point-to-Set Principles*, Lemmas 18 and 19. The pointwise estimate is
stated for arbitrary oracles, which is stronger than restricting to
oracles computing the schedule.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- The table has all-zero blocks at arbitrarily large indices.
Stull, Lemma 18, zero-word table requirement. -/
def CoverTableHasZeroBlocks (s : ℝ) (T : ℕ → Bool) : Prop :=
  ∀ N : ℕ, ∃ n > N,
    tableBlock (coverBlockLength s) T n =
      List.replicate (coverBlockLength s n) false

/-- A cofinal sequence of indices at which the table has an all-zero
block. Stull, Lemma 18, infinitely many zero-block hits. -/
noncomputable def coverZeroBlockIndex
    (s : ℝ) (T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) : ℕ → ℕ
  | 0 => Classical.choose (hzero 0)
  | n + 1 =>
      Classical.choose (hzero (coverZeroBlockIndex s T hzero n))

/-- The initial selected zero block occurs after index zero.
Stull, Lemma 18. -/
theorem coverZeroBlockIndex_zero_lt
    (s : ℝ) (T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) :
    0 < coverZeroBlockIndex s T hzero 0 := by
  exact (Classical.choose_spec (hzero 0)).1

/-- Every selected zero block occurs strictly after the preceding
selected block. Stull, Lemma 18. -/
theorem coverZeroBlockIndex_succ_gt
    (s : ℝ) (T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) (n : ℕ) :
    coverZeroBlockIndex s T hzero n <
      coverZeroBlockIndex s T hzero (n + 1) := by
  exact (Classical.choose_spec
    (hzero (coverZeroBlockIndex s T hzero n))).1

/-- The selected zero-block indices form a strictly increasing
sequence. Stull, Lemma 18, cofinal zero blocks. -/
theorem coverZeroBlockIndex_strictMono
    (s : ℝ) (T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) :
    StrictMono (coverZeroBlockIndex s T hzero) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact coverZeroBlockIndex_succ_gt s T hzero n

/-- The selected zero-block indices dominate their sequence indices.
Stull, Lemma 18. -/
theorem coverZeroBlockIndex_ge
    (s : ℝ) (T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) (n : ℕ) :
    n ≤ coverZeroBlockIndex s T hzero n := by
  induction n with
  | zero =>
      exact Nat.zero_le _
  | succ n ih =>
      exact (Nat.succ_le_succ ih).trans
        (Nat.succ_le_of_lt
          (coverZeroBlockIndex_succ_gt s T hzero n))

/-- The selected zero-block indices tend to infinity.
Stull, Lemma 18. -/
theorem coverZeroBlockIndex_tendsto
    (s : ℝ) (T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) :
    Tendsto (coverZeroBlockIndex s T hzero) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hn.trans (coverZeroBlockIndex_ge s T hzero n)

/-- A table zero block is the all-false finite word in the ofFn
convention used by the splice. Stull, Lemma 18. -/
private theorem coverTableZeroBlock_ofFn
    (s : ℝ) (T : ℕ → Bool) (n : ℕ)
    (hzero :
      tableBlock (coverBlockLength s) T n =
        List.replicate (coverBlockLength s n) false) :
    tableBlock (coverBlockLength s) T n =
      List.ofFn (fun _ : Fin (coverBlockLength s n) => false) := by
  have hword :
      List.replicate (coverBlockLength s n) false =
        List.ofFn (fun _ : Fin (coverBlockLength s n) => false) := by
    apply List.ext_get
    · simp
    · intro i hi₁ hi₂
      simp
  exact hzero.trans hword

/-- The splice has zero bits throughout each selected zero block.
Stull, Lemma 18, zero-block splice identity. -/
theorem coverSplice_selected_zero_block
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T)
    (n i : ℕ)
    (hi : stullBlockStart s (coverZeroBlockIndex s T hzero n) ≤ i)
    (hend : i < stullBlockEnd s (coverZeroBlockIndex s T hzero n)) :
    coverSplice s own T i = false := by
  let k := coverZeroBlockIndex s T hzero n
  have hblock :
      tableBlock (coverBlockLength s) T k =
        List.replicate (coverBlockLength s k) false := by
    dsimp only [k]
    cases n with
    | zero =>
        exact (Classical.choose_spec (hzero 0)).2
    | succ n =>
        exact (Classical.choose_spec
          (hzero (coverZeroBlockIndex s T hzero n))).2
  have hword := coverTableZeroBlock_ofFn s T k hblock
  have hstart : stullBlockStart s k ≤ i := hi
  have hfinish : i < stullBlockEnd s k := hend
  have hinterval := stullBlockStart_le_end hs hsone k
  have hoffset :
      i - stullBlockStart s k < coverBlockLength s k := by
    dsimp only [coverBlockLength]
    omega
  have hbit :=
    coverSplice_zero_hit hs hsone own T k hword
      (i - stullBlockStart s k) hoffset
  have hcoordinate :
      stullBlockStart s k + (i - stullBlockStart s k) = i := by
    omega
  rw [hcoordinate] at hbit
  exact hbit

/-- Every sufficiently late copying block has positive length,
because the left-to-right endpoint ratio tends to a number below
one. Stull, Lemma 19, asymptotic block geometry. -/
private theorem stullZeroBlock_eventually_pos
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    ∃ N : ℕ, ∀ n ≥ N,
      stullBlockStart s n < stullBlockEnd s n := by
  let t : ℝ := (s + 1) / 2
  have hst : s < t := by
    dsimp only [t]
    linarith
  have htone : t < 1 := by
    dsimp only [t]
    linarith
  have heventually :
      ∀ᶠ n : ℕ in atTop,
        (stullBlockStart s n : ℝ) /
          (stullBlockEnd s n : ℝ) < t :=
    (tendsto_order.1 (stullBlock_ratio_tendsto hs hsone)).2
      t hst
  obtain ⟨N, hN⟩ := eventually_atTop.1 heventually
  refine ⟨N, ?_⟩
  intro n hn
  have hratio := hN n hn
  have hbpos : (0 : ℝ) < (stullBlockEnd s n : ℝ) :=
    Nat.cast_pos.mpr (stullBlockEnd_pos hs hsone n)
  have hscaled :
      (stullBlockStart s n : ℝ) <
        t * (stullBlockEnd s n : ℝ) :=
    (div_lt_iff₀ hbpos).mp hratio
  have hstrict :
      t * (stullBlockEnd s n : ℝ) <
        (stullBlockEnd s n : ℝ) := by
    simpa only [one_mul] using
      (mul_lt_mul_of_pos_right htone hbpos)
  exact_mod_cast hscaled.trans hstrict

/-- Along the selected zero-block endpoints, the splice has lower
point dimension at most the prescribed slope. The estimate holds for
every oracle, not only an oracle computing the schedule.
Stull, Lemma 19, zero-block upper-bound argument. -/
theorem coverSplice_zeroBlock_pointDimension_upper
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) :
    ∀ B : Set ℕ,
      (staticPointDimensions (euclideanPresentation 1) B
        (euclideanOne (binaryReal (coverSplice s own T)))).1 ≤
          ENNReal.ofReal s := by
  intro B
  let k := coverZeroBlockIndex s T hzero
  let a : ℕ → ℕ := fun n => stullBlockStart s (k n)
  let b : ℕ → ℕ := fun n => stullBlockEnd s (k n)
  have hb : Tendsto b atTop atTop := by
    have hbase := stullBlockEnd_tendsto_atTop hs hsone
    have hindex := coverZeroBlockIndex_tendsto s T hzero
    exact hbase.comp hindex
  have hratio :
      Tendsto (fun n => (a n : ℝ) / (b n : ℝ))
        atTop (𝓝 s) := by
    have hbase := stullBlock_ratio_tendsto hs hsone
    have hindex := coverZeroBlockIndex_tendsto s T hzero
    simpa only [a, b, Function.comp_def] using hbase.comp hindex
  have hab : ∀ n, a n ≤ b n := by
    intro n
    exact stullBlockStart_le_end hs hsone (k n)
  have hzeroBits : ∀ n i, a n ≤ i → i < b n →
      coverSplice s own T i = false := by
    intro n i hleft hright
    exact coverSplice_selected_zero_block hs hsone own T hzero
      n i hleft hright
  have hw : HasCanonicalBinaryExpansion (coverSplice s own T) := by
    obtain ⟨M, hM⟩ := stullZeroBlock_eventually_pos hs hsone
    intro N
    let j : ℕ := max N M
    let k' : ℕ := coverZeroBlockIndex s T hzero j
    have hjk : j ≤ k' := coverZeroBlockIndex_ge s T hzero j
    have hMk : M ≤ k' := (le_max_right N M).trans hjk
    have hNk : N ≤ k' := (le_max_left N M).trans hjk
    have hstartIndex := stullBlockStart_index_le hs hsone k'
    have hNstart : N ≤ stullBlockStart s k' := by
      omega
    have hpositive :
        stullBlockStart s k' < stullBlockEnd s k' :=
      hM k' hMk
    refine ⟨stullBlockStart s k', hNstart, ?_⟩
    exact coverSplice_selected_zero_block hs hsone own T hzero
      j (stullBlockStart s k') (le_refl _) hpositive
  exact stullZeroBlock_pointDimension_upper B
    (coverSplice s own T) hw a b s hb hratio hab hzeroBits

/-- Every set of points admitting a splice representation with
arbitrarily late all-zero table blocks has Hausdorff dimension at most
the prescribed slope. Stull, Lemma 19 and the classical point-to-set
principle. -/
theorem coverSet_hausdorff_upper
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (E : Set (EuclideanSpace ℝ (Fin 1)))
    (hE : ∀ x ∈ E, ∃ own T : ℕ → Bool,
      CoverTableHasZeroBlocks s T ∧
      x = euclideanOne (binaryReal (coverSplice s own T))) :
    _root_.dimH E ≤ ENNReal.ofReal s := by
  apply (hausdorffLeSupPointDimension (euclideanPresentation 1) E
    (∅ : Set ℕ)).trans
  apply iSup₂_le
  intro x hx
  obtain ⟨own, T, hzero, rfl⟩ := hE x hx
  exact coverSplice_zeroBlock_pointDimension_upper hs hsone
    own T hzero ∅

end Kolmogorov.PointToSet
