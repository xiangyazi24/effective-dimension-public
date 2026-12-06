/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetBounds
import EffectiveDimension.SetTheory.CountablePredecessorJoins
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable oracle information for Stull's construction

The source family, spliced streams, and their Euclidean points are given
uniform names. One countable auxiliary oracle contains the current source
point, its exact binary digits, and both point and digit oracles for every
strictly earlier splice. Repeated predecessor assignments provide cofinal
copied-block subsequences. Computable source prefixes give the copied-block
upper estimate required in Stull's Hausdorff and nonoptimality arguments.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 18 through 20.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

universe u

/-- The recursively selected source family indexed by all binary oracles.
Stull, Lemma 18. -/
noncomputable def stullConstructionSource
    (O : CountablePredecessorOrder (Set ℕ)) :
    Set ℕ → EuclideanSpace ℝ (Fin 1) :=
  stullSource O (fun A => A) stullRelativeChoices

/-- The binary stream obtained by the transfinite block replacement.
Stull, Lemma 18. -/
noncomputable def stullConstructionStream (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (A : Set ℕ) : ℕ → Bool :=
  stullSplicedBits O (stullBlockStart s) (stullBlockEnd s)
    (stullConstructionSource O) A

/-- The real represented by a transfinite spliced stream.
Stull, Lemma 18. -/
noncomputable def stullConstructionReal (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (A : Set ℕ) : ℝ :=
  binaryReal (stullConstructionStream s O A)

/-- The one-coordinate Euclidean image of a transfinite spliced real.
Stull, Lemmas 19 and 20. -/
noncomputable def stullConstructionPoint (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ))
    (A : Set ℕ) : EuclideanSpace ℝ (Fin 1) :=
  euclideanOne (stullConstructionReal s O A)

/-- The recursively selected source is random relative to its current
oracle and all earlier oracle-source data. Stull, Lemma 18. -/
theorem stullConstructionSource_random
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    IsRelativePrefixRandom
      (stullRandomnessOracle O (fun B => B)
        (stullConstructionSource O) A)
      (stullConstructionSource O A) := by
  simpa only [stullConstructionSource] using
    stullSource_isRelativePrefixRandom
      O (fun B : Set ℕ => B) stullRelativeChoices A

/-- Every stream in the construction has the canonical binary expansion.
Stull, Lemma 19. -/
theorem stullConstructionStream_canonical {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    HasCanonicalBinaryExpansion (stullConstructionStream s O A) := by
  simpa only [stullConstructionSource, stullConstructionStream] using
    stullSplicedBits_canonical hs hsone O
      (fun B : Set ℕ => B) stullRelativeChoices A

/-- The constructed set is exactly the range of the named spliced reals.
Stull, Lemma 18. -/
theorem stullSet_eq_range (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ)) :
    stullSet s O stullRelativeChoices =
      Set.range (stullConstructionReal s O) := rfl

/-- Every named spliced real belongs to the constructed set.
Stull, Lemma 18. -/
theorem stullConstructionReal_mem (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    stullConstructionReal s O A ∈ stullSet s O stullRelativeChoices := by
  rw [stullSet_eq_range]
  exact ⟨A, rfl⟩

/-- The true positions of a binary stream form its exact bit oracle.
Stull, Lemma 20. -/
def stullBitOracle (v : ℕ → Bool) : Set ℕ :=
  {i | v i = true}

/-- The generic bit oracle specializes to the source bit oracle used in
the transfinite recursion. Stull, Lemma 18. -/
@[simp] theorem stullBitOracle_source
    (x : EuclideanSpace ℝ (Fin 1)) :
    stullBitOracle (signedBinaryBit (x 0)) = stullBinaryOracle x := rfl

private def stullOraclePrefixAppend
    (z : BitString × BitString) : BitString := z.1 ++ z.2

private theorem stullOraclePrefixAppend_computable :
    Computable stullOraclePrefixAppend := by
  have h := Primrec.list_append.to_comp.comp
    (Computable.fst : Computable (@Prod.fst BitString BitString))
    (Computable.snd : Computable (@Prod.snd BitString BitString))
  exact h.of_eq fun _ => rfl

/-- An oracle computing a stream's true-position set computes all finite
prefixes uniformly in their lengths. Stull, Lemmas 19 and 20. -/
theorem stullBitOracle_prefix_computableIn
    (v : ℕ → Bool) (B : Set ℕ)
    (hB : charOracle (stullBitOracle v) ≤ᵀ charOracle B) :
    ComputableIn {charOracle B} (binaryPrefix v) := by
  classical
  have hquery : PartrecIn {charOracle B}
      (charOracle (stullBitOracle v)) := hB
  have htest := ((Primrec.beq.comp
    (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
    (Primrec.const 1)).to_comp.computableIn
      (O := {charOracle B})).to₂
  have hread := hquery.map htest
  have hbits := PartrecIn.of_eq_tot (g := v) hread (by
    intro i
    cases hvi : v i <;> simp [charOracle, stullBitOracle, hvi])
  have hsingleton : Computable (fun b : Bool => [b]) := by
    have h := (Primrec.list_cons.comp Primrec.id
      (Primrec.const ([] : BitString))).to_comp
    exact h.of_eq fun _ => rfl
  have hindex := ComputableIn.comp hbits
    (Computable.fst : Computable (@Prod.fst ℕ BitString)).computableIn
  have hlast := hsingleton.computableIn.comp hindex
  have hstep := stullOraclePrefixAppend_computable.computableIn.comp
    ((Computable.snd :
      Computable (@Prod.snd ℕ BitString)).computableIn.pair hlast)
  have hstepPair := hstep.comp
    (Computable.snd :
      Computable (@Prod.snd ℕ (ℕ × BitString))).computableIn
  have hrec := ComputableIn.nat_rec
    (Computable.id : Computable (@id ℕ)).computableIn
    (Computable.const ([] : BitString)).computableIn hstepPair.to₂
  exact hrec.of_eq fun n => by
    change Nat.rec ([] : BitString)
      (fun i w => w ++ [v i]) n = binaryPrefix v n
    induction n with
    | zero => rfl
    | succ n ih =>
        change Nat.rec ([] : BitString)
          (fun i w => w ++ [v i]) n ++ [v n] =
            binaryPrefix v (n + 1)
        rw [ih]
        simp only [binaryPrefix, List.range_succ,
          List.map_append, List.map_cons, List.map_nil]

/-- One countable oracle contains the current source point and digits,
and both point and digit information for every earlier splice.
Stull, Lemma 20. -/
noncomputable def stullConstructionAuxiliaryOracle (s : ℝ)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) : Set ℕ :=
  oracleJoin (pointOracle (stullConstructionSource O A))
    (oracleJoin (stullBinaryOracle (stullConstructionSource O A))
      (predecessorOracle O (fun B =>
        oracleJoin (pointOracle (stullConstructionPoint s O B))
          (stullBitOracle (stullConstructionStream s O B))) A))

/-- The auxiliary oracle computes the current source point oracle.
Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_computes_sourcePoint
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    charOracle (pointOracle (stullConstructionSource O A)) ≤ᵀ
      charOracle (stullConstructionAuxiliaryOracle s O A) :=
  oracle_joins _ _

/-- The auxiliary oracle computes the exact binary digits of the current
source. Stull, Lemmas 19 and 20. -/
theorem stullConstructionAuxiliaryOracle_computes_sourceBits
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    charOracle (stullBinaryOracle (stullConstructionSource O A)) ≤ᵀ
      charOracle (stullConstructionAuxiliaryOracle s O A) :=
  (oracle_joins _ _).trans (oracle_joins_right _ _)

/-- The auxiliary oracle computes the point oracle of every strictly
earlier splice. Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_computes_priorPoint
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ))
    (A B : Set ℕ) (hBA : O.r B A) :
    charOracle (pointOracle (stullConstructionPoint s O B)) ≤ᵀ
      charOracle (stullConstructionAuxiliaryOracle s O A) :=
  (oracle_joins _ _).trans
    ((predecessorOracle_computes O (fun C =>
      oracleJoin (pointOracle (stullConstructionPoint s O C))
        (stullBitOracle (stullConstructionStream s O C))) A B hBA).trans
      ((oracle_joins_right _ _).trans (oracle_joins_right _ _)))

/-- The auxiliary oracle computes the exact binary digits of every
strictly earlier splice. Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_computes_priorBits
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ))
    (A B : Set ℕ) (hBA : O.r B A) :
    charOracle (stullBitOracle (stullConstructionStream s O B)) ≤ᵀ
      charOracle (stullConstructionAuxiliaryOracle s O A) :=
  (oracle_joins_right _ _).trans
    ((predecessorOracle_computes O (fun C =>
      oracleJoin (pointOracle (stullConstructionPoint s O C))
        (stullBitOracle (stullConstructionStream s O C))) A B hBA).trans
      ((oracle_joins_right _ _).trans (oracle_joins_right _ _)))

/-- The auxiliary oracle computes all finite prefixes of the current
source uniformly. Stull, Lemmas 19 and 20. -/
theorem stullConstructionAuxiliaryOracle_sourcePrefix_computable
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    ComputableIn {charOracle (stullConstructionAuxiliaryOracle s O A)}
      (fun r => binaryPrefix
        (signedBinaryBit (stullConstructionSource O A 0)) r) := by
  apply stullBitOracle_prefix_computableIn
  simpa only [stullBitOracle_source] using
    stullConstructionAuxiliaryOracle_computes_sourceBits s O A

/-- Joining an arbitrary base oracle with the auxiliary oracle preserves
uniform computation of the current source prefixes. Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_sourcePrefix_computable_join
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ))
    (C A : Set ℕ) :
    ComputableIn
      {charOracle (oracleJoin C
        (stullConstructionAuxiliaryOracle s O A))}
      (fun r => binaryPrefix
        (signedBinaryBit (stullConstructionSource O A 0)) r) := by
  apply stullBitOracle_prefix_computableIn
  have h := stullConstructionAuxiliaryOracle_computes_sourceBits s O A
  simpa only [stullBitOracle_source] using
    h.trans (oracle_joins_right C
      (stullConstructionAuxiliaryOracle s O A))

/-- The auxiliary oracle computes all finite prefixes of every earlier
spliced stream uniformly. Stull, Lemma 20. -/
theorem stullConstructionAuxiliaryOracle_priorPrefix_computable
    (s : ℝ) (O : CountablePredecessorOrder (Set ℕ))
    (A B : Set ℕ) (hBA : O.r B A) :
    ComputableIn {charOracle (stullConstructionAuxiliaryOracle s O A)}
      (binaryPrefix (stullConstructionStream s O B)) :=
  stullBitOracle_prefix_computableIn _ _
    (stullConstructionAuxiliaryOracle_computes_priorBits s O A B hBA)

/-- The copied-block endpoint upper theorem's explicit source-prefix
premise is satisfied by the auxiliary oracle of the copied stage.
Stull, Lemmas 18 and 19. -/
theorem stullConstructionAuxiliaryOracle_copiedEndpoint_upper
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ))
    (C A : Set ℕ) (B : {B : Set ℕ // O.r B A})
    (hCanonical : HasCanonicalBinaryExpansion
      (stullConstructionStream s O A)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      stullPredecessorRepeat O A n = some B →
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin C (stullConstructionAuxiliaryOracle s O B.1))
        (stullConstructionPoint s O A)
        (dyadicRadius (stullBlockEnd s n)) : ℝ) ≤
        (stullBlockStart s n : ℝ) +
          D * Real.logb 2 ((stullBlockEnd s n : ℝ) + 2) + D := by
  simpa only [stullConstructionSource, stullConstructionStream,
    stullConstructionPoint, stullConstructionReal] using
    stullSplicedPoint_copiedEndpoint_upper hs hsone O
      (stullConstructionSource O)
      (oracleJoin C (stullConstructionAuxiliaryOracle s O B.1))
      A B hCanonical
      (stullConstructionAuxiliaryOracle_sourcePrefix_computable_join
        s O C B.1)

/-- A cofinal sequence of block indices assigned to one fixed
predecessor. Stull, Lemmas 18 through 20. -/
noncomputable def stullAssignedBlockIndex {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) : ℕ → ℕ
  | 0 => Classical.choose (stullPredecessorRepeat_often O a b 0)
  | n + 1 => Classical.choose
      (stullPredecessorRepeat_often O a b
        (stullAssignedBlockIndex O a b n + 1))

/-- Every selected block is assigned to the fixed predecessor.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlockIndex_assignment {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) (n : ℕ) :
    stullPredecessorRepeat O a (stullAssignedBlockIndex O a b n) = some b := by
  cases n with
  | zero =>
      exact (Classical.choose_spec
        (stullPredecessorRepeat_often O a b 0)).2
  | succ n =>
      exact (Classical.choose_spec
        (stullPredecessorRepeat_often O a b
          (stullAssignedBlockIndex O a b n + 1))).2

/-- Consecutive selected block indices strictly increase.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlockIndex_lt_succ {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) (n : ℕ) :
    stullAssignedBlockIndex O a b n <
      stullAssignedBlockIndex O a b (n + 1) := by
  have h := (Classical.choose_spec
    (stullPredecessorRepeat_often O a b
      (stullAssignedBlockIndex O a b n + 1))).1
  rw [stullAssignedBlockIndex]
  omega

/-- The selected block indices form a strictly increasing sequence.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlockIndex_strictMono {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    StrictMono (stullAssignedBlockIndex O a b) :=
  strictMono_nat_of_lt_succ (stullAssignedBlockIndex_lt_succ O a b)

/-- The selected block indices tend to infinity.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlockIndex_tendsto {α : Type u}
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    Tendsto (stullAssignedBlockIndex O a b) atTop atTop :=
  (stullAssignedBlockIndex_strictMono O a b).tendsto_atTop

/-- The left endpoints of the selected copied blocks.
Stull, Lemmas 18 through 20. -/
noncomputable def stullAssignedBlockStart {α : Type u}
    (s : ℝ) (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) (n : ℕ) : ℕ :=
  stullBlockStart s (stullAssignedBlockIndex O a b n)

/-- The right endpoints of the selected copied blocks.
Stull, Lemmas 18 through 20. -/
noncomputable def stullAssignedBlockEnd {α : Type u}
    (s : ℝ) (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) (n : ℕ) : ℕ :=
  stullBlockEnd s (stullAssignedBlockIndex O a b n)

/-- The right endpoint preceding each selected copied block.
Stull, Lemmas 19 and 20. -/
noncomputable def stullAssignedPreviousEnd {α : Type u}
    (s : ℝ) (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) (n : ℕ) : ℕ :=
  stullPreviousBlockEnd s (stullAssignedBlockIndex O a b n)

/-- Selected copied-block left endpoints tend to infinity.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlockStart_tendsto {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    Tendsto (stullAssignedBlockStart s O a b) atTop atTop :=
  (stullBlockStart_tendsto_atTop hs hsone).comp
    (stullAssignedBlockIndex_tendsto O a b)

/-- Selected copied-block right endpoints tend to infinity.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlockEnd_tendsto {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    Tendsto (stullAssignedBlockEnd s O a b) atTop atTop :=
  (stullBlockEnd_tendsto_atTop hs hsone).comp
    (stullAssignedBlockIndex_tendsto O a b)

/-- The endpoint ratio on selected copied blocks tends to the prescribed
slope. Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlock_ratio_tendsto {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    Tendsto (fun n =>
      (stullAssignedBlockStart s O a b n : ℝ) /
        (stullAssignedBlockEnd s O a b n : ℝ)) atTop (𝓝 s) := by
  have h : Tendsto (fun n =>
      (stullBlockStart s (stullAssignedBlockIndex O a b n) : ℝ) /
        (stullBlockEnd s (stullAssignedBlockIndex O a b n) : ℝ))
      atTop (𝓝 s) := by
    simpa only [Function.comp_def] using
      (stullBlock_ratio_tendsto hs hsone).comp
        (stullAssignedBlockIndex_tendsto O a b)
  simpa only [stullAssignedBlockStart, stullAssignedBlockEnd] using h

/-- The preceding endpoint is negligible relative to the selected block
start. Stull, Lemmas 19 and 20. -/
theorem stullAssignedPreviousEnd_start_ratio_tendsto
    {α : Type u} {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    Tendsto (fun n =>
      (stullAssignedPreviousEnd s O a b n : ℝ) /
        (stullAssignedBlockStart s O a b n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n =>
      (stullPreviousBlockEnd s (stullAssignedBlockIndex O a b n) : ℝ) /
        (stullBlockStart s (stullAssignedBlockIndex O a b n) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (stullPreviousBlockEnd_ratio_tendsto hs hsone).comp
        (stullAssignedBlockIndex_tendsto O a b)
  simpa only [stullAssignedPreviousEnd, stullAssignedBlockStart] using h

/-- The preceding endpoint is negligible relative to the selected block
end. Stull, Lemma 20. -/
theorem stullAssignedPreviousEnd_end_ratio_tendsto
    {α : Type u} {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α) (a : α)
    (b : {b : α // O.r b a}) :
    Tendsto (fun n =>
      (stullAssignedPreviousEnd s O a b n : ℝ) /
        (stullAssignedBlockEnd s O a b n : ℝ)) atTop (𝓝 0) := by
  have hprev := stullAssignedPreviousEnd_start_ratio_tendsto
    hs hsone O a b
  have hratio := stullAssignedBlock_ratio_tendsto hs hsone O a b
  have h := hprev.mul hratio
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards with n
  have hstart : (stullAssignedBlockStart s O a b n : ℝ) ≠ 0 := by
    exact_mod_cast (stullBlockStart_pos hs hsone
      (stullAssignedBlockIndex O a b n)).ne'
  have hend : (stullAssignedBlockEnd s O a b n : ℝ) ≠ 0 := by
    exact_mod_cast (stullBlockEnd_pos hs hsone
      (stullAssignedBlockIndex O a b n)).ne'
  field_simp [hstart, hend]

/-- Every selected block copies the fixed predecessor's source digits.
Stull, Lemmas 18 through 20. -/
theorem stullAssignedBlock_copy {α : Type u} {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder α)
    (X : α → EuclideanSpace ℝ (Fin 1))
    (a : α) (b : {b : α // O.r b a}) (n k : ℕ)
    (hleft : stullAssignedBlockStart s O a b n ≤ k)
    (hright : k < stullAssignedBlockEnd s O a b n) :
    stullSplicedBits O (stullBlockStart s) (stullBlockEnd s) X a k =
      signedBinaryBit (X b.1 0) k := by
  exact stullSplicedBits_schedule_copy hs hsone O X a b
    (stullAssignedBlockIndex O a b n) k
    (stullAssignedBlockIndex_assignment O a b n) ⟨hleft, hright⟩

private theorem stullCopiedRange_split
    (w : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) :
    binaryPrefix w b = binaryPrefix w a ++
      (List.range (b - a)).map (fun i => w (a + i)) := by
  unfold binaryPrefix
  calc
    (List.range b).map w = (List.range (a + (b - a))).map w := by
      rw [Nat.add_sub_of_le hab]
    _ = (List.range a).map w ++
        (List.range (b - a)).map (fun i => w (a + i)) := by
      rw [List.range_add, List.map_append, List.map_map]
      rfl

/-- Reading off the copied source prefix from the spliced stream. Stull, Lemma 19. -/
theorem stullCopiedPrefix_eq
    (w v : ℕ → Bool) (a b : ℕ) (hab : a ≤ b)
    (hcopy : ∀ i : ℕ, a ≤ i → i < b → w i = v i) :
    binaryPrefix w b = binaryPrefix w a ++ (binaryPrefix v b).drop a := by
  rw [stullCopiedRange_split w a b hab,
    stullCopiedRange_split v a b hab]
  rw [List.drop_left' (by simp only [binaryPrefix_length])]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact hcopy (a + i) (by omega) (by
    have hir : i < b - a := List.mem_range.mp hi
    omega)

private def stullCopiedPrefixDrop (z : ℕ × BitString) : BitString :=
  z.2.drop z.1

private theorem stullCopiedPrefixDrop_computable :
    Computable stullCopiedPrefixDrop := by
  have h := Primrec.list_drop.to_comp.comp
    (Computable.fst : Computable (@Prod.fst ℕ BitString))
    (Computable.snd : Computable (@Prod.snd ℕ BitString))
  exact h.of_eq fun _ => rfl

private def stullCopiedPrefixDecoder
    (V : ℕ → BitString) (fs : List BitString) : BitString :=
  fs.getD 0 [] ++ (V (decodeBits (fs.getD 1 []))).drop
    (fs.getD 0 []).length

private theorem stullCopiedPrefixDecoder_computableIn
    (B : Set ℕ) (V : ℕ → BitString)
    (hV : ComputableIn {charOracle B} V) :
    ComputableIn {charOracle B} (stullCopiedPrefixDecoder V) := by
  have hhead := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 0)).to_comp
  have hlast := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 1)).to_comp
  have hindex := decodeBits_computable.comp hlast
  have hsource := hV.comp hindex.computableIn
  have hlength := Computable.list_length.comp hhead
  have htail := stullCopiedPrefixDrop_computable.computableIn.comp
    (hlength.computableIn.pair hsource)
  have h := stullOraclePrefixAppend_computable.computableIn.comp
    (hhead.computableIn.pair htail)
  exact h.of_eq fun _ => rfl

/-- Copying from an oracle-computable source costs only the literal
prefix before the block and logarithmic endpoint information.
Stull, Lemmas 19 and 20. -/
theorem stullCopiedBlock_binaryPrefix_upper
    (B : Set ℕ) (v : ℕ → Bool)
    (hv : ComputableIn {charOracle B} (binaryPrefix v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → Bool) (a b : ℕ),
      a ≤ b →
      (∀ i : ℕ, a ≤ i → i < b → w i = v i) →
      (oracleComplexity B (binaryPrefix w b) : ℝ) ≤
        (a : ℝ) + C * Real.logb 2 ((b : ℝ) + 2) + C := by
  have hF := (stullCopiedPrefixDecoder_computableIn
    B (binaryPrefix v) hv).partrecIn
  obtain ⟨cDecode, hDecode⟩ := oracle_tuple_bounds_composition B 2
    (fun fs => Part.some (stullCopiedPrefixDecoder (binaryPrefix v) fs)) hF
  obtain ⟨cLiteral, hLiteral⟩ := oracleComplexity_le_length_add_log B
  obtain ⟨cHeader, hHeader⟩ := oracleNatComplexity_log_bound B
  let C : ℝ := 4 + |cLiteral| + |cHeader| + (cDecode : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro w a b hab hcopy
  have hdecode : stullCopiedPrefixDecoder (binaryPrefix v)
      [binaryPrefix w a, natBits b] = binaryPrefix w b := by
    change binaryPrefix w a ++
      (binaryPrefix v (decodeBits (natBits b))).drop
        (binaryPrefix w a).length = binaryPrefix w b
    rw [show decodeBits (natBits b) = b by
      simpa only [natBits] using decodeBits_natBits b, binaryPrefix_length]
    exact (stullCopiedPrefix_eq w v a b hab hcopy).symm
  have hout : binaryPrefix w b ∈ Part.some
      (stullCopiedPrefixDecoder (binaryPrefix v)
        [binaryPrefix w a, natBits b]) := by
    rw [hdecode]
    exact Part.mem_some _
  have hcode := hDecode [binaryPrefix w a, natBits b]
    (binaryPrefix w b) (by simp) hout
  simp only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hcode
  have hcost : (oracleComplexity B (binaryPrefix w b) : ℝ) ≤
      (oracleComplexity B (binaryPrefix w a) : ℝ) +
        (oracleNatComplexity B b : ℝ) + (cDecode : ℝ) := by
    exact_mod_cast hcode
  have hliteral := hLiteral (binaryPrefix w a)
  rw [binaryPrefix_length] at hliteral
  have hheader := hHeader b
  have hlogA : Real.logb 2 ((a : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show a + 1 ≤ b + 2 by omega)
  have hlogB : Real.logb 2 ((b : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hlog : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hfour : (4 : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cLiteral, abs_nonneg cHeader,
      Nat.cast_nonneg (α := ℝ) cDecode]
  have hscale := mul_le_mul_of_nonneg_right hfour hlog
  have hconst : cLiteral + cHeader + (cDecode : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cLiteral, le_abs_self cHeader]
  linarith only [hcost, hliteral, hheader, hlogA, hlogB, hscale, hconst]

/-- A canonical stream with an oracle-computable copied block has the
corresponding Euclidean endpoint upper bound. Stull, Lemmas 19 and 20. -/
theorem stullCopiedBlock_precision_upper
    (B : Set ℕ) (v : ℕ → Bool)
    (hv : ComputableIn {charOracle B} (binaryPrefix v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → Bool),
      HasCanonicalBinaryExpansion w → ∀ a b : ℕ,
      1 ≤ b → a ≤ b →
      (∀ i : ℕ, a ≤ i → i < b → w i = v i) →
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (binaryReal w)) (dyadicRadius b) : ℝ) ≤
          (a : ℝ) + C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cWord, hcWord, hWord⟩ :=
    stullCopiedBlock_binaryPrefix_upper B v hv
  obtain ⟨cPoint, hcPoint, hPoint⟩ :=
    stullBinaryPrefix_precision_equiv B
  refine ⟨cWord + cPoint, add_nonneg hcWord hcPoint, ?_⟩
  intro w hw a b hb hab hcopy
  have hword := hWord w a b hab hcopy
  have hpoint := (abs_le.mp (hPoint w hw b hb)).1
  nlinarith only [hword, hpoint]

/-- The logarithm of the block end over the block end tends to zero. Stull, Lemma 19. -/
theorem stullCopiedBlock_logarithm_tendsto_zero :
    Tendsto (fun r : ℕ =>
      Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop
    (b := 2) 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 2
        tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, pow_one, one_mul,
    add_neg_cancel_right] using h

/-- Cofinal copied blocks with endpoint ratio tending to a slope bound
the lower point dimension by that slope. Stull, Lemma 19. -/
theorem stullCopiedBlock_pointDimension_upper
    (B : Set ℕ) (v : ℕ → Bool)
    (hv : ComputableIn {charOracle B} (binaryPrefix v))
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (a b : ℕ → ℕ) (s : ℝ)
    (hb : Tendsto b atTop atTop)
    (hratio : Tendsto (fun j =>
      (a j : ℝ) / (b j : ℝ)) atTop (𝓝 s))
    (hab : ∀ j, a j ≤ b j)
    (hcopy : ∀ j i, a j ≤ i → i < b j → w i = v i) :
    (staticPointDimensions (euclideanPresentation 1) B
      (euclideanOne (binaryReal w))).1 ≤ ENNReal.ofReal s := by
  obtain ⟨C, _, hC⟩ := stullCopiedBlock_precision_upper B v hv
  have hlog := stullCopiedBlock_logarithm_tendsto_zero.comp hb
  have hconst : Tendsto (fun j => C / (b j : ℝ)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.comp hb) C
  have hrate : Tendsto (fun j =>
      (a j : ℝ) / (b j : ℝ) +
        C * (Real.logb 2 ((b j : ℝ) + 2) / (b j : ℝ)) +
        C / (b j : ℝ)) atTop (𝓝 s) := by
    simpa using (hratio.add (hlog.const_mul C)).add hconst
  have hnorm : ∀ᶠ j : ℕ in atTop,
      normalizedPrecisionComplexity (euclideanPresentation 1) B
        (euclideanOne (binaryReal w)) (dyadicRadius (b j)) ≤
      ENNReal.ofReal ((a j : ℝ) / (b j : ℝ) +
        C * (Real.logb 2 ((b j : ℝ) + 2) / (b j : ℝ)) +
        C / (b j : ℝ)) := by
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with j hj
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      (euclideanPresentation 1) B (euclideanOne (binaryReal w)) (b j) hj]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((a j : ℝ) + C * Real.logb 2 ((b j : ℝ) + 2) + C) /
          (b j : ℝ) := div_le_div_of_nonneg_right
            (hC w hw (a j) (b j) hj (hab j) (hcopy j))
            (Nat.cast_nonneg (b j))
      _ = _ := by ring
  rw [dimension_along_scales
    (euclideanPresentation 1) B (euclideanOne (binaryReal w))
    dyadicRadius dyadicRadius_pos
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_dyadicRadius_succ_div]
  calc
    _ ≤ liminf (fun j => normalizedPrecisionComplexity
        (euclideanPresentation 1) B (euclideanOne (binaryReal w))
          (dyadicRadius (b j))) atTop := hb.liminf_le_liminf_comp
    _ ≤ liminf (fun j => ENNReal.ofReal
        ((a j : ℝ) / (b j : ℝ) +
          C * (Real.logb 2 ((b j : ℝ) + 2) / (b j : ℝ)) +
          C / (b j : ℝ))) atTop := liminf_le_liminf hnorm
    _ = ENNReal.ofReal s := (ENNReal.tendsto_ofReal hrate).liminf_eq

private theorem stullZeroPrefix_computable :
    Computable (binaryPrefix (fun _ => false)) := by
  have h := Primrec.list_map
    (Primrec.list_range : Primrec (List.range : ℕ → List ℕ))
    (Primrec₂.const false)
  exact h.to_comp.of_eq fun _ => rfl

/-- Zero-filled blocks obey the same endpoint dimension bound as copied
blocks. Stull, Lemma 19, initial-stage case. -/
theorem stullZeroBlock_pointDimension_upper
    (B : Set ℕ) (w : ℕ → Bool)
    (hw : HasCanonicalBinaryExpansion w)
    (a b : ℕ → ℕ) (s : ℝ)
    (hb : Tendsto b atTop atTop)
    (hratio : Tendsto (fun j =>
      (a j : ℝ) / (b j : ℝ)) atTop (𝓝 s))
    (hab : ∀ j, a j ≤ b j)
    (hzero : ∀ j i, a j ≤ i → i < b j → w i = false) :
    (staticPointDimensions (euclideanPresentation 1) B
      (euclideanOne (binaryReal w))).1 ≤ ENNReal.ofReal s :=
  stullCopiedBlock_pointDimension_upper B (fun _ => false)
    stullZeroPrefix_computable.computableIn w hw a b s hb hratio hab hzero

end Kolmogorov.PointToSet
