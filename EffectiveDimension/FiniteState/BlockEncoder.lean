/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.PrefixCode
import EffectiveDimension.FiniteState.Machines
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop


/-!
# The buffered block encoder

Given a finite-state gambler, a block length `K ≥ 1` and, for each gambler state, an
injective prefix-free codebook on `K`-bit blocks, `blockEncoder` is the finite-state
transducer whose states are (gambler state, buffer of fewer than `K` bits): it emits nothing
until a block completes, then the codeword of that block for the current gambler state, and
moves the gambler state along the block. Its output on full blocks followed by a short tail
is the concatenation of the block codewords along the block states
(`blockEncoder_output_word`, `blockEncoder_output_length`), and it is information-lossless
because codewords parse uniquely and the final state stores the unfinished tail
(`blockEncoder_isInformationLossless`). Dai–Lathrop–Lutz–Mayordomo (2004), Section 7.
-/

namespace Kolmogorov.Gale

/-- A buffer stores a binary word of length strictly below the block length.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
abbrev BlockBuffer (K : ℕ) : Type := Σ t : Fin K, Fin t → Bool

/-- The state of a block encoder consists of a gambler state and a partial block.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
abbrev BlockState (k K : ℕ) : Type := Fin k × BlockBuffer K

/-- Number the finite states of the buffered block encoder.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def blockStateEquiv (k K : ℕ) :
    BlockState k K ≃ Fin (Fintype.card (BlockState k K)) :=
  Fintype.equivFin (BlockState k K)

/-- Read the bits stored in a finite dependent buffer.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def bufferWord {K : ℕ} (β : BlockBuffer K) : BitString :=
  List.ofFn β.2

/-- Represent a short binary word as a dependent finite buffer.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def bufferOfWord {K : ℕ} (w : BitString) (hw : w.length < K) : BlockBuffer K :=
  ⟨⟨w.length, hw⟩, w.get⟩

@[simp] private theorem bufferWord_bufferOfWord {K : ℕ}
    (w : BitString) (hw : w.length < K) :
    bufferWord (bufferOfWord w hw) = w := by
  simp [bufferWord, bufferOfWord]

private theorem bufferWord_length_lt {K : ℕ} (β : BlockBuffer K) :
    (bufferWord β).length < K := by
  simp [bufferWord]

/-- The empty buffer for a strictly positive block length.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def emptyBuffer (K : ℕ) (hK : 0 < K) : BlockBuffer K :=
  bufferOfWord ([] : BitString) (by simpa using hK)

private def wordTuple {K : ℕ} (w : BitString) (h : w.length = K) :
    Fin K → Bool :=
  fun i => w.get (Fin.cast h.symm i)

private theorem ofFn_wordTuple {K : ℕ} (w : BitString)
    (h : w.length = K) : List.ofFn (wordTuple w h) = w := by
  have htuple : List.ofFn (wordTuple w h) = w := by
    exact (List.ofFn_congr h w.get).symm.trans (List.ofFn_get w)
  exact htuple

private theorem wordTuple_congr {K : ℕ} {w w' : BitString} (h : w = w')
    (hw : w.length = K) (hw' : w'.length = K) :
    wordTuple w hw = wordTuple w' hw' := by
  subst h
  rfl

private theorem wordTuple_ofFn {K : ℕ} (u : Fin K → Bool)
    (h : (List.ofFn u).length = K) :
    wordTuple (List.ofFn u) h = u := by
  apply List.ofFn_injective
  exact ofFn_wordTuple (List.ofFn u) h

private def blockStep {k K : ℕ} (G : FiniteStateGambler k)
    (hK : 0 < K) (code : Fin k → (Fin K → Bool) → BitString)
    (s : BlockState k K) (b : Bool) : BlockState k K × BitString :=
  let w : BitString := bufferWord s.2 ++ [b]
  if hw : w.length < K then
    ((s.1, bufferOfWord w hw), [])
  else
    let hlen : w.length = K := by
      have hb : (bufferWord s.2).length < K := bufferWord_length_lt s.2
      have hl : w.length = (bufferWord s.2).length + 1 := by
        simp [w]
      omega
    ((G.runFrom s.1 w, emptyBuffer K hK), code s.1 (wordTuple w hlen))

private theorem blockStep_short {k K : ℕ} (G : FiniteStateGambler k)
    (hK : 0 < K) (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (w : BitString) (hw : w.length < K)
    (b : Bool) (hwb : (w ++ [b]).length < K) :
    blockStep G hK code (q, bufferOfWord w hw) b =
      ((q, bufferOfWord (w ++ [b]) hwb), []) := by
  have hlt : w.length + 1 < K := by
    simpa only [List.length_append, List.length_singleton] using hwb
  simp [blockStep, bufferWord_bufferOfWord, hlt]

private theorem blockStep_full {k K : ℕ} (G : FiniteStateGambler k)
    (hK : 0 < K) (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (w : BitString) (hw : w.length < K)
    (b : Bool) (hwb : (w ++ [b]).length = K) :
    blockStep G hK code (q, bufferOfWord w hw) b =
      ((G.runFrom q (w ++ [b]), emptyBuffer K hK),
        code q (wordTuple (w ++ [b]) hwb)) := by
  have hn : ¬ (w ++ [b]).length < K := by omega
  have hn' : ¬ w.length + 1 < K := by
    simpa only [List.length_append, List.length_singleton] using hn
  simp [blockStep, bufferWord_bufferOfWord, hn']
  exact congrArg (code q) (wordTuple_congr (by simp [bufferWord_bufferOfWord]) _ _)

/-- Encode complete blocks, postponing output until a block is full; the
finite state stores the gambler state and a buffer of fewer than K bits.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def blockEncoder {k : ℕ} (G : FiniteStateGambler k)
    (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString) :
    FiniteStateTransducer (Fintype.card (BlockState k K)) where
  initial := blockStateEquiv k K (G.initial, emptyBuffer K hK)
  next := fun i b =>
    blockStateEquiv k K
      (blockStep G hK code ((blockStateEquiv k K).symm i) b).1
  emit := fun i b =>
    (blockStep G hK code ((blockStateEquiv k K).symm i) b).2

private theorem blockEncoder_runFrom_single {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (s : BlockState k K) (b : Bool) :
    (blockEncoder G K hK code).runFrom (blockStateEquiv k K s) [b] =
      blockStateEquiv k K (blockStep G hK code s b).1 := by
  simp [FiniteStateTransducer.runFrom, blockEncoder]

private theorem blockEncoder_outputFrom_single {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (s : BlockState k K) (b : Bool) :
    (blockEncoder G K hK code).outputFrom (blockStateEquiv k K s) [b] =
      (blockStep G hK code s b).2 := by
  simp [FiniteStateTransducer.outputFrom, blockEncoder]

private theorem blockEncoder_short {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString) (q : Fin k) :
    ∀ (w : BitString) (hw : w.length < K),
      (blockEncoder G K hK code).runFrom
          (blockStateEquiv k K (q, emptyBuffer K hK)) w =
        blockStateEquiv k K (q, bufferOfWord w hw) ∧
      (blockEncoder G K hK code).outputFrom
          (blockStateEquiv k K (q, emptyBuffer K hK)) w = [] := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro hw
      constructor <;> rfl
  | append_singleton xs b ih =>
      intro hw
      have hx : xs.length < K := by
        have hl : (xs ++ [b]).length < K := hw
        simp only [List.length_append, List.length_singleton] at hl
        omega
      obtain ⟨hstate, hout⟩ := ih hx
      have hs := blockStep_short G hK code q xs hx b hw
      constructor
      · rw [FiniteStateTransducer.runFrom_append, hstate,
          blockEncoder_runFrom_single, hs]
      · rw [FiniteStateTransducer.outputFrom_append, hstate, hout,
          blockEncoder_outputFrom_single, hs]
        rfl

private theorem blockEncoder_full {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (w : BitString) (hw : w.length = K) :
    (blockEncoder G K hK code).runFrom
        (blockStateEquiv k K (q, emptyBuffer K hK)) w =
      blockStateEquiv k K (G.runFrom q w, emptyBuffer K hK) ∧
    (blockEncoder G K hK code).outputFrom
        (blockStateEquiv k K (q, emptyBuffer K hK)) w =
      code q (wordTuple w hw) := by
  have hwne : w ≠ [] := by
    intro he
    have hz : K = 0 := by simpa [he] using hw.symm
    omega
  let xs : BitString := w.dropLast
  let b : Bool := w.getLast hwne
  have hconcat : xs ++ [b] = w := List.dropLast_append_getLast hwne
  have hx : xs.length < K := by
    have hl : xs.length + 1 = w.length := by
      have hl' := congrArg List.length hconcat
      simpa using hl'
    omega
  obtain ⟨hstate, hout⟩ := blockEncoder_short G K hK code q xs hx
  have hstep : blockStep G hK code (q, bufferOfWord xs hx) b =
      ((G.runFrom q w, emptyBuffer K hK), code q (wordTuple w hw)) := by
    have hl : (xs ++ [b]).length = K := by
      rw [hconcat]
      exact hw
    have hs := blockStep_full G hK code q xs hx b hl
    have htuple : wordTuple (xs ++ [b]) hl = wordTuple w hw := by
      apply List.ofFn_injective
      simpa only [ofFn_wordTuple] using hconcat
    have hpairs :
        ((G.runFrom q (xs ++ [b]), emptyBuffer K hK),
          code q (wordTuple (xs ++ [b]) hl)) =
        ((G.runFrom q w, emptyBuffer K hK),
          code q (wordTuple w hw)) := by
      rw [htuple, hconcat]
    exact hs.trans hpairs
  constructor
  · calc
      (blockEncoder G K hK code).runFrom
          (blockStateEquiv k K (q, emptyBuffer K hK)) w =
        (blockEncoder G K hK code).runFrom
          (blockStateEquiv k K (q, emptyBuffer K hK)) (xs ++ [b]) := by
            rw [hconcat]
      _ = (blockEncoder G K hK code).runFrom
          ((blockEncoder G K hK code).runFrom
            (blockStateEquiv k K (q, emptyBuffer K hK)) xs) [b] := by
            rw [FiniteStateTransducer.runFrom_append]
      _ = (blockEncoder G K hK code).runFrom
          (blockStateEquiv k K (q, bufferOfWord xs hx)) [b] := by
            rw [hstate]
      _ = blockStateEquiv k K (G.runFrom q w, emptyBuffer K hK) := by
            rw [blockEncoder_runFrom_single, hstep]
  · calc
      (blockEncoder G K hK code).outputFrom
          (blockStateEquiv k K (q, emptyBuffer K hK)) w =
        (blockEncoder G K hK code).outputFrom
          (blockStateEquiv k K (q, emptyBuffer K hK)) (xs ++ [b]) := by
            rw [hconcat]
      _ = (blockEncoder G K hK code).outputFrom
            (blockStateEquiv k K (q, emptyBuffer K hK)) xs ++
          (blockEncoder G K hK code).outputFrom
            ((blockEncoder G K hK code).runFrom
              (blockStateEquiv k K (q, emptyBuffer K hK)) xs) [b] := by
            rw [FiniteStateTransducer.outputFrom_append]
      _ = [] ++ (blockEncoder G K hK code).outputFrom
            (blockStateEquiv k K (q, bufferOfWord xs hx)) [b] := by
            rw [hout, hstate]
      _ = code q (wordTuple w hw) := by
            rw [blockEncoder_outputFrom_single, hstep]
            rfl

private theorem blockEncoder_fullTuple {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (u : Fin K → Bool) :
    (blockEncoder G K hK code).runFrom
        (blockStateEquiv k K (q, emptyBuffer K hK)) (List.ofFn u) =
      blockStateEquiv k K (G.runFrom q (List.ofFn u), emptyBuffer K hK) ∧
    (blockEncoder G K hK code).outputFrom
        (blockStateEquiv k K (q, emptyBuffer K hK)) (List.ofFn u) =
      code q u := by
  have hw : (List.ofFn u).length = K := by simp
  obtain ⟨hstate, hout⟩ :=
    blockEncoder_full G K hK code q (List.ofFn u) hw
  refine ⟨hstate, ?_⟩
  simpa [wordTuple_ofFn] using hout

/-- The gambler states at the beginnings of successive complete blocks.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def blockStates {k K : ℕ} (G : FiniteStateGambler k) (q : Fin k) :
    List (Fin K → Bool) → List (Fin k)
  | [] => []
  | u :: us => q :: blockStates G (G.runFrom q (List.ofFn u)) us

/-- The gambler state reached after a sequence of complete blocks.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def blockEndState {k K : ℕ} (G : FiniteStateGambler k) (q : Fin k) :
    List (Fin K → Bool) → Fin k
  | [] => q
  | u :: us => blockEndState G (G.runFrom q (List.ofFn u)) us

/-- Concatenate the codewords emitted at successive block-boundary states.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def blockEncoded {k K : ℕ} (G : FiniteStateGambler k)
    (code : Fin k → (Fin K → Bool) → BitString) (q : Fin k) :
    List (Fin K → Bool) → BitString
  | [] => []
  | u :: us => code q u ++
      blockEncoded G code (G.runFrom q (List.ofFn u)) us

/-- The recursive block output is the concatenation indexed by the boundary-state list.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockEncoded_eq_flatten_states {k K : ℕ}
    (G : FiniteStateGambler k)
    (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (us : List (Fin K → Bool)) :
    blockEncoded G code q us =
      (List.zipWith (fun q u => code q u) (blockStates G q us) us).flatten := by
  induction us generalizing q with
  | nil => rfl
  | cons u us ih =>
      change code q u ++
          blockEncoded G code (G.runFrom q (List.ofFn u)) us =
        code q u ++
          (List.zipWith (fun q u => code q u)
            (blockStates G (G.runFrom q (List.ofFn u)) us) us).flatten
      rw [ih]

/-- The length of the block output is the sum of the corresponding codeword lengths.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockEncoded_length {k K : ℕ}
    (G : FiniteStateGambler k)
    (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (us : List (Fin K → Bool)) :
    (blockEncoded G code q us).length =
      (List.zipWith (fun q u => (code q u).length)
        (blockStates G q us) us).sum := by
  induction us generalizing q with
  | nil => rfl
  | cons u us ih =>
      change (code q u ++
          blockEncoded G code (G.runFrom q (List.ofFn u)) us).length =
        (code q u).length +
          (List.zipWith (fun q u => (code q u).length)
            (blockStates G (G.runFrom q (List.ofFn u)) us) us).sum
      rw [List.length_append, ih]

private theorem blockEncoder_blocks {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (q : Fin k) (us : List (Fin K → Bool)) :
    (blockEncoder G K hK code).outputFrom
        (blockStateEquiv k K (q, emptyBuffer K hK))
        (us.map List.ofFn).flatten = blockEncoded G code q us ∧
    (blockEncoder G K hK code).runFrom
        (blockStateEquiv k K (q, emptyBuffer K hK))
        (us.map List.ofFn).flatten =
      blockStateEquiv k K (blockEndState G q us, emptyBuffer K hK) := by
  induction us generalizing q with
  | nil =>
      constructor <;> rfl
  | cons u us ih =>
      obtain ⟨hstate, hout⟩ := blockEncoder_fullTuple G K hK code q u
      obtain ⟨houtTail, hrunTail⟩ := ih (G.runFrom q (List.ofFn u))
      constructor
      · change (blockEncoder G K hK code).outputFrom
            (blockStateEquiv k K (q, emptyBuffer K hK))
            (List.ofFn u ++ (us.map List.ofFn).flatten) =
          code q u ++
            blockEncoded G code (G.runFrom q (List.ofFn u)) us
        rw [FiniteStateTransducer.outputFrom_append, hout, hstate, houtTail]
      · change (blockEncoder G K hK code).runFrom
            (blockStateEquiv k K (q, emptyBuffer K hK))
            (List.ofFn u ++ (us.map List.ofFn).flatten) =
          blockStateEquiv k K
            (blockEndState G (G.runFrom q (List.ofFn u)) us, emptyBuffer K hK)
        rw [FiniteStateTransducer.runFrom_append, hstate, hrunTail]

private theorem blockEncoder_output_word {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (us : List (Fin K → Bool)) (r : BitString) (hr : r.length < K) :
    (blockEncoder G K hK code).output
        ((us.map List.ofFn).flatten ++ r) =
      blockEncoded G code G.initial us := by
  change (blockEncoder G K hK code).outputFrom
      (blockStateEquiv k K (G.initial, emptyBuffer K hK))
      ((us.map List.ofFn).flatten ++ r) =
    blockEncoded G code G.initial us
  rw [FiniteStateTransducer.outputFrom_append]
  obtain ⟨hout, hstate⟩ :=
    blockEncoder_blocks G K hK code G.initial us
  rw [hout, hstate]
  have htail :=
    (blockEncoder_short G K hK code
      (blockEndState G G.initial us) r hr).2
  rw [htail]
  simp

/-- Complete blocks emit their state-dependent prefix codewords; an incomplete
tail emits no bits. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockEncoder_output_blocks_tail {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (us : List (Fin K → Bool)) (r : BitString) (hr : r.length < K) :
    (blockEncoder G K hK code).output
        ((us.map List.ofFn).flatten ++ r) =
      (List.zipWith (fun q u => code q u)
        (blockStates G G.initial us) us).flatten := by
  rw [blockEncoder_output_word G K hK code us r hr]
  exact blockEncoded_eq_flatten_states G code G.initial us

/-- After complete blocks and a short tail, the finite state records the
boundary gambler state and precisely that tail.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockEncoder_run_blocks_tail {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (us : List (Fin K → Bool)) (r : BitString) (hr : r.length < K) :
    (blockEncoder G K hK code).run
        ((us.map List.ofFn).flatten ++ r) =
      blockStateEquiv k K
        (blockEndState G G.initial us, bufferOfWord r hr) := by
  change (blockEncoder G K hK code).runFrom
      (blockStateEquiv k K (G.initial, emptyBuffer K hK))
      ((us.map List.ofFn).flatten ++ r) =
    blockStateEquiv k K
      (blockEndState G G.initial us, bufferOfWord r hr)
  rw [FiniteStateTransducer.runFrom_append]
  rw [(blockEncoder_blocks G K hK code G.initial us).2]
  exact (blockEncoder_short G K hK code
    (blockEndState G G.initial us) r hr).1

private theorem blocks_length {K : ℕ} (us : List (Fin K → Bool)) :
    ((us.map List.ofFn).flatten).length = us.length * K := by
  induction us with
  | nil => simp
  | cons u us ih =>
      simp [ih, Nat.add_mul, Nat.add_comm]

/-- In a decomposition into length-K blocks and a shorter tail, the block
count and tail length are the quotient and remainder of input length.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockDecomposition_length (K : ℕ) (hK : 0 < K)
    (w : BitString) (us : List (Fin K → Bool)) (r : BitString)
    (hr : r.length < K)
    (hw : w = (us.map List.ofFn).flatten ++ r) :
    us.length = w.length / K ∧ r.length = w.length % K := by
  have hl : w.length = us.length * K + r.length := by
    rw [hw, List.length_append, blocks_length]
  have hl' : w.length = K * us.length + r.length := by
    calc
      w.length = us.length * K + r.length := hl
      _ = K * us.length + r.length := by rw [Nat.mul_comm us.length K]
  constructor
  · rw [hl', Nat.mul_add_div hK, Nat.div_eq_of_lt hr]
    simp
  · rw [hl', Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem exists_blocks_tail (K : ℕ) (hK : 0 < K) (w : BitString) :
    ∃ (us : List (Fin K → Bool)) (r : BitString),
      r.length < K ∧ w = (us.map List.ofFn).flatten ++ r := by
  suffices hp : ∀ n : ℕ, ∀ v : BitString, v.length = n →
      ∃ (us : List (Fin K → Bool)) (r : BitString),
        r.length < K ∧ v = (us.map List.ofFn).flatten ++ r from
    hp w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro v hv
      by_cases hshort : v.length < K
      · refine ⟨[], v, hshort, ?_⟩
        simp
      · have hle : K ≤ v.length := Nat.le_of_not_gt hshort
        let front : BitString := v.take K
        let back : BitString := v.drop K
        have hf : front.length = K := by
          simp [front, hle]
        have hback : back.length < n := by
          have hl : back.length = v.length - K := by simp [back]
          omega
        obtain ⟨us, r, hr, hdec⟩ :=
          ih back.length hback back rfl
        refine ⟨wordTuple front hf :: us, r, hr, ?_⟩
        change v = (List.ofFn (wordTuple front hf) ++
          (us.map List.ofFn).flatten) ++ r
        calc
          v = front ++ back := (List.take_append_drop K v).symm
          _ = front ++ ((us.map List.ofFn).flatten ++ r) := by
            rw [hdec]
          _ = (front ++ (us.map List.ofFn).flatten) ++ r := by
            simp only [List.append_assoc]
          _ = (List.ofFn (wordTuple front hf) ++
                (us.map List.ofFn).flatten) ++ r := by
            rw [ofFn_wordTuple]

private theorem finite_prefix_parse
    {α : Type*} [Fintype α]
    (c : α → BitString)
    (hinj : Function.Injective c)
    (hpf : Kolmogorov.IsPrefixFree (Set.range c))
    (i j : α) (x y : BitString)
    (hxy : c i ++ x = c j ++ y) :
    i = j ∧ x = y := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let d : Fin (Fintype.card α) → BitString := fun t => c (e.symm t)
  have hdi : Function.Injective d := by
    intro a b hab
    apply e.symm.injective
    exact hinj hab
  have hrange : Set.range d = Set.range c := by
    ext a
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨e t, ?_⟩
      simp [d]
  have hdpf : Kolmogorov.IsPrefixFree (Set.range d) := by
    rw [hrange]
    exact hpf
  have hh : d (e i) ++ x = d (e j) ++ y := by
    simpa [d] using hxy
  obtain ⟨he, ht⟩ := prefix_code_parse hdi hdpf (e i) (e j) x y hh
  exact ⟨e.injective he, ht⟩

private theorem block_code_ne_nil {k K : ℕ} (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (hinj : ∀ q, Function.Injective (code q))
    (hpf : ∀ q, Kolmogorov.IsPrefixFree (Set.range (code q)))
    (q : Fin k) (u : Fin K → Bool) : code q u ≠ [] := by
  intro hu
  let v : Fin K → Bool := fun i => !(u i)
  have huv : u ≠ v := by
    intro he
    have hbit := congrArg (fun f : Fin K → Bool => f ⟨0, hK⟩) he
    dsimp [v] at hbit
    cases hb : u ⟨0, hK⟩ <;> simp [hb] at hbit
  have hh : code q u ++ code q v = code q v ++ [] := by
    simp [hu]
  have heq := (finite_prefix_parse (code q) (hinj q) (hpf q)
    u v (code q v) [] hh).1
  exact huv heq

private theorem blockEncoded_injective {k K : ℕ}
    (G : FiniteStateGambler k) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (hinj : ∀ q, Function.Injective (code q))
    (hpf : ∀ q, Kolmogorov.IsPrefixFree (Set.range (code q)))
    (us : List (Fin K → Bool)) :
    ∀ (q : Fin k) (vs : List (Fin K → Bool)),
      blockEncoded G code q us = blockEncoded G code q vs → us = vs := by
  induction us with
  | nil =>
      intro q vs h
      cases vs with
      | nil => rfl
      | cons v vs =>
          have he : code q v ++
              blockEncoded G code (G.runFrom q (List.ofFn v)) vs = [] := by
            simpa only [blockEncoded] using h.symm
          have hnil : code q v = [] := (List.append_eq_nil_iff.mp he).1
          exact False.elim ((block_code_ne_nil hK code hinj hpf q v) hnil)
  | cons u us ih =>
      intro q vs h
      cases vs with
      | nil =>
          have he : code q u ++
              blockEncoded G code (G.runFrom q (List.ofFn u)) us = [] := by
            simpa only [blockEncoded] using h
          have hnil : code q u = [] := (List.append_eq_nil_iff.mp he).1
          exact False.elim ((block_code_ne_nil hK code hinj hpf q u) hnil)
      | cons v vs =>
          have hp : code q u ++
              blockEncoded G code (G.runFrom q (List.ofFn u)) us =
              code q v ++
              blockEncoded G code (G.runFrom q (List.ofFn v)) vs := by
            simpa only [blockEncoded] using h
          obtain ⟨hu, hr⟩ := finite_prefix_parse
            (code q) (hinj q) (hpf q) u v
            (blockEncoded G code (G.runFrom q (List.ofFn u)) us)
            (blockEncoded G code (G.runFrom q (List.ofFn v)) vs) hp
          subst v
          have hrest : us = vs :=
            ih (G.runFrom q (List.ofFn u)) vs hr
          simp [hrest]

/-- A buffered block encoder with injective prefix-free codebooks is
information-lossless: its output and terminal state recover all input bits.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockEncoder_isInformationLossless {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (hinj : ∀ q, Function.Injective (code q))
    (hpf : ∀ q, Kolmogorov.IsPrefixFree (Set.range (code q))) :
    IsInformationLossless (blockEncoder G K hK code) := by
  intro w v h
  obtain ⟨us, r, hr, hw⟩ := exists_blocks_tail K hK w
  obtain ⟨vs, s, hs, hv⟩ := exists_blocks_tail K hK v
  have houtput : (blockEncoder G K hK code).output w =
      (blockEncoder G K hK code).output v := congrArg Prod.fst h
  have hrun : (blockEncoder G K hK code).run w =
      (blockEncoder G K hK code).run v := congrArg Prod.snd h
  rw [hw, hv] at houtput hrun
  rw [blockEncoder_output_word G K hK code us r hr,
      blockEncoder_output_word G K hK code vs s hs] at houtput
  have hblocks : us = vs :=
    blockEncoded_injective G hK code hinj hpf us G.initial vs houtput
  subst vs
  rw [blockEncoder_run_blocks_tail G K hK code us r hr,
      blockEncoder_run_blocks_tail G K hK code us s hs] at hrun
  have hbuffer : bufferOfWord r hr = bufferOfWord s hs :=
    congrArg Prod.snd ((blockStateEquiv k K).injective hrun)
  have htail : r = s := by
    have hh := congrArg bufferWord hbuffer
    simpa using hh
  calc
    w = (us.map List.ofFn).flatten ++ r := hw
    _ = (us.map List.ofFn).flatten ++ s := by rw [htail]
    _ = v := hv.symm

/-- For any full-block and short-tail decomposition, the output length
equals the sum of state-dependent codeword lengths of the full blocks.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockEncoder_output_length {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (code : Fin k → (Fin K → Bool) → BitString)
    (w : BitString) (us : List (Fin K → Bool))
    (r : BitString) (hr : r.length < K)
    (hw : w = (us.map List.ofFn).flatten ++ r) :
    ((blockEncoder G K hK code).output w).length =
      (List.zipWith (fun q u => (code q u).length)
        (blockStates G G.initial us) us).sum := by
  rw [hw, blockEncoder_output_word G K hK code us r hr]
  exact blockEncoded_length G code G.initial us

end Kolmogorov.Gale
