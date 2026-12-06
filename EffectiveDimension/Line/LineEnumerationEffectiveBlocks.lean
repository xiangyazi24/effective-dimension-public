/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationEffectiveSelection

/-!
# Completed dyadic blocks of a finite enumeration prefix

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. Each finite stage gives the same completed aligned blocks as every
later extension. Incomplete blocks make no emissions.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The aligned block at `index` and `level`, or the empty block if the
input list has not yet reached the end of that block. -/
def lineCompletedDyadicBlock (buf : List BitString) (level index : ℕ) : List BitString :=
  if (index + 1) * 2 ^ level ≤ buf.length then
    (buf.drop (index * 2 ^ level)).take (2 ^ level)
  else []

/-- A completed block contains exactly one entry for each of its positions. -/
theorem lineCompletedDyadicBlock_length (buf : List BitString) (level index : ℕ)
    (h : (index + 1) * 2 ^ level ≤ buf.length) :
    (lineCompletedDyadicBlock buf level index).length = 2 ^ level := by
  have h' : index * 2 ^ level + 2 ^ level ≤ buf.length := by
    simpa only [Nat.add_mul, one_mul] using h
  rw [lineCompletedDyadicBlock, ite_eq_left h, List.length_take, List.length_drop]
  exact min_eq_left (by omega)

/-- The content of an already completed block is fixed by its first prefix. -/
theorem lineCompletedDyadicBlock_prefix {buf full : List BitString} (hp : List.IsPrefix buf full)
    (level index : ℕ) (h : (index + 1) * 2 ^ level ≤ buf.length) :
    lineCompletedDyadicBlock buf level index = lineCompletedDyadicBlock full level index := by
  obtain ⟨tail, rfl⟩ := hp
  have hfull : (index + 1) * 2 ^ level ≤ (buf ++ tail).length := by
    rw [List.length_append]
    exact h.trans (Nat.le_add_right _ _)
  rw [lineCompletedDyadicBlock, ite_eq_left h, lineCompletedDyadicBlock, ite_eq_left hfull]
  have h' : index * 2 ^ level + 2 ^ level ≤ buf.length := by
    simpa only [Nat.add_mul, one_mul] using h
  have hlo : index * 2 ^ level ≤ buf.length := (Nat.le_add_right _ _).trans h'
  have hlen : 2 ^ level ≤ (buf.drop (index * 2 ^ level)).length := by
    rw [List.length_drop]
    omega
  rw [List.drop_append_of_le_length hlo, List.take_append_of_le_length hlen]

/-- Extracting a completed aligned block is computable. -/
theorem lineCompletedDyadicBlock_computable :
    Computable (fun z : List BitString × (ℕ × ℕ) => lineCompletedDyadicBlock z.1 z.2.1 z.2.2) := by
  let Input := List BitString × (ℕ × ℕ)
  have hbuf : Computable (@Prod.fst (List BitString) (ℕ × ℕ)) := Computable.fst
  have hlevel : Computable (fun z : Input => z.2.1) := Computable.fst.comp Computable.snd
  have hindex : Computable (fun z : Input => z.2.2) := Computable.snd.comp Computable.snd
  have hpow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hsize := hpow.to_comp.comp (Computable.const 2) hlevel
  have hlow := Primrec.nat_mul.to_comp.comp hindex hsize
  have hhigh := Primrec.nat_mul.to_comp.comp (Computable.succ.comp hindex) hsize
  have htest := Primrec.nat_le.decide.to_comp.comp hhigh (Computable.list_length.comp hbuf)
  have hdrop := Primrec.list_drop.to_comp.comp hlow hbuf
  have hslice := Primrec.list_take.to_comp.comp hsize hdrop
  exact (Computable.cond htest hslice (Computable.const [])).of_eq fun z => by
    simp only [lineCompletedDyadicBlock, cond_eq_ite, decide_eq_true_eq]

/-- A natural stage code enumerates triples `(time, level, index)`. The
finite block budget may depend on the parameter and the level. -/
def lineFiniteHitStageInput (source : BitString × ℕ → List BitString)
    (queries : BitString → List BitString) (threshold : BitString → ℕ)
    (budget : BitString × ℕ → ℕ) (z : BitString × ℕ) : LineHittingSelectionInput :=
  let time := z.2.unpair.1
  let level := z.2.unpair.2.unpair.1
  let index := z.2.unpair.2.unpair.2
  ((queries z.1, lineCompletedDyadicBlock (source (z.1, time)) level index),
    (threshold z.1, budget (z.1, level)))

/-- The finite-stage input denotes the selected block and its parameters. -/
theorem lineFiniteHitStageInput_spec (source : BitString × ℕ → List BitString)
    (queries : BitString → List BitString) (threshold : BitString → ℕ) (budget : BitString × ℕ → ℕ)
    (a : BitString) (time level index : ℕ) :
    lineFiniteHitStageInput source queries threshold budget (a, Nat.pair time (Nat.pair level index)) =
      ((queries a, lineCompletedDyadicBlock (source (a, time)) level index),
        (threshold a, budget (a, level))) := by
  simp only [lineFiniteHitStageInput, Nat.unpair_pair]

/-- Stage inputs are computable from the prefix, query and budget procedures. -/
theorem lineFiniteHitStageInput_computable (source : BitString × ℕ → List BitString)
    (queries : BitString → List BitString) (threshold : BitString → ℕ) (budget : BitString × ℕ → ℕ)
    (hs : Computable source) (hq : Computable queries) (hd : Computable threshold)
    (hb : Computable budget) : Computable (lineFiniteHitStageInput source queries threshold budget) := by
  have ha : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have ht := Computable.unpair.comp (Computable.snd : Computable (@Prod.snd BitString ℕ))
  have htime := Computable.fst.comp ht
  have hpos := Computable.unpair.comp (Computable.snd.comp ht)
  have hlevel := Computable.fst.comp hpos
  have hprefix := hs.comp (ha.pair htime)
  have hblock := lineCompletedDyadicBlock_computable.comp (hprefix.pair hpos)
  exact ((hq.comp ha).pair hblock).pair ((hd.comp ha).pair (hb.comp (ha.pair hlevel)))

end Kolmogorov.PointToSet
