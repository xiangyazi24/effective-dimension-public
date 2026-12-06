/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.BinaryCoding
import EffectiveDimension.Euclidean.PointChainComparison
import KolmogorovMathlib.AlgorithmicProbability.PairProjection
import KolmogorovMathlib.MonotoneComplexity.APrioriComplexity
import KolmogorovMathlib.Prefix.TwoStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interleaved binary words for Euclidean product points

For a positive coordinate count n, a round-robin word of length n*r
stores the first r selected binary digits of each coordinate. Position
n*i+c stores digit i of coordinate c. This module proves the finite
permutation laws, slice and prefix laws, and a coherent infinite
realization.

The finite permutations are computable from explicit finite parameters.
The infinite realization deliberately starts from chosen binary streams.

Neil Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private def interleaveSource (n r p : ℕ) : ℕ :=
  (p % n) * r + p / n

private def deinterleaveSource (n r p : ℕ) : ℕ :=
  n * (p % r) + p / r

private theorem mul_add_div_eq_of_lt
    {m a b : ℕ} (hm : 0 < m) (hb : b < m) :
    (m * a + b) / m = a := by
  calc
    (m * a + b) / m = a + b / m := Nat.mul_add_div hm a b
    _ = a := by rw [Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mul_add_mod_eq_of_lt
    {m a b : ℕ} (hb : b < m) :
    (m * a + b) % m = b := by
  calc
    (m * a + b) % m = b % m := by rw [Nat.mul_add_mod]
    _ = b := Nat.mod_eq_of_lt hb

private theorem interleavedPosition_lt
    {n r i : ℕ} (hi : i < r) (c : Fin n) :
    n * i + c.val < n * r := by
  have hstep : n * i + c.val < n * i + n :=
    Nat.add_lt_add_left c.isLt (n * i)
  have hnext : n * (i + 1) ≤ n * r :=
    Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
  rw [Nat.mul_add, Nat.mul_one] at hnext
  exact hstep.trans_le hnext

private theorem coordinateMajorPosition_lt
    {n r c i : ℕ} (hc : c < n) (hi : i < r) :
    c * r + i < n * r := by
  have hstep : c * r + i < c * r + r :=
    Nat.add_lt_add_left hi (c * r)
  have hnext : (c + 1) * r ≤ n * r :=
    Nat.mul_le_mul_right r (Nat.succ_le_of_lt hc)
  rw [Nat.add_mul, Nat.one_mul] at hnext
  exact hstep.trans_le hnext

private theorem interleaveSource_lt
    {n r p : ℕ} (hn : 0 < n) (hp : p < n * r) :
    interleaveSource n r p < n * r := by
  have hrem : p % n < n := Nat.mod_lt p hn
  have hquot : p / n < r := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    simpa only [Nat.mul_comm] using hp
  exact coordinateMajorPosition_lt hrem hquot

private theorem deinterleaveSource_lt
    {n r p : ℕ} (hr : 0 < r)
    (hp : p < n * r) :
    deinterleaveSource n r p < n * r := by
  have hrem : p % r < r := Nat.mod_lt p hr
  have hquot : p / r < n := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    simpa only [Nat.mul_comm] using hp
  exact interleavedPosition_lt hrem ⟨p / r, hquot⟩

private theorem interleaveSource_deinterleaveSource
    {n r p : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hp : p < n * r) :
    interleaveSource n r (deinterleaveSource n r p) = p := by
  have hquot : p / r < n := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    simpa only [Nat.mul_comm] using hp
  unfold interleaveSource deinterleaveSource
  rw [mul_add_mod_eq_of_lt hquot,
    mul_add_div_eq_of_lt hn hquot]
  calc
    (p / r) * r + p % r =
        r * (p / r) + p % r := by
      rw [Nat.mul_comm (p / r) r]
    _ = p := Nat.div_add_mod p r

private theorem deinterleaveSource_interleaveSource
    {n r p : ℕ} (hn : 0 < n) (hp : p < n * r) :
    deinterleaveSource n r (interleaveSource n r p) = p := by
  have hquot : p / n < r := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    simpa only [Nat.mul_comm] using hp
  have hr : 0 < r :=
    lt_of_le_of_lt (Nat.zero_le (p / n)) hquot
  unfold interleaveSource deinterleaveSource
  have hmod :
      ((p % n) * r + p / n) % r = p / n := by
    calc
      ((p % n) * r + p / n) % r =
          (r * (p % n) + p / n) % r := by
        rw [Nat.mul_comm (p % n) r]
      _ = p / n := mul_add_mod_eq_of_lt hquot
  have hdiv :
      ((p % n) * r + p / n) / r = p % n := by
    calc
      ((p % n) * r + p / n) / r =
          (r * (p % n) + p / n) / r := by
        rw [Nat.mul_comm (p % n) r]
      _ = p % n := mul_add_div_eq_of_lt hr hquot
  rw [hmod, hdiv]
  exact Nat.div_add_mod p n

private theorem interleaveInput_primrec :
    Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) =>
      z.1.2.getD
        (interleaveSource z.1.1.1 z.1.1.2 z.2) false) := by
  have htop :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1) :=
    Primrec.fst
  have hpair :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.1) :=
    Primrec.fst.comp htop
  have hn :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.1.1) :=
    Primrec.fst.comp hpair
  have hr :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.1.2) :=
    Primrec.snd.comp hpair
  have hw :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.2) :=
    Primrec.snd.comp htop
  have hp := (Primrec.snd :
    Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.2))
  have hmod := Primrec.nat_mod.comp hp hn
  have hmul := Primrec.nat_mul.comp hmod hr
  have hdiv := Primrec.nat_div.comp hp hn
  have hidx := Primrec.nat_add.comp hmul hdiv
  exact (Primrec.list_getD false).comp hw hidx

private theorem deinterleaveInput_primrec :
    Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) =>
      z.1.2.getD
        (deinterleaveSource z.1.1.1 z.1.1.2 z.2) false) := by
  have htop :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1) :=
    Primrec.fst
  have hpair :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.1) :=
    Primrec.fst.comp htop
  have hn :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.1.1) :=
    Primrec.fst.comp hpair
  have hr :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.1.2) :=
    Primrec.snd.comp hpair
  have hw :
      Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.1.2) :=
    Primrec.snd.comp htop
  have hp := (Primrec.snd :
    Primrec (fun z : (((ℕ × ℕ) × BitString) × ℕ) => z.2))
  have hmod := Primrec.nat_mod.comp hp hr
  have hmul := Primrec.nat_mul.comp hn hmod
  have hdiv := Primrec.nat_div.comp hp hr
  have hidx := Primrec.nat_add.comp hmul hdiv
  exact (Primrec.list_getD false).comp hw hidx

/-- Interleave a coordinate-major finite word. If the input has length
n*r, its position c*r+i moves to position n*i+c.
N. Lutz, Section 6, interleaved product prefixes. -/
def interleave (n r : ℕ) (w : BitString) : BitString :=
  (List.range (n * r)).map
    (fun p => w.getD (interleaveSource n r p) false)

/-- Deinterleave a round-robin finite word. If the input has length
n*r, position n*i+c moves back to coordinate-major position c*r+i.
N. Lutz, Section 6, interleaved product prefixes. -/
def deinterleave (n r : ℕ) (w : BitString) : BitString :=
  (List.range (n * r)).map
    (fun p => w.getD (deinterleaveSource n r p) false)

/-- Interleaving always emits exactly n*r bits.
N. Lutz, Section 6, finite interleaved prefixes. -/
@[simp] theorem interleave_length (n r : ℕ) (w : BitString) :
    (interleave n r w).length = n * r := by
  simp [interleave]

/-- Deinterleaving always emits exactly n*r bits.
N. Lutz, Section 6, finite interleaved prefixes. -/
@[simp] theorem deinterleave_length (n r : ℕ) (w : BitString) :
    (deinterleave n r w).length = n * r := by
  simp [deinterleave]

/-- The finite interleaver is computable uniformly when n and r are
supplied as finite parameters.
N. Lutz, Section 6, effective finite interleaving. -/
theorem interleave_parameters_computable :
    Computable (fun z : (ℕ × ℕ) × BitString =>
      interleave z.1.1 z.1.2 z.2) := by
  have hn :=
    Primrec.fst.comp (Primrec.fst :
      Primrec (fun z : (ℕ × ℕ) × BitString => z.1))
  have hr :=
    Primrec.snd.comp (Primrec.fst :
      Primrec (fun z : (ℕ × ℕ) × BitString => z.1))
  have hlen := Primrec.nat_mul.comp hn hr
  have hrange := Primrec.list_range.comp hlen
  have hmap := Primrec.list_map hrange interleaveInput_primrec.to₂
  exact hmap.to_comp.of_eq (fun _ => rfl)

/-- For fixed n and r, interleaving is a computable map on bit strings.
N. Lutz, Section 6, effective finite interleaving. -/
theorem interleave_computable (n r : ℕ) :
    Computable (interleave n r) := by
  have harg :=
    (Computable.const (n, r)).pair
      (Computable.id : Computable (fun w : BitString => w))
  have h := interleave_parameters_computable.comp harg
  exact h.of_eq (fun _ => rfl)

/-- The finite deinterleaver is computable uniformly when n and r are
supplied as finite parameters.
N. Lutz, Section 6, effective finite interleaving. -/
theorem deinterleave_parameters_computable :
    Computable (fun z : (ℕ × ℕ) × BitString =>
      deinterleave z.1.1 z.1.2 z.2) := by
  have hn :=
    Primrec.fst.comp (Primrec.fst :
      Primrec (fun z : (ℕ × ℕ) × BitString => z.1))
  have hr :=
    Primrec.snd.comp (Primrec.fst :
      Primrec (fun z : (ℕ × ℕ) × BitString => z.1))
  have hlen := Primrec.nat_mul.comp hn hr
  have hrange := Primrec.list_range.comp hlen
  have hmap := Primrec.list_map hrange deinterleaveInput_primrec.to₂
  exact hmap.to_comp.of_eq (fun _ => rfl)

/-- For fixed n and r, deinterleaving is a computable map on bit strings.
N. Lutz, Section 6, effective finite interleaving. -/
theorem deinterleave_computable (n r : ℕ) :
    Computable (deinterleave n r) := by
  have harg :=
    (Computable.const (n, r)).pair
      (Computable.id : Computable (fun w : BitString => w))
  have h := deinterleave_parameters_computable.comp harg
  exact h.of_eq (fun _ => rfl)

/-- On words of the prescribed length, deinterleaving after
interleaving is the identity.
N. Lutz, Section 6, interleaved block permutation. -/
theorem deinterleave_interleave
    {n r : ℕ} (hn : 0 < n) (w : BitString)
    (hw : w.length = n * r) :
    deinterleave n r (interleave n r w) = w := by
  by_cases hr0 : r = 0
  · subst r
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst w
    rfl
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  apply List.ext_getElem
  · simp only [deinterleave_length, hw]
  · intro p hpLeft hpRight
    have hp : p < n * r := by simpa only [hw] using hpRight
    have hs : deinterleaveSource n r p < n * r :=
      deinterleaveSource_lt hr hp
    simp only [deinterleave, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by
      rw [interleave_length]
      exact hs)]
    simp only [interleave, List.getElem_map, List.getElem_range]
    rw [interleaveSource_deinterleaveSource hn hr hp,
      List.getD_eq_getElem _ _ hpRight]

/-- On words of the prescribed length, interleaving after
deinterleaving is the identity.
N. Lutz, Section 6, interleaved block permutation. -/
theorem interleave_deinterleave
    {n r : ℕ} (hn : 0 < n) (w : BitString)
    (hw : w.length = n * r) :
    interleave n r (deinterleave n r w) = w := by
  by_cases hr0 : r = 0
  · subst r
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst w
    rfl
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  apply List.ext_getElem
  · simp only [interleave_length, hw]
  · intro p hpLeft hpRight
    have hp : p < n * r := by simpa only [hw] using hpRight
    have hs : interleaveSource n r p < n * r :=
      interleaveSource_lt hn hp
    simp only [interleave, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by
      rw [deinterleave_length]
      exact hs)]
    simp only [deinterleave, List.getElem_map, List.getElem_range]
    rw [deinterleaveSource_interleaveSource hn hp,
      List.getD_eq_getElem _ _ hpRight]

/-- Interleaving is a bijection of the finite words of length n*r,
with deinterleaving as its inverse.
N. Lutz, Section 6, interleaved block permutation. -/
def interleaveEquiv (n r : ℕ) (hn : 0 < n) :
    {w : BitString // w.length = n * r} ≃
      {w : BitString // w.length = n * r} where
  toFun w := ⟨interleave n r w.1, interleave_length n r w.1⟩
  invFun w := ⟨deinterleave n r w.1, deinterleave_length n r w.1⟩
  left_inv w := by
    apply Subtype.ext
    exact deinterleave_interleave hn w.1 w.2
  right_inv w := by
    apply Subtype.ext
    exact interleave_deinterleave hn w.1 w.2

/-- The length-r round-robin prefix of n chosen coordinate bit streams.
Digit i of coordinate c occupies position n*i+c.
N. Lutz, Section 6, interleaved binary words. -/
def interleavedPrefix {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (r : ℕ) : BitString :=
  (List.range (n * r)).map
    (fun p => digits ⟨p % n, Nat.mod_lt p hn⟩ (p / n))

/-- An interleaved coordinate prefix has exactly n*r bits.
N. Lutz, Section 6, interleaved binary words. -/
@[simp] theorem interleavedPrefix_length
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (r : ℕ) :
    (interleavedPrefix hn digits r).length = n * r := by
  simp [interleavedPrefix]

/-- Reading position p of an interleaved prefix returns coordinate
p mod n and digit number p divided by n.
N. Lutz, Section 6, round-robin coordinate coding. -/
theorem interleavedPrefix_getElem
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (r p : ℕ)
    (hp : p < n * r) :
    (interleavedPrefix hn digits r)[p]'(by
      rw [interleavedPrefix_length]
      exact hp) =
      digits ⟨p % n, Nat.mod_lt p hn⟩ (p / n) := by
  simp [interleavedPrefix]

/-- Extract the r bits belonging to one coordinate from a round-robin
word whose intended length is n*r.
N. Lutz, Section 6, coordinate slices of an interleaved word. -/
def deinterleaveCoordinate (n r : ℕ)
    (w : BitString) (c : Fin n) : BitString :=
  (List.range r).map (fun i => w.getD (n * i + c.val) false)

/-- A coordinate slice has exactly r bits.
N. Lutz, Section 6, coordinate slices. -/
@[simp] theorem deinterleaveCoordinate_length
    (n r : ℕ) (w : BitString) (c : Fin n) :
    (deinterleaveCoordinate n r w c).length = r := by
  simp [deinterleaveCoordinate]

/-- For fixed n and coordinate c, coordinate extraction is computable
from the finite word and the supplied precision r.
N. Lutz, Section 6, effective coordinate slicing. -/
theorem deinterleaveCoordinate_computable
    (n : ℕ) (c : Fin n) :
    Computable (fun z : BitString × ℕ =>
      deinterleaveCoordinate n z.2 z.1 c) := by
  have hrange :=
    Primrec.list_range.comp
      (Primrec.snd : Primrec (fun z : BitString × ℕ => z.2))
  have hidx :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const n)
        (Primrec.snd :
          Primrec (fun z : (BitString × ℕ) × ℕ => z.2)))
      (Primrec.const c.val)
  have hbody :=
    (Primrec.list_getD false).comp
      (Primrec.fst.comp Primrec.fst) hidx
  have hmap := Primrec.list_map hrange hbody.to₂
  exact hmap.to_comp.of_eq (fun _ => rfl)

/-- Extracting coordinate c from an interleaved prefix recovers the
ordinary length-r binary prefix of that coordinate.
N. Lutz, Section 6, interleaved coordinate blocks. -/
theorem deinterleaveCoordinate_interleavedPrefix
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (r : ℕ) (c : Fin n) :
    deinterleaveCoordinate n r (interleavedPrefix hn digits r) c =
      binaryPrefix (digits c) r := by
  apply List.ext_getElem
  · simp only [deinterleaveCoordinate_length, binaryPrefix_length]
  · intro i hiLeft hiRight
    have hi : i < r := by
      rw [binaryPrefix_length (digits c) r] at hiRight
      exact hiRight
    have hpos : n * i + c.val < n * r :=
      interleavedPosition_lt hi c
    have hcoord :
        (⟨(n * i + c.val) % n,
          Nat.mod_lt (n * i + c.val) hn⟩ : Fin n) = c := by
      apply Fin.ext
      exact mul_add_mod_eq_of_lt c.isLt
    have hindex : (n * i + c.val) / n = i :=
      mul_add_div_eq_of_lt hn c.isLt
    simp only [deinterleaveCoordinate, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by
      rw [interleavedPrefix_length]
      exact hpos)]
    rw [interleavedPrefix_getElem hn digits r
      (n * i + c.val) hpos]
    simp only [binaryPrefix, List.getElem_map, List.getElem_range]
    rw [hindex]
    exact congrArg (fun d : Fin n => digits d i) hcoord

/-- The contiguous block of positions from n*a through n*b-1 in a
finite word, represented as a word starting at position zero.
N. Lutz, Section 6, slicing interleaved prefixes by digit scales. -/
def interleavedSlice (n a b : ℕ) (w : BitString) : BitString :=
  (List.range (n * (b - a))).map
    (fun p => w.getD (n * a + p) false)

/-- The scale slice from a to b contains n*(b-a) bits.
N. Lutz, Section 6, slicing interleaved prefixes. -/
@[simp] theorem interleavedSlice_length
    (n a b : ℕ) (w : BitString) :
    (interleavedSlice n a b w).length = n * (b - a) := by
  simp [interleavedSlice]

/-- The positions from n*a through n*b-1 of a round-robin prefix are
exactly the round-robin digits with digit numbers a through b-1.
N. Lutz, Section 6, block restriction in interleaved words. -/
theorem interleavedSlice_prefix
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool)
    {a b r : ℕ} (hab : a ≤ b) (hbr : b ≤ r) :
    interleavedSlice n a b (interleavedPrefix hn digits r) =
      interleavedPrefix hn
        (fun c i => digits c (a + i)) (b - a) := by
  apply List.ext_getElem
  · simp only [interleavedSlice_length, interleavedPrefix_length]
  · intro p hpLeft hpRight
    have hp : p < n * (b - a) := by
      simpa only [interleavedPrefix_length] using hpRight
    have hend : n * a + n * (b - a) = n * b := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hab]
    have hsource : n * a + p < n * r := by
      have hlt : n * a + p < n * b := by
        calc
          n * a + p < n * a + n * (b - a) :=
            Nat.add_lt_add_left hp (n * a)
          _ = n * b := hend
      exact hlt.trans_le (Nat.mul_le_mul_left n hbr)
    simp only [interleavedSlice, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by
      rw [interleavedPrefix_length]
      exact hsource)]
    rw [interleavedPrefix_getElem hn digits r (n * a + p) hsource]
    rw [interleavedPrefix_getElem hn
      (fun c i => digits c (a + i)) (b - a) p hp]
    have hmod : (n * a + p) % n = p % n := by
      rw [Nat.mul_add_mod]
    have hdiv : (n * a + p) / n = a + p / n := by
      exact Nat.mul_add_div hn a p
    have hcoord :
        (⟨(n * a + p) % n,
          Nat.mod_lt (n * a + p) hn⟩ : Fin n) =
        (⟨p % n, Nat.mod_lt p hn⟩ : Fin n) := by
      exact Fin.ext hmod
    rw [hdiv]
    exact congrArg
      (fun c : Fin n => digits c (a + p / n)) hcoord

/-- After slicing the positions from n*a to n*b-1, every coordinate
contains exactly its digits a through b-1.
N. Lutz, Section 6, coordinate form of the interleaved slice law. -/
theorem deinterleaveCoordinate_interleavedSlice
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool)
    {a b r : ℕ} (hab : a ≤ b) (hbr : b ≤ r)
    (c : Fin n) :
    deinterleaveCoordinate n (b - a)
      (interleavedSlice n a b (interleavedPrefix hn digits r)) c =
      binaryPrefix (fun i => digits c (a + i)) (b - a) := by
  rw [interleavedSlice_prefix hn digits hab hbr]
  exact deinterleaveCoordinate_interleavedPrefix
    hn (fun c i => digits c (a + i)) (b - a) c

/-- The first n*r bits of the length n*(r+1) interleaved prefix are
the length n*r interleaved prefix.
N. Lutz, Section 6, compatibility of successive finite prefixes. -/
theorem interleavedPrefix_take_succ
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (r : ℕ) :
    (interleavedPrefix hn digits (r + 1)).take (n * r) =
      interleavedPrefix hn digits r := by
  apply List.ext_getElem
  · rw [List.length_take, interleavedPrefix_length,
      interleavedPrefix_length]
    have hle : n * r ≤ n * (r + 1) :=
      Nat.mul_le_mul_left n (Nat.le_add_right r 1)
    rw [min_eq_left hle]
  · intro p hpLeft hpRight
    have hp : p < n * r := by
      simpa only [interleavedPrefix_length] using hpRight
    have hpSucc : p < n * (r + 1) :=
      hp.trans_le (Nat.mul_le_mul_left n (Nat.le_add_right r 1))
    simp only [List.getElem_take]
    rw [interleavedPrefix_getElem hn digits (r + 1) p hpSucc,
      interleavedPrefix_getElem hn digits r p hp]

/-- Every finite interleaved prefix is a prefix of the next one.
N. Lutz, Section 6, coherent interleaved binary words. -/
theorem interleavedPrefix_isPrefix_succ
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (r : ℕ) :
    List.IsPrefix (interleavedPrefix hn digits r)
      (interleavedPrefix hn digits (r + 1)) := by
  rw [List.prefix_iff_eq_take, interleavedPrefix_length]
  exact (interleavedPrefix_take_succ hn digits r).symm

/-- A coherent family of finite interleaved words, one word at every
digit precision, with prescribed length n*r and monotone prefix
compatibility.
N. Lutz, Section 6, infinite interleaved binary words. -/
structure CoherentInterleavedWords (n : ℕ) where
  /-- The finite word at coordinate precision r. -/
  word : ℕ → BitString
  /-- The r-th word contains n*r bits. -/
  word_length : ∀ r, (word r).length = n * r
  /-- Earlier finite words are prefixes of later finite words. -/
  word_isPrefix : ∀ {r s}, r ≤ s → List.IsPrefix (word r) (word s)

/-- For positive n, the lengths in a coherent interleaved family are
unbounded.
N. Lutz, Section 6, passage from finite prefixes to an infinite word. -/
theorem CoherentInterleavedWords.lengths_unbounded
    {n : ℕ} (hn : 0 < n) (W : CoherentInterleavedWords n)
    (M : ℕ) :
    ∃ r : ℕ, M ≤ (W.word r).length := by
  refine ⟨M, ?_⟩
  rw [W.word_length]
  calc
    M = 1 * M := by rw [one_mul]
    _ ≤ n * M := Nat.mul_le_mul_right M hn

private theorem coherentIndex_lt
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) (p : ℕ) :
    p < (W.word (p + 1)).length := by
  rw [W.word_length]
  calc
    p < p + 1 := Nat.lt_succ_self p
    _ = 1 * (p + 1) := by rw [one_mul]
    _ ≤ n * (p + 1) := Nat.mul_le_mul_right (p + 1) hn

private theorem coherentWords_getElem_eq
    {n r s p : ℕ} (W : CoherentInterleavedWords n)
    (hr : p < (W.word r).length)
    (hs : p < (W.word s).length) :
    (W.word r)[p]'hr = (W.word s)[p]'hs := by
  rcases le_total r s with hrs | hsr
  · exact List.IsPrefix.getElem (W.word_isPrefix hrs) hr
  · exact (List.IsPrefix.getElem (W.word_isPrefix hsr) hs).symm

/-- The infinite word determined by a coherent family. Position p is
read from any sufficiently long family member, concretely the member
at precision p+1.
N. Lutz, Section 6, infinite interleaved binary word. -/
def coherentInterleavedWord
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) : ℕ → Bool :=
  fun p => (W.word (p + 1))[p]'(coherentIndex_lt hn W p)

/-- The length n*r prefix of the infinite coherent word is exactly
the r-th finite word in the family.
N. Lutz, Section 6, coherent finite-to-infinite passage. -/
theorem binaryPrefix_coherentInterleavedWord
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) (r : ℕ) :
    binaryPrefix (coherentInterleavedWord hn W) (n * r) =
      W.word r := by
  apply List.ext_getElem
  · rw [binaryPrefix_length, W.word_length]
  · intro p hpLeft hpRight
    simp only [binaryPrefix, List.getElem_map, List.getElem_range,
      coherentInterleavedWord]
    exact coherentWords_getElem_eq W
      (coherentIndex_lt hn W p) hpRight

/-- The infinite bit stream of coordinate c obtained by taking the
round-robin positions n*i+c of the coherent infinite word.
N. Lutz, Section 6, coordinate streams of an interleaved word. -/
def coherentCoordinateWord
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) (c : Fin n) : ℕ → Bool :=
  fun i => coherentInterleavedWord hn W (n * i + c.val)

/-- The length-r binary prefix of coordinate c is the coordinate slice
of the r-th finite interleaved word.
N. Lutz, Section 6, recovery of coordinate prefixes. -/
theorem deinterleaveCoordinate_coherentWord
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) (r : ℕ) (c : Fin n) :
    deinterleaveCoordinate n r (W.word r) c =
      binaryPrefix (coherentCoordinateWord hn W c) r := by
  apply List.ext_getElem
  · simp only [deinterleaveCoordinate_length, binaryPrefix_length]
  · intro i hiLeft hiRight
    have hi : i < r := by
      rw [binaryPrefix_length (coherentCoordinateWord hn W c) r] at hiRight
      exact hiRight
    have hpos : n * i + c.val < (W.word r).length := by
      rw [W.word_length]
      exact interleavedPosition_lt hi c
    simp only [deinterleaveCoordinate, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hpos]
    simp only [binaryPrefix, List.getElem_map, List.getElem_range,
      coherentCoordinateWord, coherentInterleavedWord]
    exact coherentWords_getElem_eq W hpos
      (coherentIndex_lt hn W (n * i + c.val))

/-- The Euclidean point represented by the chosen coordinate streams
of a coherent interleaved word.
N. Lutz, Section 6, binary coding of product points.

This is a realization of chosen expansions. In particular, at dyadic
boundary points it does not assert a uniform procedure that extracts a
canonical expansion from an arbitrary Cauchy name. -/
noncomputable def coherentInterleavedPoint
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (fun c => binaryReal (coherentCoordinateWord hn W c))

/-- Membership in the coordinatewise unit cube.
N. Lutz, Section 6, ambient product cube. -/
def IsUnitCubePoint {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ c : Fin n, x c ∈ Set.Icc (0 : ℝ) 1

/-- The c-th coordinate of the coherent Euclidean realization is the
binary real determined by the chosen c-th coordinate stream.
N. Lutz, Section 6, binary realization of coordinates. -/
@[simp] theorem coherentInterleavedPoint_apply
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) (c : Fin n) :
    coherentInterleavedPoint hn W c =
      binaryReal (coherentCoordinateWord hn W c) := by
  simp [coherentInterleavedPoint]

/-- Every point obtained from chosen binary coordinate streams lies in
the coordinatewise unit cube.
N. Lutz, Section 6, binary realization in the unit cube. -/
theorem coherentInterleavedPoint_mem_unitCube
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n) :
    IsUnitCubePoint (coherentInterleavedPoint hn W) := by
  intro c
  rw [coherentInterleavedPoint_apply,
    binaryReal_eq_cantorReal]
  exact Kolmogorov.cantorReal_mem_Icc _

end Kolmogorov.PointToSet
