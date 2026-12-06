/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.BinaryCoding
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Products.InterleavedBinaryWords
import KolmogorovMathlib.AlgorithmicProbability.PairProjection
import KolmogorovMathlib.MonotoneComplexity.APrioriComplexity
import KolmogorovMathlib.Prefix.TwoStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grid codes and word lengths for interleaved binary words

Computable translations between finite interleaved words and the rational
dyadic-grid codes used by the Euclidean point-complexity infrastructure,
the logarithmic-length code for the pair of parameters (n, r), and the exact
lengths of pair codes of interleaved words. At dyadic boundary points no
uniform computation of canonical binary digits from an arbitrary Cauchy name
is asserted; the grid comparison assumes canonical expansions coordinatewise.

Neil Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private def finiteFoldStep
    {β γ : Type*} (H : β × γ → γ)
    (p : List β × γ) : List β × γ :=
  (p.1.tail, p.1.head?.elim p.2 fun b => H (b, p.2))

private theorem finiteFoldStep_iterate
    {β γ : Type*} (H : β × γ → γ)
    (l : List β) (acc : γ) :
    (finiteFoldStep H)^[l.length] (l, acc) =
      ([], l.foldl (fun s b => H (b, s)) acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ih (H (b, acc))

private theorem natRec_eq_iterate
    {γ : Type*} (f : γ → γ) (z : γ) (n : ℕ) :
    Nat.rec z (fun _ s => f s) n = f^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using congrArg f ih

private theorem computableListFoldr
    {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → γ}
    {h : α → β × γ → γ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable₂ h) :
    Computable fun a =>
      (f a).foldr (fun b s => h a (b, s)) (g a) := by
  have hstate :
      Computable (fun p : α × (List β × γ) => p.2) :=
    Computable.snd
  have hstateList :
      Computable (fun p : List β × γ => p.1) :=
    Computable.fst
  have hl := hstateList.comp hstate
  have hstateAcc :
      Computable (fun p : List β × γ => p.2) :=
    Computable.snd
  have hacc := hstateAcc.comp hstate
  have hbodyOuter :
      Computable
        (fun p : (α × (List β × γ)) × β => p.1) :=
    Computable.fst
  have hbodyAlphaBase :
      Computable (fun p : α × (List β × γ) => p.1) :=
    Computable.fst
  have hbodyAlpha := hbodyAlphaBase.comp hbodyOuter
  have hbodyBit :
      Computable
        (fun p : (α × (List β × γ)) × β => p.2) :=
    Computable.snd
  have hbodyStateBase :
      Computable
        (fun p : α × (List β × γ) => p.2) :=
    Computable.snd
  have hbodyState := hbodyStateBase.comp hbodyOuter
  have hbodyAccBase :
      Computable (fun p : List β × γ => p.2) :=
    Computable.snd
  have hbodyAcc := hbodyAccBase.comp hbodyState
  have hbodyArg := hbodyBit.pair hbodyAcc
  have hb := hh.comp hbodyAlpha hbodyArg
  have hstep : Computable
      (fun p : α × (List β × γ) =>
        finiteFoldStep (h p.1) p.2) := by
    have ht := Primrec.list_tail.to_comp.comp hl
    have hhead := Primrec.list_head?.to_comp.comp hl
    have ha := Computable.option_casesOn
      hhead hacc hb.to₂
    have hp := ht.pair ha
    exact hp.of_eq (fun p => by
      unfold finiteFoldStep
      cases p.2.1.head? <;> rfl)
  have hrecAlpha :
      Computable
        (fun p : α × (ℕ × (List β × γ)) => p.1) :=
    Computable.fst
  have hrecOuter :
      Computable
        (fun p : α × (ℕ × (List β × γ)) => p.2) :=
    Computable.snd
  have hrecStateBase :
      Computable
        (fun p : ℕ × (List β × γ) => p.2) :=
    Computable.snd
  have hrecState := hrecStateBase.comp hrecOuter
  have hrecArg := hrecAlpha.pair hrecState
  have hrecStep := hstep.comp hrecArg
  have hlen := Computable.list_length.comp hf
  have hrev := Computable.list_reverse.comp hf
  have hbase := hrev.pair hg
  have hrec := Computable.nat_rec
    hlen hbase hrecStep.to₂
  have houtBase :
      Computable (fun p : List β × γ => p.2) :=
    Computable.snd
  have hout := houtBase.comp hrec
  refine hout.of_eq (fun a => ?_)
  change
    (Nat.rec (motive := fun _ => List β × γ)
      ((f a).reverse, g a)
      (fun _ s => finiteFoldStep (h a) s)
      (f a).length).2 = _
  rw [natRec_eq_iterate]
  rw [← List.length_reverse (as := f a),
    finiteFoldStep_iterate]
  exact List.foldl_reverse

private theorem computableListMap
    {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  refine (computableListFoldr hf (Computable.const [])
    (Computable.list_cons.comp
      (hg.comp Computable.fst
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq
      (fun a => ?_)
  simp only [List.map_eq_foldr]

/-- Encode an interleaved word as the rational vector whose c-th
coordinate is the binary fraction represented by coordinate c.
The supplied precision r is part of the input to the computable map.
N. Lutz, Section 6, finite binary words and dyadic grid points. -/
def interleavedPrefixToGridCode
    (n : ℕ) (w : BitString) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode n
    (fun c => Kolmogorov.bitsValue
      (deinterleaveCoordinate n r w c))

/-- For each n, conversion from an interleaved finite word and its
explicit precision r to the rational-vector code is computable.
N. Lutz, Section 6, effective finite binary/grid coding. -/
theorem interleavedPrefixToGridCode_computable
    (n : ℕ) :
    Computable (fun z : BitString × ℕ =>
      interleavedPrefixToGridCode n z.1 z.2) := by
  have hcoord : ∀ c : Fin n,
      Computable (fun z : BitString × ℕ =>
        Kolmogorov.bitsValue
          (deinterleaveCoordinate n z.2 z.1 c)) := by
    intro c
    have h := Kolmogorov.computable_bitsValue.comp
      (deinterleaveCoordinate_computable n c)
    exact h
  have hvec := computable_rational_coordinates
    (fun z : BitString × ℕ =>
      fun c => Kolmogorov.bitsValue
        (deinterleaveCoordinate n z.2 z.1 c)) hcoord
  have h := (rationalEuclideanVectorCode_computable n).comp hvec
  exact h.of_eq (fun _ => rfl)

/-- Decode a rational vector code at precision r into its n
prescribed-width coordinate words and interleave those words round-robin.
The coordinate decoder uses the nonnegative dyadic floor and therefore
is intended for the unit-cube codes occurring in Section 6.
N. Lutz, Section 6, effective finite grid/binary coding. -/
def gridCodeToInterleavedPrefix
    (n : ℕ) (hn : 0 < n)
    (z : BitString × ℕ) : BitString :=
  (List.range (n * z.2)).map (fun p =>
    (Kolmogorov.natToBits z.2
      (Kolmogorov.ratDyadicFloor
        (rationalEuclideanVectorDecode n z.1
          ⟨p % n, Nat.mod_lt p hn⟩) z.2)).getD
      (p / n) false)

/-- For each positive n, the rational-vector-code decoder is
computable when the precision r is supplied explicitly.
N. Lutz, Section 6, effective finite grid/binary coding. -/
theorem gridCodeToInterleavedPrefix_computable
    (n : ℕ) (hn : 0 < n) :
    Computable (gridCodeToInterleavedPrefix n hn) := by
  have hlen :=
    (Primrec.nat_mul.comp
      (Primrec.const n)
      (Primrec.snd :
        Primrec (fun z : BitString × ℕ => z.2))).to_comp
  have hrange := Primrec.list_range.to_comp.comp hlen
  have hposition :
      Primrec
        (fun q : (BitString × ℕ) × ℕ => q.2) :=
    Primrec.snd
  have hmod := Primrec.nat_mod.comp
    hposition (Primrec.const n)
  have hfin : Primrec
      (fun q : (BitString × ℕ) × ℕ =>
        (⟨q.2 % n, Nat.mod_lt q.2 hn⟩ : Fin n)) :=
    Primrec.fin_val_iff.mp hmod
  have houter :
      Computable
        (fun q : (BitString × ℕ) × ℕ => q.1) :=
    Computable.fst
  have hcodeBase :
      Computable (fun z : BitString × ℕ => z.1) :=
    Computable.fst
  have hcode := hcodeBase.comp houter
  have hdecode :=
    (rationalEuclideanVectorDecode_computable n).comp hcode
  have hcoord : Computable
      (fun q : (BitString × ℕ) × ℕ =>
        rationalEuclideanVectorDecode n q.1.1
          ⟨q.2 % n, Nat.mod_lt q.2 hn⟩) := by
    have h := Computable.fin_app.comp hdecode hfin.to_comp
    exact h
  have hscaleBase :
      Computable (fun z : BitString × ℕ => z.2) :=
    Computable.snd
  have hscale := hscaleBase.comp houter
  have hword :=
    Kolmogorov.computable₂_bitDecoder.comp hscale hcoord
  have hdiv := Primrec.nat_div.comp
    hposition (Primrec.const n)
  have hindex := hdiv.to_comp
  have hbit :=
    (Primrec.list_getD false).to_comp.comp hword hindex
  have hmap := computableListMap hrange hbit.to₂
  exact hmap.of_eq (fun _ => rfl)

/-- Decoding the rational vector built from a word of length n*r
recovers the original interleaved word.
N. Lutz, Section 6, finite binary/grid round trip. -/
theorem gridCodeToInterleavedPrefix_prefixToGrid
    {n r : ℕ} (hn : 0 < n) (w : BitString)
    (hw : w.length = n * r) :
    gridCodeToInterleavedPrefix n hn
      (interleavedPrefixToGridCode n w r, r) = w := by
  apply List.ext_getElem
  · simp [gridCodeToInterleavedPrefix, hw]
  · intro p hpLeft hpRight
    have hp : p < n * r := by simpa only [hw] using hpRight
    have hquot : p / n < r := by
      apply (Nat.div_lt_iff_lt_mul hn).2
      simpa only [Nat.mul_comm] using hp
    have hreconstruct :
        n * (p / n) + p % n = p := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod p n
    have hslice :
        (deinterleaveCoordinate n r w
          ⟨p % n, Nat.mod_lt p hn⟩).length = r :=
      deinterleaveCoordinate_length n r w
        ⟨p % n, Nat.mod_lt p hn⟩
    simp only [gridCodeToInterleavedPrefix,
      List.getElem_map, List.getElem_range,
      interleavedPrefixToGridCode,
      rationalEuclideanVectorDecode_code]
    have hscalar0 :=
      binaryGridCodeToPrefix_value
        (deinterleaveCoordinate n r w
          ⟨p % n, Nat.mod_lt p hn⟩)
    simp only [binaryGridCodeToPrefix, binaryPrefixToGridCode,
      rationalEuclideanVectorDecode_code] at hscalar0
    have hscalar :
        Kolmogorov.natToBits r
          (Kolmogorov.ratDyadicFloor
            (Kolmogorov.bitsValue
              (deinterleaveCoordinate n r w
                ⟨p % n, Nat.mod_lt p hn⟩)) r) =
        deinterleaveCoordinate n r w
          ⟨p % n, Nat.mod_lt p hn⟩ := by
      simpa only [hslice] using hscalar0
    rw [hscalar]
    have hquotSlice :
        p / n <
          (deinterleaveCoordinate n r w
            ⟨p % n, Nat.mod_lt p hn⟩).length := by
      simpa only [deinterleaveCoordinate_length] using hquot
    rw [List.getD_eq_getElem _ _ hquotSlice]
    simp only [deinterleaveCoordinate,
      List.getElem_map, List.getElem_range]
    rw [hreconstruct, List.getD_eq_getElem _ _ hpRight]

private theorem rationalDyadicFloor_bitsValue
    (w : BitString) :
    rationalDyadicFloor (Kolmogorov.bitsValue w) w.length =
      Kolmogorov.bitsValue w := by
  unfold rationalDyadicFloor Kolmogorov.bitsValue
  have hpow : (2 : ℚ) ^ w.length ≠ 0 := by positivity
  have hmul :
      (Kolmogorov.bitsNum w : ℚ) / (2 : ℚ) ^ w.length *
          (2 : ℚ) ^ w.length =
        (Kolmogorov.bitsNum w : ℚ) := by
    field_simp [hpow]
  rw [hmul]
  simp

/-- The rational vector encoded from an interleaved word is already
on the precision-r coarse dyadic grid; applying rationalCoarseGridCode
at that precision leaves the code unchanged.
N. Lutz, Section 6, finite dyadic grid encoding. -/
theorem rationalCoarseGridCode_interleavedPrefixToGrid
    (n : ℕ) (w : BitString) (r : ℕ) :
    rationalCoarseGridCode n
      (interleavedPrefixToGridCode n w r) r =
      interleavedPrefixToGridCode n w r := by
  unfold interleavedPrefixToGridCode
  rw [rationalCoarseGridCode_vector]
  congr 1
  funext c
  have h :=
    rationalDyadicFloor_bitsValue
      (deinterleaveCoordinate n r w c)
  rw [deinterleaveCoordinate_length] at h
  exact h

/-- First apply the project coarse-grid operation to a rational vector
code at precision r, then decode that grid code to an interleaved word.
N. Lutz, Section 6, finite coarse-grid to binary-word map. -/
noncomputable def rationalCoarseGridToInterleaved
    (n : ℕ) (hn : 0 < n)
    (z : BitString × ℕ) : BitString :=
  gridCodeToInterleavedPrefix n hn
    (rationalCoarseGridCode n z.1 z.2, z.2)

/-- For each positive n, coarse-grid coding followed by the finite
interleaved-word decoder is computable with r supplied as input.
N. Lutz, Section 6, effective finite coarse-grid coding. -/
theorem rationalCoarseGridToInterleaved_computable
    (n : ℕ) (hn : 0 < n) :
    Computable (rationalCoarseGridToInterleaved n hn) := by
  have hgrid := rationalCoarseGridCode_computable n
  have hscale :
      Computable (fun z : BitString × ℕ => z.2) :=
    Computable.snd
  have harg := hgrid.pair hscale
  have hdecoder := gridCodeToInterleavedPrefix_computable n hn
  have h := hdecoder.comp harg
  exact h.of_eq (fun _ => rfl)

/-- If a coarse-grid code at precision r is the grid code represented
by a length n*r interleaved word, the coarse-grid decoder returns that
word exactly. This conditional form is what later boundary-advice
arguments may instantiate without assuming canonical digits are
computable from a Cauchy name.
N. Lutz, Section 6, finite grid/binary correspondence. -/
theorem rationalCoarseGridToInterleaved_of_prefix
    {n r : ℕ} (hn : 0 < n)
    (s w : BitString) (hw : w.length = n * r)
    (hgrid :
      rationalCoarseGridCode n s r =
        interleavedPrefixToGridCode n w r) :
    rationalCoarseGridToInterleaved n hn (s, r) = w := by
  unfold rationalCoarseGridToInterleaved
  rw [hgrid]
  exact gridCodeToInterleavedPrefix_prefixToGrid hn w hw

/-- For canonical chosen coordinate streams, the grid code computed
from the finite coherent word is exactly the rational code of the
Euclidean point's signed dyadic grid.
N. Lutz, Section 6, binary prefixes and Euclidean dyadic grids.

The canonical-expansion premise is explicit. No computability of
canonical digits from a Cauchy name is inferred from this identity. -/
theorem interleavedPrefixToGridCode_eq_realGrid
    {n : ℕ} (hn : 0 < n)
    (W : CoherentInterleavedWords n)
    (hcanonical :
      ∀ c : Fin n,
        HasCanonicalBinaryExpansion
          (coherentCoordinateWord hn W c))
    (r : ℕ) :
    interleavedPrefixToGridCode n (W.word r) r =
      rationalEuclideanVectorCode n
        (realDyadicGrid (coherentInterleavedPoint hn W) r) := by
  unfold interleavedPrefixToGridCode
  congr 1
  funext c
  rw [deinterleaveCoordinate_coherentWord hn W r c]
  simp only [realDyadicGrid, coherentInterleavedPoint_apply]
  exact (binaryReal_realDyadicFloor
    (coherentCoordinateWord hn W c) (hcanonical c) r).symm

/-- The explicit finite metadata carrying the coordinate count n and
precision r. It is separate from the interleaved data word so later
complexity arguments can charge it rather than treating n and r as free.
N. Lutz, Section 6, finite scale metadata. -/
def interleavingMetadata (n r : ℕ) : BitString :=
  pairCode (natBits n) (natBits r)

/-- The metadata encoder is computable in both natural parameters.
N. Lutz, Section 6, effective finite scale metadata. -/
theorem interleavingMetadata_computable :
    Computable (fun z : ℕ × ℕ =>
      interleavingMetadata z.1 z.2) := by
  have hn := Kolmogorov.natBits_computable.comp
    (Computable.fst : Computable (fun z : ℕ × ℕ => z.1))
  have hr := Kolmogorov.natBits_computable.comp
    (Computable.snd : Computable (fun z : ℕ × ℕ => z.2))
  have h := pairCode_computable.comp (hn.pair hr)
  exact h.of_eq (fun _ => rfl)

/-- The first metadata component decodes to n.
N. Lutz, Section 6, explicit coordinate-count metadata. -/
theorem interleavingMetadata_first (n r : ℕ) :
    decodeBits (decodeFirst (interleavingMetadata n r)) = n := by
  rw [interleavingMetadata, decodeFirst_pairCode]
  have h : decodeBits (natBits n) = n := decodeBits_natBits n
  exact h

/-- The second metadata component decodes to r.
N. Lutz, Section 6, explicit precision metadata. -/
theorem interleavingMetadata_scale (n r : ℕ) :
    decodeBits (decodeSecond (interleavingMetadata n r)) = r := by
  rw [interleavingMetadata, decodeSecond_pairCode]
  have h : decodeBits (natBits r) = r := decodeBits_natBits r
  exact h

/-- The exact metadata length is twice the binary length of n, plus
the binary length of r, plus the unary pair delimiter.
N. Lutz, Section 6, explicit finite metadata cost. -/
theorem interleavingMetadata_length (n r : ℕ) :
    (interleavingMetadata n r).length =
      2 * (natBits n).length + (natBits r).length + 1 := by
  simp [interleavingMetadata]
  omega

/-- The literal metadata length is logarithmic in n and r.
This is the explicit finite overhead available to later complexity
arguments when the parameters must be transmitted.
N. Lutz, Section 6, finite scale metadata. -/
theorem interleavingMetadata_length_log (n r : ℕ) :
    ((interleavingMetadata n r).length : ℝ) ≤
      2 * Real.logb 2 n + Real.logb 2 r + 4 := by
  have hn := natBits_length_le_logb_add_one n
  have hr := natBits_length_le_logb_add_one r
  rw [interleavingMetadata_length]
  simp only [natBits]
  push_cast
  linarith only [hn, hr]

/-- Concatenating two words of length n*r produces exactly
2*(n*r) raw bits.
N. Lutz, Section 6, paired interleaved blocks. -/
theorem interleavedPairAppend_length
    {n r : ℕ} {u v : BitString}
    (hu : u.length = n * r) (hv : v.length = n * r) :
    (u ++ v).length = 2 * (n * r) := by
  simp only [List.length_append, hu, hv]
  omega

/-- The concrete pairCode of two length n*r words has exact length
3*(n*r)+1. Its self-delimiting header for the first component is
therefore n*r+1 bits; this is distinct from the logarithmic n,r
metadata overhead above.
N. Lutz, Section 6, paired finite interleaved words. -/
theorem interleavedPairCode_length
    {n r : ℕ} {u v : BitString}
    (hu : u.length = n * r) (hv : v.length = n * r) :
    (pairCode u v).length = 3 * (n * r) + 1 := by
  rw [length_pairCode, hu, hv]
  omega

/-- Relative to raw concatenation, pairCode adds exactly n*r+1 bits
when both component words have length n*r.
N. Lutz, Section 6, self-delimiting pairing of finite blocks. -/
theorem interleavedPairCode_overhead
    {n r : ℕ} {u v : BitString}
    (hu : u.length = n * r) (hv : v.length = n * r) :
    (pairCode u v).length =
      (u ++ v).length + n * r + 1 := by
  rw [length_pairCode, List.length_append, hu, hv]
  omega

end Kolmogorov.PointToSet
