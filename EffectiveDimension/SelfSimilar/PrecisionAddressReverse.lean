/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.PrecisionAddressEnumeration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse precision-address rank decoding

The canonical signed dyadic list permits a bounded rank code and a
computable machine that recovers the integer and binary fractional address.
The universal prefix machine gives the uniform reverse complexity bound.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Lemma 4.4.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric
open scoped Computability ENNReal Topology BigOperators

noncomputable section

private theorem bitsNum_lt_two_pow_length (w : BitString) :
    Kolmogorov.bitsNum w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [Kolmogorov.bitsNum]
  | append_singleton w b ih =>
      rw [Kolmogorov.bitsNum_append_singleton]
      simp only [List.length_append, List.length_singleton, pow_succ]
      cases b <;> simp_all <;> omega

private theorem bitsValue_lt_one (w : BitString) :
    Kolmogorov.bitsValue w < 1 := by
  rw [Kolmogorov.bitsValue]
  apply (div_lt_one (by positivity : (0 : ℚ) < (2 : ℚ) ^ w.length)).2
  exact_mod_cast bitsNum_lt_two_pow_length w

/-- The coordinatewise signed integer part recovered from a rational
vector.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressIntegerVector {n : ℕ}
    (p : Fin n → ℚ) : Fin n → ℚ :=
  fun j => (rationalFloorInt (p j) : ℚ)

/-- The coordinatewise fractional part recovered after signed integer
extraction.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressFractionalVector {n : ℕ}
    (p : Fin n → ℚ) : Fin n → ℚ :=
  fun j => p j - precisionAddressIntegerVector p j

/-- Recover the integer-part word and the fixed-width interleaved
fractional word from an `r`-dyadic rational vector.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressDyadicAddressWord
    (n : ℕ) (hn : 0 < n) (r : ℕ)
    (p : Fin n → ℚ) : BitString :=
  pairCode
    (rationalEuclideanVectorCode n
      (precisionAddressIntegerVector p))
    (gridCodeToInterleavedPrefix n hn
      (rationalEuclideanVectorCode n
        (precisionAddressFractionalVector p), r))

private theorem precisionAddressIntegerVector_computable (n : ℕ) :
    Computable (precisionAddressIntegerVector (n := n)) := by
  have hcoord (j : Fin n) : Computable
      (fun p : Fin n → ℚ => precisionAddressIntegerVector p j) := by
    have heval := Computable.fin_app.comp
      (Computable.id : Computable (fun p : Fin n → ℚ => p))
      (Computable.const j)
    have hfloor := rationalFloorInt_computable.comp heval
    have h := intCastRat_computable.comp hfloor
    exact h
  have hv := Computable.vector_ofFn hcoord
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun p => by
    funext j
    simp only [List.Vector.get_ofFn])

private theorem precisionAddressFractionalVector_computable (n : ℕ) :
    Computable (precisionAddressFractionalVector (n := n)) := by
  have hid : Computable (fun p : Fin n → ℚ => p) := Computable.id
  have hint := precisionAddressIntegerVector_computable n
  have hcoord (j : Fin n) : Computable
      (fun p : Fin n → ℚ => precisionAddressFractionalVector p j) := by
    have hp := Computable.fin_app.comp hid (Computable.const j)
    have hi := Computable.fin_app.comp hint (Computable.const j)
    have h := computable₂_ratSub.comp hp hi
    exact h
  have hv := Computable.vector_ofFn hcoord
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun p => by
    funext j
    simp only [List.Vector.get_ofFn])

/-- Integer and fractional recovery from a rational dyadic vector is a
uniform computable map when `n` and `r` are fixed parameters of the input.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressDyadicAddressWord_computable
    (n : ℕ) (hn : 0 < n) :
    Computable (fun z : ℕ × (Fin n → ℚ) =>
      precisionAddressDyadicAddressWord n hn z.1 z.2) := by
  have hp : Computable
      (fun z : ℕ × (Fin n → ℚ) => z.2) := Computable.snd
  have hr : Computable
      (fun z : ℕ × (Fin n → ℚ) => z.1) := Computable.fst
  have hint := (precisionAddressIntegerVector_computable n).comp hp
  have hfrac := (precisionAddressFractionalVector_computable n).comp hp
  have hintCode := (rationalEuclideanVectorCode_computable n).comp hint
  have hfracCode := (rationalEuclideanVectorCode_computable n).comp hfrac
  have hgridArg := hfracCode.pair hr
  have hgrid :=
    (gridCodeToInterleavedPrefix_computable n hn).comp hgridArg
  have h := pairCode_computable.comp (hintCode.pair hgrid)
  exact h.of_eq (fun _ => rfl)

private theorem rationalFloorInt_int_add_bitsValue
    (z : ℤ) (w : BitString) :
    rationalFloorInt ((z : ℚ) + Kolmogorov.bitsValue w) = z := by
  rw [rationalFloorInt_eq_floor]
  apply Int.floor_eq_iff.mpr
  constructor
  · have h := Kolmogorov.bitsValue_nonneg w
    linarith
  · have h := bitsValue_lt_one w
    linarith

private theorem precisionAddressIntegerVector_address
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    precisionAddressIntegerVector
        (euclideanAddressDyadicVector E r) =
      fun j => (⌊x j⌋ : ℚ) := by
  funext j
  unfold precisionAddressIntegerVector
    euclideanAddressDyadicVector
  rw [rationalFloorInt_int_add_bitsValue]

private theorem precisionAddressFractionalVector_address
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    precisionAddressFractionalVector
        (euclideanAddressDyadicVector E r) =
      fun j => Kolmogorov.bitsValue
        (binaryPrefix (E.digits j) r) := by
  unfold precisionAddressFractionalVector
  funext j
  rw [precisionAddressIntegerVector_address E r]
  unfold euclideanAddressDyadicVector
  ring

/-- For an address-prefix dyadic point, integer extraction gives exactly
`floor x`, while fixed-width fractional decoding gives exactly the chosen
interleaved prefix, including a trailing-one dyadic expansion.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressDyadicAddressWord_address
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    precisionAddressDyadicAddressWord n hn r
        (euclideanAddressDyadicVector E r) =
      euclideanPrecisionAddressWord hn E r := by
  unfold precisionAddressDyadicAddressWord
    euclideanPrecisionAddressWord euclideanIntegerPartWord
  rw [precisionAddressIntegerVector_address E r,
    precisionAddressFractionalVector_address E r]
  have hgrid := euclideanFractionalPrefix_gridCode hn E r
  rw [← hgrid]
  rw [gridCodeToInterleavedPrefix_prefixToGrid hn
    (euclideanFractionalPrefix hn E r)
    (interleavedPrefix_length hn E.digits r)]

private noncomputable def euclideanAddressDyadicNumerator
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ)
    (j : Fin n) : ℤ :=
  ⌊x j⌋ * (2 : ℤ) ^ r +
    (Kolmogorov.bitsNum (binaryPrefix (E.digits j) r) : ℤ)

private theorem euclideanAddressDyadicVector_numerator
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanAddressDyadicVector E r =
      precisionAddressDyadicVectorOfNumerators r
        (euclideanAddressDyadicNumerator E r) := by
  funext j
  unfold euclideanAddressDyadicVector
    precisionAddressDyadicVectorOfNumerators
    euclideanAddressDyadicNumerator Kolmogorov.bitsValue
  rw [binaryPrefix_length]
  push_cast
  field_simp

private theorem euclideanAddressDyadic_squared_near
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    precisionAddressSquaredDistance
        (precisionAddressRationalVectorAtIndex n i)
        (euclideanAddressDyadicVector E r) ≤
      precisionAddressNearbyRadius n r ^ 2 := by
  have hiq :
      dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i)) x <
        dyadicRadius r := by
    rw [precisionAddressRationalVectorAtIndex_point]
    exact hi
  have hp := euclideanAddressDyadicPoint_dist_le E r
  have htriangle := dist_triangle
    (rationalEuclideanPoint
      (precisionAddressRationalVectorAtIndex n i)) x
    (euclideanAddressDyadicPoint E r)
  have hdist :
      dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i))
        (euclideanAddressDyadicPoint E r) <
      (precisionAddressNumeratorRadius n : ℝ) *
        dyadicRadius r := by
    calc
      dist
          (rationalEuclideanPoint
            (precisionAddressRationalVectorAtIndex n i))
          (euclideanAddressDyadicPoint E r) ≤
        dist
            (rationalEuclideanPoint
              (precisionAddressRationalVectorAtIndex n i)) x +
          dist x (euclideanAddressDyadicPoint E r) := htriangle
      _ < dyadicRadius r +
          Real.sqrt n * dyadicRadius r := by
        have hp' : dist x (euclideanAddressDyadicPoint E r) ≤
            Real.sqrt n * dyadicRadius r := by
          simpa only [dist_comm] using hp
        exact add_lt_add_of_lt_of_le hiq hp'
      _ ≤ (precisionAddressNumeratorRadius n : ℝ) *
          dyadicRadius r := by
        have hsqrt := precisionAddress_sqrt_le_shift n
        have hrad := dyadicRadius_pos r
        unfold precisionAddressNumeratorRadius
        push_cast
        nlinarith
  have hdistNonneg :
      0 ≤ dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i))
        (euclideanAddressDyadicPoint E r) := dist_nonneg
  have hradius :
      0 < (precisionAddressNumeratorRadius n : ℝ) *
        dyadicRadius r := by
    have hN : 0 < precisionAddressNumeratorRadius n := by
      unfold precisionAddressNumeratorRadius
      have h2 : 0 < 2 ^ precisionAddressEnumerationShift n := by positivity
      omega
    have hR : (0 : ℝ) < precisionAddressNumeratorRadius n := by
      exact_mod_cast hN
    exact mul_pos hR (dyadicRadius_pos r)
  have hsquare :
      dist
          (rationalEuclideanPoint
            (precisionAddressRationalVectorAtIndex n i))
          (euclideanAddressDyadicPoint E r) ^ 2 ≤
        ((precisionAddressNumeratorRadius n : ℝ) *
          dyadicRadius r) ^ 2 := by
    nlinarith
  change
    dist (rationalEuclideanPoint
        (precisionAddressRationalVectorAtIndex n i))
      (rationalEuclideanPoint (euclideanAddressDyadicVector E r)) ^ 2 ≤
      ((precisionAddressNumeratorRadius n : ℝ) * dyadicRadius r) ^ 2
    at hsquare
  rw [← precisionAddressSquaredDistance_eq] at hsquare
  rw [← precisionAddressNearbyRadius_cast] at hsquare
  exact_mod_cast hsquare

/-- The `r`-dyadic point represented by the chosen prefix belongs to the
canonical nearby set of every joint-precision witness.
Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressDyadicVector_mem_nearbyList
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    euclideanAddressDyadicVector E r ∈
      precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i) := by
  rw [euclideanAddressDyadicVector_numerator E r]
  exact precisionAddressNumerators_mem_nearbyList
    (precisionAddressRationalVectorAtIndex n i)
    (euclideanAddressDyadicNumerator E r)
    (by
      simpa only [euclideanAddressDyadicVector_numerator E r] using
        euclideanAddressDyadic_squared_near E r i hi)

/-- Unary-delimited binary rank code.  Its concrete pair-code length is
`2 * |natBits e| + 1`, exactly the paper's self-delimiting charge.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressSelfDelimitedRank (e : ℕ) : BitString :=
  pairCode (natBits e) []

/-- Decode the rank from its unary-delimited code.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressSelfDelimitedRankDecode
    (w : BitString) : ℕ :=
  decodeBits (decodeFirst w)

/-- The self-delimited rank code decodes to its rank.
Lutz--Mayordomo, Lemma 4.4. -/
@[simp] theorem precisionAddressSelfDelimitedRankDecode_code
    (e : ℕ) :
    precisionAddressSelfDelimitedRankDecode
      (precisionAddressSelfDelimitedRank e) = e := by
  unfold precisionAddressSelfDelimitedRankDecode
    precisionAddressSelfDelimitedRank
  rw [decodeFirst_pairCode]
  exact decodeBits_natBits e

/-- The self-delimited rank has exact length `2|s_e|+1`.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressSelfDelimitedRank_length
    (e : ℕ) :
    (precisionAddressSelfDelimitedRank e).length =
      2 * (natBits e).length + 1 := by
  rw [precisionAddressSelfDelimitedRank, length_pairCode]
  simp only [List.length_nil, Nat.add_zero]
  omega

/-- Decode a rank from the nearby list and recover its integer/fractional
address pair.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressIndexedOutput
    (n : ℕ) (hn : 0 < n)
    (z : (ℕ × ℕ) × ℕ) : Option BitString :=
  (precisionAddressNearbyDyadicList n z.1.1
      (precisionAddressRationalVectorAtIndex n z.1.2))[z.2]?.map
    (precisionAddressDyadicAddressWord n hn z.1.1)

/-- Rank decoding from `(r,i,e)` is computable.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressIndexedOutput_computable
    (n : ℕ) (hn : 0 < n) :
    Computable (precisionAddressIndexedOutput n hn) := by
  have houter : Computable
      (fun z : (ℕ × ℕ) × ℕ => z.1) := Computable.fst
  have hr : Computable
      (fun z : (ℕ × ℕ) × ℕ => z.1.1) :=
    Computable.fst.comp houter
  have hi : Computable
      (fun z : (ℕ × ℕ) × ℕ => z.1.2) :=
    Computable.snd.comp houter
  have he : Computable
      (fun z : (ℕ × ℕ) × ℕ => z.2) := Computable.snd
  have hq :=
    (precisionAddressRationalVectorAtIndex_computable n).comp hi
  have hlistArg := hr.pair hq
  have hlist :=
    (precisionAddressNearbyDyadicList_computable n).comp hlistArg
  have hrun := Computable.list_getElem?.comp hlist he
  have hword : Computable₂
      (fun (z : (ℕ × ℕ) × ℕ) (p : Fin n → ℚ) =>
        precisionAddressDyadicAddressWord n hn z.1.1 p) := by
    have houter : Computable
        (fun z : ((ℕ × ℕ) × ℕ) × (Fin n → ℚ) => z.1) :=
      Computable.fst
    have hscaleBase : Computable
        (fun z : (ℕ × ℕ) × ℕ => z.1.1) := by
      have hfst : Computable (fun z : (ℕ × ℕ) × ℕ => z.1) :=
        Computable.fst
      have hrbase : Computable (fun z : ℕ × ℕ => z.1) :=
        Computable.fst
      have h := hrbase.comp hfst
      exact h
    have hscale := hscaleBase.comp houter
    have hp : Computable
        (fun z : ((ℕ × ℕ) × ℕ) × (Fin n → ℚ) => z.2) :=
      Computable.snd
    have harg := hscale.pair hp
    have h := (precisionAddressDyadicAddressWord_computable n hn).comp harg
    exact h.to₂
  have hsome := (Computable.option_some.comp hword).to₂
  have h := Computable.option_bind hrun hsome
  exact h.of_eq (fun z => by
    simp only [precisionAddressIndexedOutput]
    cases hget : (precisionAddressNearbyDyadicList n z.1.1
        (precisionAddressRationalVectorAtIndex n z.1.2))[z.2]?
      <;> simp)

private def precisionAddressRankParse
    (xs : List BitString) : (ℕ × ℕ) × ℕ :=
  ((decodeBits (decodeFirst (xs.getD 0 [])),
    decodeBits (decodeSecond (xs.getD 0 []))),
    precisionAddressSelfDelimitedRankDecode (xs.getD 1 []))

private def precisionAddressRankProgram
    (n : ℕ) (hn : 0 < n)
    (xs : List BitString) : Option BitString :=
  precisionAddressIndexedOutput n hn
    (precisionAddressRankParse xs)

/-- The paper's rank machine: the first argument is the pair word for
`(r,q)`, and the second is the self-delimited rank word.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressRankMachine
    (n : ℕ) (hn : 0 < n) : List BitString →. BitString :=
  fun xs => (precisionAddressRankProgram n hn xs : Part BitString)

private theorem precisionAddressRankParse_computable :
    Computable precisionAddressRankParse := by
  have hget (j : ℕ) : Computable
      (fun xs : List BitString => xs.getD j ([] : BitString)) := by
    have h := (Primrec.list_getD ([] : BitString)).to_comp.comp
      (Computable.id : Computable (@id (List BitString)))
      (Computable.const j)
    exact h
  have hpair := hget 0
  have hr := decodeBits_computable.comp
    (decodeFirst_computable.comp hpair)
  have hi := decodeBits_computable.comp
    (decodeSecond_computable.comp hpair)
  have hrank := decodeBits_computable.comp
    (decodeFirst_computable.comp (hget 1))
  have h := (hr.pair hi).pair hrank
  exact h.of_eq (fun _ => rfl)

/-- The rank machine is a relative partial computable prefix-decompressor
candidate, uniformly for the empty oracle.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressRankMachine_partrecIn
    (n : ℕ) (hn : 0 < n) :
    PartrecIn {charOracle (∅ : Set ℕ)}
      (precisionAddressRankMachine n hn) := by
  have hprogram : Computable
      (precisionAddressRankProgram n hn) := by
    have h := (precisionAddressIndexedOutput_computable n hn).comp
      precisionAddressRankParse_computable
    exact h.of_eq (fun _ => rfl)
  have h := Computable.ofOption hprogram
  exact (h.partrecIn (O := {charOracle (∅ : Set ℕ)})).of_eq
    (fun _ => rfl)

/-- Correctness of the rank machine at every listed nearby dyadic vector.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressRankMachine_correct
    (n : ℕ) (hn : 0 < n)
    (r i e : ℕ) (p : Fin n → ℚ)
    (he :
      (precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i))[e]? = some p) :
    precisionAddressDyadicAddressWord n hn r p ∈
      precisionAddressRankMachine n hn
        [pairCode (natBits r) (natBits i),
          precisionAddressSelfDelimitedRank e] := by
  have hr : decodeBits (natBits r) = r := decodeBits_natBits r
  have hi : decodeBits (natBits i) = i := decodeBits_natBits i
  have hparse :
      precisionAddressRankParse
        [pairCode (natBits r) (natBits i),
          precisionAddressSelfDelimitedRank e] = ((r, i), e) := by
    simp [precisionAddressRankParse,
      precisionAddressSelfDelimitedRank,
      precisionAddressSelfDelimitedRankDecode,
      decodeFirst_pairCode, decodeSecond_pairCode]
    exact ⟨⟨hr, hi⟩, decodeBits_natBits e⟩
  have houtput :
      precisionAddressIndexedOutput n hn ((r, i), e) =
        some (precisionAddressDyadicAddressWord n hn r p) := by
    unfold precisionAddressIndexedOutput
    rw [he]
    rfl
  change precisionAddressDyadicAddressWord n hn r p ∈
    (precisionAddressRankProgram n hn
      [pairCode (natBits r) (natBits i),
        precisionAddressSelfDelimitedRank e] : Part BitString)
  unfold precisionAddressRankProgram
  rw [hparse, houtput]
  exact Part.mem_some _

private theorem exists_precisionAddressRankComplexityBound (n : ℕ) :
    ∃ b : ℕ, ∀ e : ℕ,
      e < precisionAddressCandidateCount n →
      oracleComplexity (∅ : Set ℕ)
        (precisionAddressSelfDelimitedRank e) ≤ b := by
  have hcount : 0 < precisionAddressCandidateCount n := by
    unfold precisionAddressCandidateCount precisionAddressCoordinateCount
    positivity
  have hnonempty :
      (Finset.univ.image
        (fun e : Fin (precisionAddressCandidateCount n) =>
          oracleComplexity (∅ : Set ℕ)
            (precisionAddressSelfDelimitedRank e.val))).Nonempty := by
    refine ⟨oracleComplexity (∅ : Set ℕ)
      (precisionAddressSelfDelimitedRank
        (⟨0, hcount⟩ : Fin (precisionAddressCandidateCount n)).val), ?_⟩
    exact Finset.mem_image.mpr
      ⟨⟨0, hcount⟩, Finset.mem_univ _, rfl⟩
  refine ⟨(Finset.univ.image
      (fun e : Fin (precisionAddressCandidateCount n) =>
        oracleComplexity (∅ : Set ℕ)
          (precisionAddressSelfDelimitedRank e.val))).max' hnonempty, ?_⟩
  intro e he
  exact Finset.le_max'
    (Finset.univ.image
      (fun e : Fin (precisionAddressCandidateCount n) =>
        oracleComplexity (∅ : Set ℕ)
          (precisionAddressSelfDelimitedRank e.val)))
    (oracleComplexity (∅ : Set ℕ)
      (precisionAddressSelfDelimitedRank e))
    (Finset.mem_image.mpr
      ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)

/-- Reverse half of Lutz--Mayordomo Lemma 4.4: one natural constant,
chosen before the point, expansion and precision, bounds the complexity
of the integer-part/interleaved-prefix address by joint precision
complexity. -/
theorem euclideanPrecisionAddressComplexity_le_jointPrecision
    (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (E : EuclideanBinaryAddress n x) (r : ℕ),
      euclideanPrecisionAddressComplexity hn E r ≤
        jointPrecisionComplexityNat n x r + c := by
  obtain ⟨machineCost, hmachine⟩ :=
    oracle_tuple_bounds_composition (∅ : Set ℕ) 2
      (precisionAddressRankMachine n hn)
      (precisionAddressRankMachine_partrecIn n hn)
  obtain ⟨rankCost, hrank⟩ :=
    exists_precisionAddressRankComplexityBound n
  refine ⟨machineCost + rankCost, ?_⟩
  intro x E r
  obtain ⟨i, hi, hjoint⟩ :=
    jointPrecisionComplexityNat_attained n x r
  have hmember :=
    euclideanAddressDyadicVector_mem_nearbyList E r i hi
  obtain ⟨e, he⟩ :=
    (List.mem_iff_getElem?).mp hmember
  have heLength :
      e < (precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i)).length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none
      (l := precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i))
      (Nat.le_of_not_gt hnot)
    rw [hnone] at he
    cases he
  have heCount : e < precisionAddressCandidateCount n :=
    heLength.trans_le
      (precisionAddressNearbyDyadicList_length_le n r
        (precisionAddressRationalVectorAtIndex n i))
  have hout := precisionAddressRankMachine_correct n hn r i e
    (euclideanAddressDyadicVector E r) he
  have hcost := hmachine
    [pairCode (natBits r) (natBits i),
      precisionAddressSelfDelimitedRank e]
    (precisionAddressDyadicAddressWord n hn r
      (euclideanAddressDyadicVector E r))
    (by simp) hout
  have hcost' :
      oracleComplexity (∅ : Set ℕ)
          (euclideanPrecisionAddressWord hn E r) ≤
        oraclePairComplexity (∅ : Set ℕ) r i +
          oracleComplexity (∅ : Set ℕ)
            (precisionAddressSelfDelimitedRank e) + machineCost := by
    rw [precisionAddressDyadicAddressWord_address hn E r] at hcost
    simpa only [oraclePairComplexity,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_assoc] using hcost
  have hrankBound := hrank e heCount
  unfold euclideanPrecisionAddressComplexity
  rw [hjoint]
  omega

end

end Kolmogorov.PointToSet
