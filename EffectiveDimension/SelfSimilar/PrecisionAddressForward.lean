/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.PrecisionAddressCoding

/-!
# Forward decoding of precision addresses

A finite precision address consists of the rational code for the signed
integer coordinates and an interleaved binary word for the fractional
coordinates.  Appending a dimension-dependent constant-width block gives a
rational point at the required dyadic precision.  A prefix machine realizes
this operation by reserving the last constant number of program bits for that
block.

The manuscript uses a non-strict Euclidean estimate.  The project precision
complexity uses strict open balls, so the decoder spends
`euclideanAddressRefinementWidth n = n * dyadicGridShift n` advice bits.  The
strict estimate already proved in `PrecisionAddressCoding` then places the
resulting rational point inside the open ball.  This changes the manuscript
constant by a quantity depending only on the dimension.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Lemma 4.4, forward inequality (4.4).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric
open scoped Computability ENNReal Topology BigOperators

noncomputable section

/-- Decode an address word together with a constant-width refinement block as
an `n`-dimensional rational vector.  The first address component supplies the
signed integer coordinates, while the second component and the refinement
block supply the interleaved fractional digits.
Lutz--Mayordomo, Lemma 4.4, forward decoding machine. -/
def euclideanAddressForwardVector
    (n : ℕ) (z : BitString × BitString) : Fin n → ℚ :=
  fun j =>
    rationalEuclideanVectorDecode n (decodeFirst z.1) j +
      Kolmogorov.bitsValue
        (deinterleaveCoordinate n
          (euclideanPrecisionAddressScale n z.1 + dyadicGridShift n)
          (decodeSecond z.1 ++ z.2) j)

/-- The forward rational-vector decoder is computable for every dimension.
Lutz--Mayordomo, Lemma 4.4, effectiveness of the machine `M`. -/
theorem euclideanAddressForwardVector_computable (n : ℕ) :
    Computable (euclideanAddressForwardVector n) := by
  have haddress :
      Computable (fun z : BitString × BitString => z.1) :=
    Computable.fst
  have hsuffix :
      Computable (fun z : BitString × BitString => z.2) :=
    Computable.snd
  have hintegerCode := decodeFirst_computable.comp haddress
  have hintegerVector :=
    (rationalEuclideanVectorDecode_computable n).comp hintegerCode
  have hfractionalCode := decodeSecond_computable.comp haddress
  have hword :=
    Computable₂.comp Primrec.list_append.to_comp hfractionalCode hsuffix
  have hscale :=
    (euclideanPrecisionAddressScale_computable n).comp haddress
  have hrefinedScale :=
    Computable₂.comp Primrec.nat_add.to_comp hscale
      (Computable.const (dyadicGridShift n))
  have hcoord : ∀ j : Fin n,
      Computable (fun z : BitString × BitString =>
        euclideanAddressForwardVector n z j) := by
    intro j
    have hintegerCoordinate :=
      Computable.fin_app.comp hintegerVector (Computable.const j)
    have hslice :=
      (deinterleaveCoordinate_computable n j).comp
        (hword.pair hrefinedScale)
    have hfraction := Kolmogorov.computable_bitsValue.comp hslice
    have hsum :=
      computable₂_ratAdd.comp hintegerCoordinate hfraction
    exact hsum
  have h := computable_rational_coordinates
    (euclideanAddressForwardVector n) hcoord
  exact h

/-- Encode the rational vector produced by the forward address decoder.
Lutz--Mayordomo, Lemma 4.4, rational output `q` of the machine `M`. -/
def euclideanAddressForwardCode
    (n : ℕ) (z : BitString × BitString) : BitString :=
  rationalEuclideanVectorCode n (euclideanAddressForwardVector n z)

/-- The rational code produced by the forward decoder is computable.
Lutz--Mayordomo, Lemma 4.4, effectiveness of the output code. -/
theorem euclideanAddressForwardCode_computable (n : ℕ) :
    Computable (euclideanAddressForwardCode n) := by
  have h := (rationalEuclideanVectorCode_computable n).comp
    (euclideanAddressForwardVector_computable n)
  exact h

/-- Natural presentation index represented by the forward rational code.
Lutz--Mayordomo, Lemma 4.4, rational center selected by `M`. -/
def euclideanAddressForwardIndex
    (n : ℕ) (z : BitString × BitString) : ℕ :=
  decodeBits (euclideanAddressForwardCode n z)

/-- The presentation index produced by the forward decoder is computable.
Lutz--Mayordomo, Lemma 4.4, effective rational-center enumeration. -/
theorem euclideanAddressForwardIndex_computable (n : ℕ) :
    Computable (euclideanAddressForwardIndex n) := by
  have h := decodeBits_computable.comp
    (euclideanAddressForwardCode_computable n)
  exact h

/-- The natural code of the forward presentation index is exactly the
rational-vector code emitted by the decoder.
Lutz--Mayordomo, Lemma 4.4, agreement of the two finite encodings of `q`. -/
theorem euclideanAddressForwardIndex_code
    (n : ℕ) (z : BitString × BitString) :
    natBits (euclideanAddressForwardIndex n z) =
      euclideanAddressForwardCode n z := by
  unfold euclideanAddressForwardIndex euclideanAddressForwardCode
  unfold rationalEuclideanVectorCode
  congr 1
  exact decodeBits_natBits _

/-- Pair the recovered precision with the rational-vector code produced by the
forward decoder.
Lutz--Mayordomo, Lemma 4.4, output pair `(r,q)` of the machine `M`. -/
def euclideanAddressForwardOutput
    (n : ℕ) (z : BitString × BitString) : BitString :=
  pairCode (natBits (euclideanPrecisionAddressScale n z.1))
    (euclideanAddressForwardCode n z)

/-- The complete forward output map is computable for every dimension.
Lutz--Mayordomo, Lemma 4.4, computability of `(r,q)`. -/
theorem euclideanAddressForwardOutput_computable (n : ℕ) :
    Computable (euclideanAddressForwardOutput n) := by
  have haddress :
      Computable (fun z : BitString × BitString => z.1) :=
    Computable.fst
  have hscale :=
    (euclideanPrecisionAddressScale_computable n).comp haddress
  have hfirst := natBits_computable.comp hscale
  have hsecond := euclideanAddressForwardCode_computable n
  have h := pairCode_computable.comp (hfirst.pair hsecond)
  exact h

private theorem interleavedPrefix_take_of_le
    {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) {r s : ℕ} (hrs : r ≤ s) :
    (interleavedPrefix hn digits s).take (n * r) =
      interleavedPrefix hn digits r := by
  apply List.ext_getElem
  · rw [List.length_take, interleavedPrefix_length,
      interleavedPrefix_length]
    rw [min_eq_left (Nat.mul_le_mul_left n hrs)]
  · intro p hpLeft hpRight
    have hp : p < n * r := by
      simpa only [interleavedPrefix_length] using hpRight
    have hps : p < n * s :=
      hp.trans_le (Nat.mul_le_mul_left n hrs)
    simp only [List.getElem_take]
    rw [interleavedPrefix_getElem hn digits s p hps,
      interleavedPrefix_getElem hn digits r p hp]

/-- The coarse interleaved word followed by its refinement block is exactly the
interleaved word at the refined precision.
Lutz--Mayordomo, Lemma 4.4, decomposition `wv` of the refined word. -/
theorem euclideanFractionalPrefix_append_refinement
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanFractionalPrefix hn E r ++
        euclideanAddressRefinementBlock hn E r =
      euclideanFractionalPrefix hn E (r + dyadicGridShift n) := by
  unfold euclideanFractionalPrefix euclideanAddressRefinementBlock
  rw [← interleavedPrefix_take_of_le hn E.digits
    (Nat.le_add_right r (dyadicGridShift n))]
  exact List.take_append_drop (n * r)
    (interleavedPrefix hn E.digits (r + dyadicGridShift n))

/-- On a genuine precision address and its selected refinement block, the
forward rational vector is exactly the coordinatewise dyadic truncation at the
refined precision.  In particular, the signed integer part is preserved.
Lutz--Mayordomo, Lemma 4.4, correctness of the decoder on `wv`. -/
theorem euclideanAddressForwardVector_address
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanAddressForwardVector n
        (euclideanPrecisionAddressWord hn E r,
          euclideanAddressRefinementBlock hn E r) =
      euclideanAddressDyadicVector E (r + dyadicGridShift n) := by
  funext j
  unfold euclideanAddressForwardVector euclideanAddressDyadicVector
  rw [euclideanPrecisionAddressScale_word hn E r]
  unfold euclideanPrecisionAddressWord
  rw [decodeFirst_pairCode, decodeSecond_pairCode]
  unfold euclideanIntegerPartWord
  rw [rationalEuclideanVectorDecode_code]
  rw [euclideanFractionalPrefix_append_refinement hn E r]
  have hslice :
      deinterleaveCoordinate n (r + dyadicGridShift n)
        (euclideanFractionalPrefix hn E (r + dyadicGridShift n)) j =
      binaryPrefix (E.digits j) (r + dyadicGridShift n) := by
    simpa only [euclideanFractionalPrefix] using
      (deinterleaveCoordinate_interleavedPrefix hn E.digits
        (r + dyadicGridShift n) j)
  rw [hslice]

/-- On a genuine address and its refinement block, the decoder emits the
rational-vector code of the refined dyadic truncation.
Lutz--Mayordomo, Lemma 4.4, correctness of the finite output word. -/
theorem euclideanAddressForwardCode_address
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanAddressForwardCode n
        (euclideanPrecisionAddressWord hn E r,
          euclideanAddressRefinementBlock hn E r) =
      rationalEuclideanVectorCode n
        (euclideanAddressDyadicVector E (r + dyadicGridShift n)) := by
  unfold euclideanAddressForwardCode
  rw [euclideanAddressForwardVector_address hn E r]

/-- On a genuine address and its refinement block, the complete decoder output
is the recovered precision paired with the refined rational-vector code.
Lutz--Mayordomo, Lemma 4.4, correctness of `(r,q)`. -/
theorem euclideanAddressForwardOutput_address
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanAddressForwardOutput n
        (euclideanPrecisionAddressWord hn E r,
          euclideanAddressRefinementBlock hn E r) =
      pairCode (natBits r)
        (rationalEuclideanVectorCode n
          (euclideanAddressDyadicVector E
            (r + dyadicGridShift n))) := by
  unfold euclideanAddressForwardOutput
  rw [euclideanPrecisionAddressScale_word hn E r,
    euclideanAddressForwardCode_address hn E r]

/-- The Euclidean presentation interprets the index produced by the decoder as
exactly the rational point represented by its decoded vector.
Lutz--Mayordomo, Lemma 4.4, interpretation of the rational output. -/
theorem euclideanAddressForwardIndex_center
    (n : ℕ) (z : BitString × BitString) :
    (euclideanPresentation n).ι (euclideanAddressForwardIndex n z) =
      rationalEuclideanPoint (euclideanAddressForwardVector n z) := by
  unfold euclideanAddressForwardIndex euclideanAddressForwardCode
  exact euclideanPresentation_rationalVectorCode_center n
    (euclideanAddressForwardVector n z)

/-- The point decoded from a genuine address obeys the manuscript's
coordinate-truncation estimate at the refined precision.
Lutz--Mayordomo, Lemma 4.4, estimate preceding (4.4). -/
theorem euclideanAddressForwardIndex_dist_le
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    dist
        ((euclideanPresentation n).ι
          (euclideanAddressForwardIndex n
            (euclideanPrecisionAddressWord hn E r,
              euclideanAddressRefinementBlock hn E r))) x ≤
      Real.sqrt n * dyadicRadius (r + dyadicGridShift n) := by
  rw [euclideanAddressForwardIndex_center,
    euclideanAddressForwardVector_address hn E r]
  simpa only [euclideanAddressDyadicPoint] using
    euclideanAddressDyadicPoint_dist_le E (r + dyadicGridShift n)

/-- The dimension-dependent refinement makes the decoded presentation point a
member of the project's strict open precision ball.
Lutz--Mayordomo, Lemma 4.4, open-ball form of the forward estimate. -/
theorem euclideanAddressForwardIndex_mem_ball
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    (euclideanPresentation n).ι
        (euclideanAddressForwardIndex n
          (euclideanPrecisionAddressWord hn E r,
            euclideanAddressRefinementBlock hn E r)) ∈
      Metric.ball x (dyadicRadius r) := by
  rw [euclideanAddressForwardIndex_center,
    euclideanAddressForwardVector_address hn E r]
  simpa only [euclideanAddressDyadicPoint] using
    euclideanAddressDyadicPoint_mem_ball E r

private def constantWidthProgramCore
    (m : ℕ) (p : BitString) : BitString :=
  p.take (p.length - m)

private def constantWidthProgramSuffix
    (m : ℕ) (p : BitString) : BitString :=
  p.drop (p.length - m)

private theorem constantWidthProgramCore_computable (m : ℕ) :
    Computable (constantWidthProgramCore m) := by
  have hlength : Computable (fun p : BitString => p.length) :=
    Primrec.list_length.to_comp
  have hcut := Computable₂.comp Primrec.nat_sub.to_comp hlength
    (Computable.const m)
  have hid : Computable (fun p : BitString => p) := Computable.id
  have h := Computable₂.comp Primrec.list_take.to_comp hcut hid
  exact h

private theorem constantWidthProgramSuffix_computable (m : ℕ) :
    Computable (constantWidthProgramSuffix m) := by
  have hlength : Computable (fun p : BitString => p.length) :=
    Primrec.list_length.to_comp
  have hcut := Computable₂.comp Primrec.nat_sub.to_comp hlength
    (Computable.const m)
  have hid : Computable (fun p : BitString => p) := Computable.id
  have h := Computable₂.comp Primrec.list_drop.to_comp hcut hid
  exact h

private def euclideanAddressForwardPost
    (n m : ℕ)
    (z : (BitString × BitString) × BitString) : BitString :=
  euclideanAddressForwardOutput n
    (z.2, constantWidthProgramSuffix m z.1.1)

private theorem euclideanAddressForwardPost_computable
    (n m : ℕ) :
    Computable (euclideanAddressForwardPost n m) := by
  have houter :
      Computable (fun z : (BitString × BitString) × BitString => z.1) :=
    Computable.fst
  have hprogram :=
    (Computable.fst :
      Computable (fun z : BitString × BitString => z.1)).comp houter
  have haddress :
      Computable (fun z : (BitString × BitString) × BitString => z.2) :=
    Computable.snd
  have hsuffix := (constantWidthProgramSuffix_computable m).comp hprogram
  have harg := haddress.pair hsuffix
  have h := (euclideanAddressForwardOutput_computable n).comp harg
  exact h

/-- Prefix machine obtained by reserving the last
`euclideanAddressRefinementWidth n` bits of a program as the refinement block,
running `U` on the remaining program, and applying the forward decoder to the
result.
Lutz--Mayordomo, Lemma 4.4, machine `M` for the forward inequality. -/
def euclideanAddressForwardMachine
    (n : ℕ) (U : Map) : Map :=
  fun pr =>
    if euclideanAddressRefinementWidth n ≤ pr.1.length then
      (U
        (constantWidthProgramCore
          (euclideanAddressRefinementWidth n) pr.1, pr.2)).map
        (fun address =>
          euclideanAddressForwardPost n
            (euclideanAddressRefinementWidth n) (pr, address))
    else Part.none

/-- If `U` is computable relative to an oracle, then the forward suffix machine
is computable relative to the same oracle.
Lutz--Mayordomo, Lemma 4.4, effectiveness of `M`. -/
theorem euclideanAddressForwardMachine_isDecompressorIn
    (n : ℕ) (O : ℕ →. ℕ) (U : Map)
    (hU : IsDecompressorIn O U) :
    IsDecompressorIn O (euclideanAddressForwardMachine n U) := by
  rw [isDecompressorIn_iff_partrecIn] at hU ⊢
  have hprogramLength :
      Primrec (fun pr : BitString × BitString => pr.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hwidth :
      Primrec (fun _pr : BitString × BitString =>
        euclideanAddressRefinementWidth n) :=
    Primrec.const _
  have hguardPrim := Primrec.nat_le.comp hwidth hprogramLength
  have hguard := hguardPrim.decide.to_comp
  have hprogram :
      Computable (fun pr : BitString × BitString => pr.1) :=
    Computable.fst
  have hcondition :
      Computable (fun pr : BitString × BitString => pr.2) :=
    Computable.snd
  have hcore :=
    (constantWidthProgramCore_computable
      (euclideanAddressRefinementWidth n)).comp hprogram
  have hrun := hU.comp (hcore.pair hcondition).computableIn
  have hpostBase := euclideanAddressForwardPost_computable n
    (euclideanAddressRefinementWidth n)
  have hpost := hpostBase.to₂
  exact (PartrecIn.cond hguard.computableIn
    (hrun.map hpost.computableIn₂) PartrecIn.none).of_eq
      (fun pr => by
        simp only [euclideanAddressForwardMachine,
          Bool.cond_decide])

private theorem constantWidthProgramCore_prefix
    (m : ℕ) {p q : BitString} (hpre : p <+: q) :
    constantWidthProgramCore m p <+:
      constantWidthProgramCore m q := by
  unfold constantWidthProgramCore
  calc
    p.take (p.length - m) <+: q.take (p.length - m) :=
      hpre.take _
    _ <+: q.take (q.length - m) := by
      rw [List.take_isPrefix_take]
      exact Or.inl (Nat.sub_le_sub_right hpre.length_le m)

/-- Reserving the same number of trailing bits from every program preserves
prefix-freeness of a prefix machine.
Lutz--Mayordomo, Lemma 4.4, prefix property of `M`. -/
theorem euclideanAddressForwardMachine_isPrefixMachine
    (n : ℕ) (U : Map) (hU : IsPrefixMachine U) :
    IsPrefixMachine (euclideanAddressForwardMachine n U) := by
  intro y p hp q hq hpre
  change (euclideanAddressForwardMachine n U (p, y)).Dom at hp
  change (euclideanAddressForwardMachine n U (q, y)).Dom at hq
  dsimp [euclideanAddressForwardMachine] at hp hq
  split_ifs at hp with hpwidth
  · split_ifs at hq with hqwidth
    · have hcorePrefix :=
        constantWidthProgramCore_prefix
          (euclideanAddressRefinementWidth n) hpre
      have hcoreEq := hU y hp hq hcorePrefix
      have hcoreLength := congrArg List.length hcoreEq
      have hpCut :
          p.length - euclideanAddressRefinementWidth n ≤ p.length :=
        Nat.sub_le _ _
      have hqCut :
          q.length - euclideanAddressRefinementWidth n ≤ q.length :=
        Nat.sub_le _ _
      simp only [constantWidthProgramCore, List.length_take,
        min_eq_left hpCut, min_eq_left hqCut] at hcoreLength
      have hlength : p.length = q.length := by omega
      exact hpre.eq_of_length hlength
    · exact False.elim hq
  · exact False.elim hp

/-- Appending a refinement block of the declared width to a `U`-program causes
the forward suffix machine to emit the decoded pair `(r,q)`.
Lutz--Mayordomo, Lemma 4.4, operational behavior of `M` on `pi v`. -/
theorem euclideanAddressForwardMachine_produces
    (n : ℕ) (U : Map)
    (p v y address : BitString)
    (hv : v.length = euclideanAddressRefinementWidth n)
    (hp : produces U p y address) :
    produces (euclideanAddressForwardMachine n U) (p ++ v) y
      (euclideanAddressForwardOutput n (address, v)) := by
  change _ ∈
    (if euclideanAddressRefinementWidth n ≤ (p ++ v).length then
      (U
        (constantWidthProgramCore
          (euclideanAddressRefinementWidth n) (p ++ v), y)).map
        (fun address' =>
          euclideanAddressForwardPost n
            (euclideanAddressRefinementWidth n)
            ((p ++ v, y), address'))
    else Part.none)
  have hwidth :
      euclideanAddressRefinementWidth n ≤ (p ++ v).length := by
    simp only [List.length_append, hv]
    omega
  have hcore :
      constantWidthProgramCore
          (euclideanAddressRefinementWidth n) (p ++ v) = p := by
    simp [constantWidthProgramCore, hv]
  have hsuffix :
      constantWidthProgramSuffix
          (euclideanAddressRefinementWidth n) (p ++ v) = v := by
    simp [constantWidthProgramSuffix, hv]
  rw [ite_eq_left hwidth, Part.mem_map_iff]
  refine ⟨address, ?_, ?_⟩
  · simpa only [hcore] using hp
  · simp only [euclideanAddressForwardPost, hsuffix]

/-- The universal prefix machine describes the decoded pair using a shortest
program for the address followed by the constant-width refinement block.  The
machine constant is selected before the address and block.
Lutz--Mayordomo, Lemma 4.4, program-length estimate for (4.4). -/
theorem euclideanAddressForwardOutput_complexity (n : ℕ) :
    ∃ c : ℕ, ∀ (address v : BitString),
      v.length = euclideanAddressRefinementWidth n →
      oracleComplexity (∅ : Set ℕ)
          (euclideanAddressForwardOutput n (address, v)) ≤
        oracleComplexity (∅ : Set ℕ) address +
          euclideanAddressRefinementWidth n + c := by
  have hU := exists_optimalOraclePrefix_spec (∅ : Set ℕ)
  obtain ⟨c, hc⟩ := hU.2.2
    (euclideanAddressForwardMachine n
      (optimalOraclePrefix (∅ : Set ℕ)))
    (euclideanAddressForwardMachine_isDecompressorIn n
      (charOracle (∅ : Set ℕ))
      (optimalOraclePrefix (∅ : Set ℕ)) hU.1)
    (euclideanAddressForwardMachine_isPrefixMachine n
      (optimalOraclePrefix (∅ : Set ℕ)) hU.2.1)
  refine ⟨c, ?_⟩
  intro address v hv
  obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
    (exists_optimalOraclePrefix_finite (∅ : Set ℕ) address [])
  have hlenNat :
      p.length = oracleComplexity (∅ : Set ℕ) address := by
    apply ENat.natCast_inj.mp
    exact hlen.trans
      (oraclePrefixComplexity_coe (∅ : Set ℕ) address []).symm
  have hprod := euclideanAddressForwardMachine_produces n
    (optimalOraclePrefix (∅ : Set ℕ)) p v [] address hv hp
  have hbound :
      (oracleComplexity (∅ : Set ℕ)
          (euclideanAddressForwardOutput n (address, v)) : ENat) ≤
        ((oracleComplexity (∅ : Set ℕ) address +
          euclideanAddressRefinementWidth n + c : ℕ) : ENat) := by
    calc
      (oracleComplexity (∅ : Set ℕ)
          (euclideanAddressForwardOutput n (address, v)) : ENat) =
        KP (optimalOraclePrefix (∅ : Set ℕ))
          (euclideanAddressForwardOutput n (address, v)) [] :=
        oraclePrefixComplexity_coe (∅ : Set ℕ)
          (euclideanAddressForwardOutput n (address, v)) []
      _ ≤ KP (euclideanAddressForwardMachine n
            (optimalOraclePrefix (∅ : Set ℕ)))
          (euclideanAddressForwardOutput n (address, v)) [] +
            (c : ENat) := hc _ []
      _ ≤ ((p ++ v).length : ENat) + (c : ENat) := by
        simpa only [programLength] using
          (add_le_add (KP_le_programLength_of_produces hprod)
            (le_refl (c : ENat)))
      _ = ((oracleComplexity (∅ : Set ℕ) address +
          euclideanAddressRefinementWidth n + c : ℕ) : ENat) := by
        simp only [List.length_append, hlenNat, hv,
          ENat.natCast_add]
  exact ENat.natCast_le_natCast.mp hbound

private theorem jointPrecisionComplexityNat_le_forwardCenter
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    jointPrecisionComplexityNat n x r ≤
      oraclePairComplexity (∅ : Set ℕ) r i := by
  unfold jointPrecisionComplexityNat
  apply ENat.toNat_le_toNat
  · apply iInf₂_le_of_le i hi
    simpa only [oraclePairComplexity, oracleComplexity] using
      (oraclePrefixComplexity_coe (∅ : Set ℕ)
        (pairCode (natBits r) (natBits i)) []).le
  · exact exists_optimalOraclePrefix_finite (∅ : Set ℕ)
      (pairCode (natBits r) (natBits i)) []

/-- Forward half of Lutz--Mayordomo Lemma 4.4 in the project's strict-ball
convention.  One dimension-dependent constant is selected before the point,
chosen coordinate expansions, and precision:
`K_r(r,x) ≤ K(floor x, S[0..n*r-1]) + c`.
Lutz--Mayordomo, Lemma 4.4, inequality (4.4). -/
theorem jointPrecisionComplexityNat_le_euclideanPrecisionAddressComplexity
    (n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ),
      jointPrecisionComplexityNat n x r ≤
        euclideanPrecisionAddressComplexity hn E r + c := by
  obtain ⟨c, hc⟩ := euclideanAddressForwardOutput_complexity n
  refine ⟨euclideanAddressRefinementWidth n + c, ?_⟩
  intro x hn E r
  have hv := euclideanAddressRefinementBlock_length hn E r
  have houtput := hc
    (euclideanPrecisionAddressWord hn E r)
    (euclideanAddressRefinementBlock hn E r) hv
  rw [euclideanAddressForwardOutput_address hn E r] at houtput
  have hcenter :
      dist
          ((euclideanPresentation n).ι
            (euclideanAddressForwardIndex n
              (euclideanPrecisionAddressWord hn E r,
                euclideanAddressRefinementBlock hn E r))) x <
        dyadicRadius r :=
    Metric.mem_ball.mp
      (euclideanAddressForwardIndex_mem_ball hn E r)
  have hjoint := jointPrecisionComplexityNat_le_forwardCenter
    n x r
      (euclideanAddressForwardIndex n
        (euclideanPrecisionAddressWord hn E r,
          euclideanAddressRefinementBlock hn E r)) hcenter
  unfold oraclePairComplexity at hjoint
  rw [euclideanAddressForwardIndex_code n
      (euclideanPrecisionAddressWord hn E r,
        euclideanAddressRefinementBlock hn E r),
    euclideanAddressForwardCode_address hn E r] at hjoint
  have h := hjoint.trans houtput
  calc
    jointPrecisionComplexityNat n x r ≤
        oracleComplexity (∅ : Set ℕ)
          (euclideanPrecisionAddressWord hn E r) +
          euclideanAddressRefinementWidth n + c := h
    _ = euclideanPrecisionAddressComplexity hn E r +
        (euclideanAddressRefinementWidth n + c) := by
      simp only [euclideanPrecisionAddressComplexity, Nat.add_assoc]

end

end Kolmogorov.PointToSet
