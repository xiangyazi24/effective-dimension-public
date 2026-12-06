/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.InterleavedBinaryComplexity
import Mathlib.Tactic.Ring

/-!
# Pair codes and doubled interleaved words

Two `n`-coordinate interleaved words are converted to one
`(n+n)`-coordinate round-robin word and back. The raw conversion carries
its precision as a logarithmic parameter. A second interface places the
coordinate count and precision in `interleavingMetadata`; conversion of
these complete finite descriptions then costs only an additive constant.

Neil Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

/-- Combine two `n`-coordinate round-robin words by returning each to
coordinate-major order, concatenating the coordinate blocks, and
interleaving the resulting `n+n` coordinates.
N. Lutz, Section 6, paired coordinate prefixes. -/
def interleavedPairWord
    (n r : ℕ) (u v : BitString) : BitString :=
  interleave (n + n) r
    (deinterleave n r u ++ deinterleave n r v)

/-- The doubled interleaved word always contains `2*(n*r)` bits.
N. Lutz, Section 6, paired coordinate-prefix length. -/
@[simp] theorem interleavedPairWord_length
    (n r : ℕ) (u v : BitString) :
    (interleavedPairWord n r u v).length = 2 * (n * r) := by
  rw [interleavedPairWord, interleave_length]
  ring

private def pairCodeToInterleavedWord
    (n : ℕ) (z : BitString × ℕ) : BitString :=
  interleavedPairWord n z.2
    (decodeFirst z.1) (decodeSecond z.1)

private theorem pairCodeToInterleavedWord_computable (n : ℕ) :
    Computable (pairCodeToInterleavedWord n) := by
  have hword : Computable (fun z : BitString × ℕ => z.1) :=
    Computable.fst
  have hscale : Computable (fun z : BitString × ℕ => z.2) :=
    Computable.snd
  have hleftWord := decodeFirst_computable.comp hword
  have hrightWord := decodeSecond_computable.comp hword
  have hshape := (Computable.const n).pair hscale
  have hleftArg := hshape.pair hleftWord
  have hrightArg := hshape.pair hrightWord
  have hleft := deinterleave_parameters_computable.comp hleftArg
  have hright := deinterleave_parameters_computable.comp hrightArg
  have happend := Primrec.list_append.to_comp.comp hleft hright
  have hdouble := (Computable.const (n + n)).pair hscale
  have harg := hdouble.pair happend
  have h := interleave_parameters_computable.comp harg
  exact h.of_eq (fun _ => rfl)

private def interleavedWordToPairCode
    (n : ℕ) (z : BitString × ℕ) : BitString :=
  pairCode
    (interleave n z.2
      ((deinterleave (n + n) z.2 z.1).take (n * z.2)))
    (interleave n z.2
      ((deinterleave (n + n) z.2 z.1).drop (n * z.2)))

private theorem interleavedWordToPairCode_computable (n : ℕ) :
    Computable (interleavedWordToPairCode n) := by
  have hword : Computable (fun z : BitString × ℕ => z.1) :=
    Computable.fst
  have hscale : Computable (fun z : BitString × ℕ => z.2) :=
    Computable.snd
  have hdouble := (Computable.const (n + n)).pair hscale
  have hmajorArg := hdouble.pair hword
  have hmajor := deinterleave_parameters_computable.comp hmajorArg
  have hcut := Primrec.nat_mul.to_comp.comp
    (Computable.const n) hscale
  have htake := Primrec.list_take.to_comp.comp hcut hmajor
  have hdrop := Primrec.list_drop.to_comp.comp hcut hmajor
  have hshape := (Computable.const n).pair hscale
  have hleftArg := hshape.pair htake
  have hrightArg := hshape.pair hdrop
  have hleft := interleave_parameters_computable.comp hleftArg
  have hright := interleave_parameters_computable.comp hrightArg
  have h := pairCode_computable.comp (hleft.pair hright)
  exact h.of_eq (fun _ => rfl)

private theorem interleavedWordToPairCode_pairCodeToInterleavedWord
    {n r : ℕ} (hn : 0 < n) (u v : BitString)
    (hu : u.length = n * r) (hv : v.length = n * r) :
    interleavedWordToPairCode n
      (pairCodeToInterleavedWord n (pairCode u v, r), r) =
      pairCode u v := by
  have hmajorLength :
      (deinterleave n r u ++ deinterleave n r v).length =
        (n + n) * r := by
    simp only [List.length_append, deinterleave_length]
    ring
  have hmajor :=
    deinterleave_interleave (n := n + n) (r := r)
      (by omega : 0 < n + n)
      (deinterleave n r u ++ deinterleave n r v)
      hmajorLength
  have hleftLength : (deinterleave n r u).length = n * r :=
    deinterleave_length n r u
  have htake :
      (deinterleave n r u ++ deinterleave n r v).take (n * r) =
        deinterleave n r u := by
    rw [← hleftLength, List.take_left]
  have hdrop :
      (deinterleave n r u ++ deinterleave n r v).drop (n * r) =
        deinterleave n r v := by
    rw [← hleftLength, List.drop_left]
  unfold interleavedWordToPairCode
    pairCodeToInterleavedWord interleavedPairWord
  simp only [decodeFirst_pairCode, decodeSecond_pairCode]
  rw [hmajor, htake, hdrop,
    interleave_deinterleave hn u hu,
    interleave_deinterleave hn v hv]

/-- The pair code of two length-`n*r` words and the doubled interleaved
word have oracle prefix complexities differing by a logarithmic
precision term. The constant is uniform in the two words and precision
after the coordinate count and oracle are selected.
N. Lutz, Section 6, paired finite-prefix coding. -/
theorem interleavedPairWord_complexity_equiv
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : BitString) (r : ℕ),
        u.length = n * r → v.length = n * r →
        ((oracleComplexity A (pairCode u v) : ℝ) ≤
          (oracleComplexity A (interleavedPairWord n r u v) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
        ((oracleComplexity A (interleavedPairWord n r u v) : ℝ) ≤
          (oracleComplexity A (pairCode u v) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨cForward, hForward⟩ :=
    oracle_precision_parameter_cost A
      (pairCodeToInterleavedWord n)
      (pairCodeToInterleavedWord_computable n)
  obtain ⟨cBackward, hBackward⟩ :=
    oracle_precision_parameter_cost A
      (interleavedWordToPairCode n)
      (interleavedWordToPairCode_computable n)
  refine ⟨2 + |cForward| + |cBackward|, by positivity, ?_⟩
  intro u v r hu hv
  have hForwardAt := hForward (pairCode u v) r
  have hBackwardAt := hBackward (interleavedPairWord n r u v) r
  have hround :=
    interleavedWordToPairCode_pairCodeToInterleavedWord
      hn u v hu hv
  have hpairEval :
      pairCodeToInterleavedWord n (pairCode u v, r) =
        interleavedPairWord n r u v := by
    simp only [pairCodeToInterleavedWord,
      decodeFirst_pairCode, decodeSecond_pairCode]
  rw [hpairEval] at hround
  rw [hround] at hBackwardAt
  rw [hpairEval] at hForwardAt
  have hCoeff : (2 : ℝ) ≤ 2 + |cForward| + |cBackward| := by
    have h1 := abs_nonneg cForward
    have h2 := abs_nonneg cBackward
    linarith only [h1, h2]
  have hForwardConst :
      cForward ≤ 2 + |cForward| + |cBackward| := by
    have hself := le_abs_self cForward
    have hother := abs_nonneg cBackward
    linarith only [hself, hother]
  have hBackwardConst :
      cBackward ≤ 2 + |cForward| + |cBackward| := by
    have hself := le_abs_self cBackward
    have hother := abs_nonneg cForward
    linarith only [hself, hother]
  have hForwardError :=
    interleaved_two_log_add_le r hForwardConst hCoeff
  have hBackwardError :=
    interleaved_two_log_add_le r hBackwardConst hCoeff
  constructor
  · linarith only [hBackwardAt, hBackwardError]
  · linarith only [hForwardAt, hForwardError]

/-- Place the coordinate-count and precision metadata before the pair
code of two interleaved words.
N. Lutz, Section 6, explicit pair-prefix metadata. -/
def interleavedPairCodeWithMetadata
    (n r : ℕ) (u v : BitString) : BitString :=
  pairCode (interleavingMetadata n r) (pairCode u v)

/-- Place the same metadata before the doubled interleaved word.
N. Lutz, Section 6, explicit doubled-prefix metadata. -/
def interleavedPairWordWithMetadata
    (n r : ℕ) (u v : BitString) : BitString :=
  pairCode (interleavingMetadata n r)
    (interleavedPairWord n r u v)

/-- The metadata-bearing pair description has its exact literal
length, including both copies of the self-delimiting metadata header.
N. Lutz, Section 6, finite metadata accounting. -/
theorem interleavedPairCodeWithMetadata_length
    {n r : ℕ} {u v : BitString}
    (hu : u.length = n * r) (hv : v.length = n * r) :
    (interleavedPairCodeWithMetadata n r u v).length =
      2 * (interleavingMetadata n r).length +
        3 * (n * r) + 2 := by
  simp only [interleavedPairCodeWithMetadata,
    length_pairCode, hu, hv]
  omega

/-- The metadata-bearing doubled interleaved description has its exact
literal length.
N. Lutz, Section 6, finite metadata accounting. -/
theorem interleavedPairWordWithMetadata_length
    (n r : ℕ) (u v : BitString) :
    (interleavedPairWordWithMetadata n r u v).length =
      2 * (interleavingMetadata n r).length +
        2 * (n * r) + 1 := by
  simp only [interleavedPairWordWithMetadata,
    length_pairCode, interleavedPairWord_length]
  omega

private def pairMetadataToInterleavedWord
    (n : ℕ) (s : BitString) : BitString :=
  pairCode (decodeFirst s)
    (pairCodeToInterleavedWord n
      (decodeSecond s,
        decodeBits (decodeSecond (decodeFirst s))))

private theorem pairMetadataToInterleavedWord_computable (n : ℕ) :
    Computable (pairMetadataToInterleavedWord n) := by
  have hmeta := decodeFirst_computable
  have hpayload := decodeSecond_computable
  have hscale := decodeBits_computable.comp
    (decodeSecond_computable.comp hmeta)
  have hconverted := (pairCodeToInterleavedWord_computable n).comp
    (hpayload.pair hscale)
  have h := pairCode_computable.comp (hmeta.pair hconverted)
  exact h.of_eq (fun _ => rfl)

private def interleavedMetadataToPairCode
    (n : ℕ) (s : BitString) : BitString :=
  pairCode (decodeFirst s)
    (interleavedWordToPairCode n
      (decodeSecond s,
        decodeBits (decodeSecond (decodeFirst s))))

private theorem interleavedMetadataToPairCode_computable (n : ℕ) :
    Computable (interleavedMetadataToPairCode n) := by
  have hmeta := decodeFirst_computable
  have hpayload := decodeSecond_computable
  have hscale := decodeBits_computable.comp
    (decodeSecond_computable.comp hmeta)
  have hconverted := (interleavedWordToPairCode_computable n).comp
    (hpayload.pair hscale)
  have h := pairCode_computable.comp (hmeta.pair hconverted)
  exact h.of_eq (fun _ => rfl)

private theorem pairMetadataToInterleavedWord_eval
    (n r : ℕ) (u v : BitString) :
    pairMetadataToInterleavedWord n
      (interleavedPairCodeWithMetadata n r u v) =
      interleavedPairWordWithMetadata n r u v := by
  unfold pairMetadataToInterleavedWord
    interleavedPairCodeWithMetadata
    interleavedPairWordWithMetadata
  rw [decodeFirst_pairCode, decodeSecond_pairCode,
    interleavingMetadata_scale]
  unfold pairCodeToInterleavedWord
  rw [decodeFirst_pairCode, decodeSecond_pairCode]

private theorem interleavedMetadataToPairCode_eval
    {n r : ℕ} (hn : 0 < n) (u v : BitString)
    (hu : u.length = n * r) (hv : v.length = n * r) :
    interleavedMetadataToPairCode n
      (interleavedPairWordWithMetadata n r u v) =
      interleavedPairCodeWithMetadata n r u v := by
  unfold interleavedMetadataToPairCode
    interleavedPairWordWithMetadata
  rw [decodeFirst_pairCode, decodeSecond_pairCode,
    interleavingMetadata_scale]
  have hpairEval :
      pairCodeToInterleavedWord n (pairCode u v, r) =
        interleavedPairWord n r u v := by
    simp only [pairCodeToInterleavedWord,
      decodeFirst_pairCode, decodeSecond_pairCode]
  rw [← hpairEval]
  rw [interleavedWordToPairCode_pairCodeToInterleavedWord
    hn u v hu hv]
  simp only [interleavedPairCodeWithMetadata]

/-- Once `interleavingMetadata n r` is included literally, converting
between the pair code and the doubled interleaved word changes oracle
prefix complexity by only an additive constant. The constant precedes
both words and the precision.
N. Lutz, Section 6, metadata-charged paired-prefix coding. -/
theorem interleavedPairMetadata_complexity_equiv
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (u v : BitString) (r : ℕ),
      u.length = n * r → v.length = n * r →
      (oracleComplexity A
          (interleavedPairWordWithMetadata n r u v) ≤
        oracleComplexity A
          (interleavedPairCodeWithMetadata n r u v) + c) ∧
      (oracleComplexity A
          (interleavedPairCodeWithMetadata n r u v) ≤
        oracleComplexity A
          (interleavedPairWordWithMetadata n r u v) + c) := by
  obtain ⟨cForward, hForward⟩ :=
    oracle_output_map_le A (pairMetadataToInterleavedWord n)
      (pairMetadataToInterleavedWord_computable n)
  obtain ⟨cBackward, hBackward⟩ :=
    oracle_output_map_le A (interleavedMetadataToPairCode n)
      (interleavedMetadataToPairCode_computable n)
  refine ⟨max cForward cBackward, ?_⟩
  intro u v r hu hv
  have hForwardAt :=
    hForward (interleavedPairCodeWithMetadata n r u v) []
  rw [pairMetadataToInterleavedWord_eval] at hForwardAt
  have hForwardNat :
      oracleComplexity A
          (interleavedPairWordWithMetadata n r u v) ≤
        oracleComplexity A
          (interleavedPairCodeWithMetadata n r u v) + cForward := by
    simpa only [oracleComplexity] using hForwardAt
  have hBackwardAt :=
    hBackward (interleavedPairWordWithMetadata n r u v) []
  rw [interleavedMetadataToPairCode_eval hn u v hu hv] at hBackwardAt
  have hBackwardNat :
      oracleComplexity A
          (interleavedPairCodeWithMetadata n r u v) ≤
        oracleComplexity A
          (interleavedPairWordWithMetadata n r u v) + cBackward := by
    simpa only [oracleComplexity] using hBackwardAt
  constructor <;> omega

end Kolmogorov.PointToSet
