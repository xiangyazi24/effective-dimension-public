/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.InterleavedGridCodes
import EffectiveDimension.Products.IncompressibleBlocks
import EffectiveDimension.Products.RelativePointOracle
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Spectrum.BinaryPrefixTransfer
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complexity of interleaved binary words

Interleaved coordinate prefixes are compared with rational Euclidean
coarse-grid codes and with dyadic precision complexity. The comparison
is uniform in the represented point, finite word and precision after the
coordinate count and oracle have been selected. The module also proves
that the selected point oracle gives logarithmic descriptions of its
interleaved prefixes and supplies the conditional simulation estimate
used in the block construction.

Canonical coordinate expansions are used only to identify the chosen
finite words with the signed dyadic grid. A separate theorem assumes
that identity directly, isolating the dyadic-boundary issue.

Neil Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology ENNReal Computability

private theorem interleaved_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem interleaved_log_succ_le_add_two (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  linarith

/-- Absorb a bounded additive error and the shift of a logarithm argument into a
single logarithmic overhead: for `c ≤ C` and `2 ≤ C`,
`2 log₂(r+1) + c ≤ C log₂(r+2) + C`. N. Lutz, Section 6.1. -/
theorem interleaved_two_log_add_le
    (r : ℕ) {c C : ℝ} (hc : c ≤ C) (hC : 2 ≤ C) :
    2 * Real.logb 2 ((r : ℝ) + 1) + c ≤
      C * Real.logb 2 ((r : ℝ) + 2) + C := by
  have hmono := interleaved_log_succ_le_add_two r
  have hnonneg := interleaved_log_nonneg r
  have hfirst :
      2 * Real.logb 2 ((r : ℝ) + 1) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hmono (by norm_num)
  have hsecond :
      2 * Real.logb 2 ((r : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hC hnonneg
  linarith only [hfirst, hsecond, hc]

/-- Conditional oracle prefix complexity is monotone, up to one
additive constant, under a Turing reduction of characteristic oracles.
The same constant applies to every output and every finite condition.
N. Lutz, Section 6.1, conditional oracle simulation. -/
theorem oraclePrefixComplexityNat_mono_turing
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat B x y ≤
        oraclePrefixComplexityNat A x y + c := by
  have hA := exists_optimalOraclePrefix_spec A
  have hB := exists_optimalOraclePrefix_spec B
  have hDecompressor :
      IsDecompressorIn (charOracle B) (optimalOraclePrefix A) := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hA.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hAB
  obtain ⟨c, hc⟩ :=
    hB.2.2 (optimalOraclePrefix A) hDecompressor hA.2.1
  refine ⟨c, ?_⟩
  intro x y
  have hCast :
      (oraclePrefixComplexityNat B x y : ENat) ≤
        (oraclePrefixComplexityNat A x y : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe B x y,
      oraclePrefixComplexity_coe A x y]
    exact hc x y
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hCast)

private theorem precisionComplexityNat_mono_turing_dyadic
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (A B : Set ℕ)
    (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ (x : X) (r : ℕ),
      precisionComplexityNat P B x (dyadicRadius r) ≤
        precisionComplexityNat P A x (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  refine ⟨c, ?_⟩
  intro x r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained P A x (dyadicRadius r)
      (dyadicRadius_pos r)
  have hcenter :
      precisionComplexity P B x (dyadicRadius r) ≤
        (oracleNatComplexity B i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hcenterNat :
      precisionComplexityNat P B x (dyadicRadius r) ≤
        oracleNatComplexity B i := by
    unfold precisionComplexityNat
    exact
      (ENat.toNat_le_toNat hcenter (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)
  have horacle :
      oracleNatComplexity B i ≤ oracleNatComplexity A i + c := by
    simpa only [oracleNatComplexity] using hc (natBits i)
  have hprecision :
      precisionComplexityNat P A x (dyadicRadius r) =
        oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  calc
    precisionComplexityNat P B x (dyadicRadius r) ≤
        oracleNatComplexity B i := hcenterNat
    _ ≤ oracleNatComplexity A i + c := horacle
    _ = precisionComplexityNat P A x (dyadicRadius r) + c := by
      rw [hprecision]

/-- For each selected oracle and positive coordinate count, an
interleaved word of length `n*r` and its rational-vector code have
empty-context prefix complexities differing by at most a logarithmic
precision term. The constant is uniform in the word and precision.
N. Lutz, Section 6, finite binary/grid coding. -/
theorem interleavedWord_gridCode_complexity_equiv
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : BitString) (r : ℕ), w.length = n * r →
        ((oracleComplexity A w : ℝ) ≤
          (oracleComplexity A
            (interleavedPrefixToGridCode n w r) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
        ((oracleComplexity A
            (interleavedPrefixToGridCode n w r) : ℝ) ≤
          (oracleComplexity A w : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨cForward, hForward⟩ :=
    oracle_precision_parameter_cost A
      (fun z : BitString × ℕ =>
        interleavedPrefixToGridCode n z.1 z.2)
      (interleavedPrefixToGridCode_computable n)
  obtain ⟨cBackward, hBackward⟩ :=
    oracle_precision_parameter_cost A
      (gridCodeToInterleavedPrefix n hn)
      (gridCodeToInterleavedPrefix_computable n hn)
  refine ⟨2 + |cForward| + |cBackward|, by positivity, ?_⟩
  intro w r hw
  have hForwardAt := hForward w r
  have hBackwardAt :=
    hBackward (interleavedPrefixToGridCode n w r) r
  rw [gridCodeToInterleavedPrefix_prefixToGrid hn w hw] at hBackwardAt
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

/-- If an interleaved word is exactly the signed coarse-grid word of
a Euclidean point, its prefix complexity and the point's dyadic
precision complexity differ by a logarithmic term. The constant is
selected after `n` and `A`, and before the point, word and precision.
N. Lutz, Section 6, finite prefix versus ball complexity. -/
theorem interleavedWord_precisionComplexity_equiv_of_grid
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : EuclideanSpace ℝ (Fin n))
        (w : BitString) (r : ℕ),
        w.length = n * r →
        interleavedPrefixToGridCode n w r =
          rationalEuclideanVectorCode n (realDyadicGrid z r) →
        ((oracleComplexity A w : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius r) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
        ((precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius r) : ℝ) ≤
          (oracleComplexity A w : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨Cword, hCword, hWord⟩ :=
    interleavedWord_gridCode_complexity_equiv n hn A
  obtain ⟨cPoint, hPoint⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A n
  refine ⟨Cword + 4 + |cPoint|, by positivity, ?_⟩
  intro z w r hw hgrid
  have hWordAt := hWord w r hw
  have hPointAt := hPoint z r
  rw [← hgrid] at hPointAt
  have hCoeff :
      Cword + 4 ≤ Cword + 4 + |cPoint| := by
    have h1 := abs_nonneg cPoint
    linarith only [h1]
  have hConst :
      Cword + cPoint ≤ Cword + 4 + |cPoint| := by
    have hself := le_abs_self cPoint
    linarith only [hself]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff (interleaved_log_nonneg r)
  have hWordLeft := hWordAt.1
  have hWordRight := hWordAt.2
  have hPointLeft := hPointAt.1
  have hPointRight := hPointAt.2
  constructor
  · linarith only [hWordLeft, hPointRight, hScaled, hConst]
  · linarith only [hPointLeft, hWordRight, hScaled, hConst]

/-- Coordinatewise canonical streams produce interleaved words whose
prefix complexity agrees, up to logarithmic precision cost, with the
precision complexity of their Euclidean realization. The comparison
constant is uniform in the coherent family and precision after `n` and
`A` are selected.
N. Lutz, Section 6, equations comparing finite words and points. -/
theorem coherentInterleavedWord_precisionComplexity_equiv
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : CoherentInterleavedWords n),
        (∀ c : Fin n,
          HasCanonicalBinaryExpansion
            (coherentCoordinateWord hn W c)) →
        ∀ r : ℕ,
          ((oracleComplexity A (W.word r) : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation n) A
              (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) +
              C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
          ((precisionComplexityNat (euclideanPresentation n) A
              (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) ≤
            (oracleComplexity A (W.word r) : ℝ) +
              C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨C, hC, hCompare⟩ :=
    interleavedWord_precisionComplexity_equiv_of_grid n hn A
  refine ⟨C, hC, ?_⟩
  intro W hcanonical r
  exact hCompare (coherentInterleavedPoint hn W) (W.word r) r
    (W.word_length r)
    (interleavedPrefixToGridCode_eq_realGrid
      hn W hcanonical r)

/-- The integer-part datum for a point in the unit cube is represented
by one zero bit per coordinate.
N. Lutz, Section 6, bounded integer-part accounting. -/
def unitCubeIntegerPartCode (n : ℕ) : BitString :=
  List.replicate n false

/-- The unit-cube integer-part code has one bit per coordinate.
N. Lutz, Section 6, bounded integer-part accounting. -/
@[simp] theorem unitCubeIntegerPartCode_length (n : ℕ) :
    (unitCubeIntegerPartCode n).length = n := by
  simp [unitCubeIntegerPartCode]

/-- Attach the bounded integer-part datum to an interleaved fractional
word by the standard self-delimiting pair code.
N. Lutz, Section 6, integer and fractional coding. -/
def unitCubeFractionalWordCode (n : ℕ) (w : BitString) : BitString :=
  pairCode (unitCubeIntegerPartCode n) w

private theorem unitCubeFractionalWordCode_computable (n : ℕ) :
    Computable (unitCubeFractionalWordCode n) := by
  have h := pairCode_computable.comp
    ((Computable.const (unitCubeIntegerPartCode n)).pair Computable.id)
  exact h.of_eq (fun _ => rfl)

/-- Attaching or deleting the bounded unit-cube integer datum changes
empty-context oracle prefix complexity by at most one additive constant.
The constant is uniform in the fractional word.
N. Lutz, Section 6, bounded integer-part cost. -/
theorem unitCubeFractionalWordCode_complexity_equiv
    (n : ℕ) (A : Set ℕ) :
    ∃ c : ℕ, ∀ w : BitString,
      (oracleComplexity A (unitCubeFractionalWordCode n w) ≤
        oracleComplexity A w + c) ∧
      (oracleComplexity A w ≤
        oracleComplexity A (unitCubeFractionalWordCode n w) + c) := by
  obtain ⟨cAttach, hAttach⟩ :=
    oracle_output_map_le A (unitCubeFractionalWordCode n)
      (unitCubeFractionalWordCode_computable n)
  obtain ⟨cDelete, hDelete⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  refine ⟨max cAttach cDelete, ?_⟩
  intro w
  have hAttachAt :
      oracleComplexity A (unitCubeFractionalWordCode n w) ≤
        oracleComplexity A w + cAttach := by
    simpa only [oracleComplexity] using hAttach w []
  have hDeleteAt :
      oracleComplexity A w ≤
        oracleComplexity A (unitCubeFractionalWordCode n w) + cDelete := by
    have h := hDelete (unitCubeFractionalWordCode n w) []
    simpa only [oracleComplexity, unitCubeFractionalWordCode,
      decodeSecond_pairCode] using h
  constructor <;> omega

/-- The point-versus-word comparison remains logarithmic after the
bounded integer-part datum is attached explicitly. The constant is
uniform in the coherent family and precision after `n` and `A` are
selected.
N. Lutz, Section 6, integer and fractional descriptions. -/
theorem coherentInterleavedWord_integerComplexity_equiv
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : CoherentInterleavedWords n),
        (∀ c : Fin n,
          HasCanonicalBinaryExpansion
            (coherentCoordinateWord hn W c)) →
        ∀ r : ℕ,
          ((oracleComplexity A
              (unitCubeFractionalWordCode n (W.word r)) : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation n) A
              (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) +
              C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
          ((precisionComplexityNat (euclideanPresentation n) A
              (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) ≤
            (oracleComplexity A
              (unitCubeFractionalWordCode n (W.word r)) : ℝ) +
              C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨cInteger, hInteger⟩ :=
    unitCubeFractionalWordCode_complexity_equiv n A
  obtain ⟨Cword, hCword, hWord⟩ :=
    coherentInterleavedWord_precisionComplexity_equiv n hn A
  refine ⟨Cword + (cInteger : ℝ),
    add_nonneg hCword (Nat.cast_nonneg _), ?_⟩
  intro W hcanonical r
  have hIntegerAt := hInteger (W.word r)
  have hAttach :
      (oracleComplexity A
        (unitCubeFractionalWordCode n (W.word r)) : ℝ) ≤
      (oracleComplexity A (W.word r) : ℝ) + (cInteger : ℝ) := by
    exact_mod_cast hIntegerAt.1
  have hDelete :
      (oracleComplexity A (W.word r) : ℝ) ≤
      (oracleComplexity A
        (unitCubeFractionalWordCode n (W.word r)) : ℝ) +
        (cInteger : ℝ) := by
    exact_mod_cast hIntegerAt.2
  have hWordAt := hWord W hcanonical r
  have hCoeff : Cword ≤ Cword + (cInteger : ℝ) := by
    have h1 : (0 : ℝ) ≤ (cInteger : ℝ) := Nat.cast_nonneg _
    linarith only [h1]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff (interleaved_log_nonneg r)
  constructor
  · linarith only [hAttach, hWordAt.1, hScaled]
  · linarith only [hDelete, hWordAt.2, hScaled]

/-- Relative to the join of a base oracle and the selected point's
canonical point oracle, every canonical interleaved prefix has a
logarithmic empty-context description. The constant is chosen after
the point and before every precision.
N. Lutz, Section 6.1, short descriptions of the selected point. -/
theorem joinedOracle_interleavedWord_log
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (W : CoherentInterleavedWords n)
    (hcanonical :
      ∀ c : Fin n,
        HasCanonicalBinaryExpansion
          (coherentCoordinateWord hn W c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (oracleComplexity
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        (W.word r) : ℝ) ≤
      C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cword, hCword, hWord⟩ :=
    coherentInterleavedWord_precisionComplexity_equiv n hn
      (oracleJoin A
        (euclideanPointOracle n (coherentInterleavedPoint hn W)))
  obtain ⟨cJoin, hJoin⟩ :=
    precisionComplexityNat_mono_turing_dyadic
      (euclideanPresentation n)
      (euclideanPointOracle n (coherentInterleavedPoint hn W))
      (oracleJoin A
        (euclideanPointOracle n (coherentInterleavedPoint hn W)))
      (euclideanPointOracle_join_point A n
        (coherentInterleavedPoint hn W))
  obtain ⟨cPoint, hPoint⟩ :=
    euclideanPointOracle_precision_log n
      (coherentInterleavedPoint hn W)
  refine ⟨Cword + 2 + |cPoint| + (cJoin : ℝ), by positivity, ?_⟩
  intro r
  have hWordAt := hWord W hcanonical r
  have hJoinAt :
      (precisionComplexityNat (euclideanPresentation n)
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n)
        (euclideanPointOracle n (coherentInterleavedPoint hn W))
        (coherentInterleavedPoint hn W) (dyadicRadius r) : ℝ) +
        (cJoin : ℝ) := by
    exact_mod_cast hJoin (coherentInterleavedPoint hn W) r
  have hPointAt := hPoint r
  have hPointLog :
      2 * Real.logb 2 ((r : ℝ) + 1) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left
      (interleaved_log_succ_le_add_two r) (by norm_num)
  have hCoeff :
      Cword + 2 ≤ Cword + 2 + |cPoint| + (cJoin : ℝ) := by
    have h1 := abs_nonneg cPoint
    have h2 : (0 : ℝ) ≤ (cJoin : ℝ) := Nat.cast_nonneg _
    linarith only [h1, h2]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff (interleaved_log_nonneg r)
  have hConst :
      Cword + cPoint + (cJoin : ℝ) ≤
        Cword + 2 + |cPoint| + (cJoin : ℝ) := by
    have hself := le_abs_self cPoint
    linarith only [hself]
  linarith only [hWordAt.1, hJoinAt, hPointAt,
    hPointLog, hScaled, hConst]

private def interleavedSwapCondition (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem interleavedSwapCondition_computable :
    Computable interleavedSwapCondition := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h.of_eq (fun _ => rfl)

@[simp] private theorem interleavedSwapCondition_pair
    (u v : BitString) :
    interleavedSwapCondition (pairCode u v) = pairCode v u := by
  simp [interleavedSwapCondition,
    decodeFirst_pairCode, decodeSecond_pairCode]

/-- Let `B` be the join of the base oracle with the selected point
oracle. A finite condition containing the selected point prefix can be
simulated from `B`: for every output word and remaining condition, the
cost is its `A`-conditional complexity plus logarithmic precision cost.
The constant precedes the precision, output and condition words.
N. Lutz, Section 6.1, conditional block simulation. -/
theorem joinedOracle_conditional_interleavedSimulation
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (W : CoherentInterleavedWords n)
    (hcanonical :
      ∀ c : Fin n,
        HasCanonicalBinaryExpansion
          (coherentCoordinateWord hn W c)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) (v Y : BitString),
        (oraclePrefixComplexityNat
          (oracleJoin A
            (euclideanPointOracle n (coherentInterleavedPoint hn W)))
          v Y : ℝ) ≤
        (oraclePrefixComplexityNat A v
          (pairCode (W.word r) Y) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cshort, hCshort, hShort⟩ :=
    joinedOracle_interleavedWord_log n hn A W hcanonical
  obtain ⟨cRemove, hRemove⟩ :=
    oracle_conditional_remove_short_info
      (oracleJoin A
        (euclideanPointOracle n (coherentInterleavedPoint hn W)))
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le
      (oracleJoin A
        (euclideanPointOracle n (coherentInterleavedPoint hn W)))
      interleavedSwapCondition interleavedSwapCondition_computable
  obtain ⟨cMono, hMono⟩ :=
    oraclePrefixComplexityNat_mono_turing A
      (oracleJoin A
        (euclideanPointOracle n (coherentInterleavedPoint hn W)))
      (oracle_joins A
        (euclideanPointOracle n (coherentInterleavedPoint hn W)))
  refine ⟨Cshort + (cRemove : ℝ) + (cSwap : ℝ) + (cMono : ℝ),
    by positivity, ?_⟩
  intro r v Y
  have hRemoveNat := hRemove v Y (W.word r)
  have hSwapNat :
      oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v (pairCode Y (W.word r)) ≤
      oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v (pairCode (W.word r) Y) + cSwap := by
    simpa only [interleavedSwapCondition_pair] using
      hSwap v (pairCode Y (W.word r))
  have hMonoNat := hMono v (pairCode (W.word r) Y)
  have hRemoveReal :
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v Y : ℝ) ≤
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v (pairCode Y (W.word r)) : ℝ) +
      (oracleComplexity
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        (W.word r) : ℝ) + (cRemove : ℝ) := by
    exact_mod_cast hRemoveNat
  have hSwapReal :
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v (pairCode Y (W.word r)) : ℝ) ≤
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v (pairCode (W.word r) Y) : ℝ) + (cSwap : ℝ) := by
    exact_mod_cast hSwapNat
  have hMonoReal :
      (oraclePrefixComplexityNat
        (oracleJoin A
          (euclideanPointOracle n (coherentInterleavedPoint hn W)))
        v (pairCode (W.word r) Y) : ℝ) ≤
      (oraclePrefixComplexityNat A v
        (pairCode (W.word r) Y) : ℝ) + (cMono : ℝ) := by
    exact_mod_cast hMonoNat
  have hShortAt := hShort r
  have hCoeff :
      Cshort ≤
        Cshort + (cRemove : ℝ) + (cSwap : ℝ) + (cMono : ℝ) := by
    have h1 : (0 : ℝ) ≤ (cRemove : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (cSwap : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (cMono : ℝ) := Nat.cast_nonneg _
    linarith only [h1, h2, h3]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff (interleaved_log_nonneg r)
  linarith only [hRemoveReal, hSwapReal, hMonoReal,
    hShortAt, hScaled]

end Kolmogorov.PointToSet
