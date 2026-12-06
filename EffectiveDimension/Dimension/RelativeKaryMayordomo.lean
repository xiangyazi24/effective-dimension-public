/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.KaryPrefix
import EffectiveDimension.Dimension.MayordomoTheorem
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.Entropy.Codes.Alphabet
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

/-!
# Relative constructive dimension of k-ary sequences

The alphabet is Fin k, with k at least two in the gale and
dimension interfaces. Constructive dimension is defined through
relative lower-semicomputable supergales independently of complexity.
Prefix complexity is measured in binary bits, while a k-ary
uniform cylinder carries information length times log₂ k.

References: Mayordomo (2002); Lutz and Mayordomo (2008),
Section 3; Athreya, Hitchcock, Lutz and Mayordomo (2007).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Topology BigOperators

/-- Infinite k-ary sequences.
See Lutz and Mayordomo (2008), Section 3. -/
abbrev KarySequence (k : ℕ) := ℕ → Fin k

/-- The next prefix is obtained by appending the next letter.
See Mayordomo (2002), prefix complexity. -/
theorem kAryPrefix_succ {k : ℕ}
    (T : KarySequence k) (m : ℕ) :
    kAryPrefix T (m + 1) = kAryPrefix T m ++ [T m] := by
  simp [kAryPrefix, List.range_succ, List.map_append]

/-- The library's fixed-width binary encoding has a uniform
block width, which need not equal log₂ k.
See Lutz and Mayordomo (2008), Section 3. -/
theorem kAryWordBits_length (k : ℕ) (w : List (Fin k)) :
    (wordBits (Fin k) w).length =
      w.length * alphabetWidth (Fin k) :=
  length_wordBits w

/-- Fixed-width word encoding is injective.
See Lutz and Mayordomo (2008), Section 3. -/
theorem kAryWordBits_injective (k : ℕ) :
    Function.Injective (wordBits (Fin k)) :=
  wordBits_injective

/-- Encoding a sequence prefix gives its block-code length,
not its Shannon information length.
See Lutz and Mayordomo (2008), Section 3. -/
theorem kAryPrefix_wordBits_length {k : ℕ}
    (T : KarySequence k) (m : ℕ) :
    (wordBits (Fin k) (kAryPrefix T m)).length =
      m * alphabetWidth (Fin k) := by
  rw [kAryWordBits_length, kAryPrefix_length]

/-- The multiplicative capital factor in a k-ary
rational-exponent supergale.
See Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryGaleFactor (k : ℕ) (s : ℚ) : ℝ≥0∞ :=
  ENNReal.ofReal ((k : ℝ) ^ (s : ℝ))

/-- A finite-root k-ary rational-exponent supergale.
The alphabet size is explicitly at least two.
See Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
def KaryIsSupergale (k : ℕ) (_hk : 2 ≤ k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) : Prop :=
  0 ≤ s ∧ d [] < ⊤ ∧
    ∀ w : List (Fin k),
      (∑ a : Fin k, d (w ++ [a])) ≤
        kAryGaleFactor k s * d w

/-- An exact k-ary gale satisfies equality in the children equation.
See Lutz and Mayordomo (2008), Section 3. -/
def KaryIsGale (k : ℕ) (hk : 2 ≤ k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) : Prop :=
  KaryIsSupergale k hk s d ∧
    ∀ w : List (Fin k),
      (∑ a : Fin k, d (w ++ [a])) =
        kAryGaleFactor k s * d w

/-- Exact k-ary gales satisfy the supergale inequality.
See Lutz and Mayordomo (2008), Section 3. -/
theorem KaryIsGale.isSupergale
    {k : ℕ} {hk : 2 ≤ k} {s : ℚ}
    {d : List (Fin k) → ℝ≥0∞}
    (h : KaryIsGale k hk s d) :
    KaryIsSupergale k hk s d :=
  h.1

/-- Constructive relative capital is finite at every word
and has an A-enumerable strict rational lower cut.
See Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
def KaryConstructiveIn (k : ℕ) (A : Set ℕ)
    (d : List (Fin k) → ℝ≥0∞) : Prop :=
  (∀ w : List (Fin k), d w ≠ ⊤) ∧
    IsLowerSemicomputableIn A
      (fun w : List (Fin k) => (d w).toReal)

/-- Ordinary unbounded-capital success along arbitrarily late prefixes.
See Mayordomo (2002), constructive dimension. -/
def KarySucceeds {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) (T : KarySequence k) : Prop :=
  ∀ B N : ℕ, ∃ m : ℕ, N ≤ m ∧
    (B : ℝ≥0∞) ≤ d (kAryPrefix T m)

/-- Strong success along every sufficiently late prefix.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4. -/
def KaryStronglySucceeds {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) (T : KarySequence k) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (B : ℝ≥0∞) ≤ d (kAryPrefix T m)

/-- Strong success implies ordinary success.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4. -/
theorem KaryStronglySucceeds.succeeds
    {k : ℕ} {d : List (Fin k) → ℝ≥0∞}
    {T : KarySequence k}
    (h : KaryStronglySucceeds d T) : KarySucceeds d T := by
  intro B N
  obtain ⟨M, hM⟩ := h B
  refine ⟨max N M, le_max_left N M, ?_⟩
  exact hM _ (le_max_right N M)

/-- Increasing capital preserves ordinary success.
See Mayordomo (2002), success sets. -/
theorem KarySucceeds.mono
    {k : ℕ} {d e : List (Fin k) → ℝ≥0∞}
    {T : KarySequence k}
    (hde : ∀ w, d w ≤ e w)
    (h : KarySucceeds d T) : KarySucceeds e T := by
  intro B N
  obtain ⟨m, hm, hB⟩ := h B N
  exact ⟨m, hm, hB.trans (hde _)⟩

/-- Increasing capital preserves strong success.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4. -/
theorem KaryStronglySucceeds.mono
    {k : ℕ} {d e : List (Fin k) → ℝ≥0∞}
    {T : KarySequence k}
    (hde : ∀ w, d w ≤ e w)
    (h : KaryStronglySucceeds d T) :
    KaryStronglySucceeds e T := by
  intro B
  obtain ⟨N, hN⟩ := h B
  exact ⟨N, fun m hm => (hN m hm).trans (hde _)⟩

/-- The ordinary success set of a k-ary capital.
See Mayordomo (2002), success sets. -/
def kArySuccessSet {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) : Set (KarySequence k) :=
  {T | KarySucceeds d T}

/-- The strong success set of a k-ary capital.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4. -/
def kAryStrongSuccessSet {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) : Set (KarySequence k) :=
  {T | KaryStronglySucceeds d T}

/-- Strong success sets are subsets of ordinary success sets.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4. -/
theorem kAryStrongSuccessSet_subset {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) :
    kAryStrongSuccessSet d ⊆ kArySuccessSet d := by
  intro T hT
  exact KaryStronglySucceeds.succeeds hT

/-- Constructive dimension is independently defined as the
infimum of nonnegative rational exponents of A-constructive
k-ary supergales succeeding on a sequence.
See Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryConstructiveDimension
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  ⨅ s : ℚ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : List (Fin k) → ℝ≥0∞,
      KaryIsSupergale k hk s d ∧ KaryConstructiveIn k A d ∧
        KarySucceeds d T),
      ENNReal.ofReal (s : ℝ)

/-- Constructive strong dimension uses the separate
eventual-success predicate.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4;
Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryConstructiveStrongDimension
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  ⨅ s : ℚ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : List (Fin k) → ℝ≥0∞,
      KaryIsSupergale k hk s d ∧ KaryConstructiveIn k A d ∧
        KaryStronglySucceeds d T),
      ENNReal.ofReal (s : ℝ)

/-- A successful constructive supergale bounds
constructive dimension from above.
See Mayordomo (2002), success-set characterization. -/
theorem kAryConstructiveDimension_le_of_witness
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hs : 0 ≤ s) (hd : KaryIsSupergale k hk s d)
    (hc : KaryConstructiveIn k A d)
    (hSuc : KarySucceeds d T) :
    kAryConstructiveDimension k hk A T ≤
      ENNReal.ofReal (s : ℝ) := by
  unfold kAryConstructiveDimension
  exact iInf_le_of_le s
    (iInf_le_of_le hs (iInf_le _ ⟨d, hd, hc, hSuc⟩))

/-- A strongly successful constructive supergale bounds
constructive strong dimension from above.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Section 4. -/
theorem kAryConstructiveStrongDimension_le_of_witness
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hs : 0 ≤ s) (hd : KaryIsSupergale k hk s d)
    (hc : KaryConstructiveIn k A d)
    (hSuc : KaryStronglySucceeds d T) :
    kAryConstructiveStrongDimension k hk A T ≤
      ENNReal.ofReal (s : ℝ) := by
  unfold kAryConstructiveStrongDimension
  exact iInf_le_of_le s
    (iInf_le_of_le hs (iInf_le _ ⟨d, hd, hc, hSuc⟩))

/-- Ordinary constructive dimension does not exceed
constructive strong dimension.
See Mayordomo (2002) and Athreya, Hitchcock, Lutz
and Mayordomo (2007), Section 4. -/
theorem kAryConstructiveDimension_le_strong
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    kAryConstructiveDimension k hk A T ≤
      kAryConstructiveStrongDimension k hk A T := by
  unfold kAryConstructiveDimension kAryConstructiveStrongDimension
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hStrong => ?_
  obtain ⟨d, hd, hc, hSuc⟩ := hStrong
  exact iInf_le_of_le s
    (iInf_le_of_le hs
      (iInf_le _ ⟨d, hd, hc, hSuc.succeeds⟩))

/-- Prefix-free oracle complexity of a k-ary word in binary bits.
See Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryWordComplexity
    (k : ℕ) (A : Set ℕ) (w : List (Fin k)) : ℕ :=
  oracleComplexity A (wordBits (Fin k) w)

/-- The length-m k-ary information rate, normalized by
m times log₂ k rather than by the binary block-code width.
The value at m=0 does not affect an atTop limit.
See Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryComplexityRate
    (k : ℕ) (_hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (m : ℕ) : ℝ≥0∞ :=
  (kAryWordComplexity k A (kAryPrefix T m) : ℝ≥0∞) /
    ENNReal.ofReal ((m : ℝ) * Real.logb 2 (k : ℝ))

/-- Lower asymptotic oracle prefix-complexity rate.
See Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryLowerComplexityRate
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  Filter.liminf (kAryComplexityRate k hk A T) Filter.atTop

/-- Upper asymptotic oracle prefix-complexity rate.
See Athreya, Hitchcock, Lutz and Mayordomo (2007);
Lutz and Mayordomo (2008), Section 3. -/
noncomputable def kAryUpperComplexityRate
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  Filter.limsup (kAryComplexityRate k hk A T) Filter.atTop

end Kolmogorov.PointToSet
