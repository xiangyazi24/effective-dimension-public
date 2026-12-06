/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.RankCoding
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Shortest conditional oracle programs in enumeration order

For one fixed optimal oracle prefix machine, shortest programs can be
selected by the first record of a single relative enumeration. This
selection is relatively recoverable from the condition, output, and
program length, while the selected program remains conditionally
incompressible up to a machine-dependent constant.

Reference: Lutz–Stull (2020), Lemma 3.3.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- Applying a partially computable oracle-relative transformation
to the output of a conditional program costs one uniform additive
constant, including when the transformation reads the condition.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem oracle_partial_map_le (A : Set ℕ)
    (F : BitString × BitString →. BitString)
    (hF : PartrecIn {charOracle A} F) :
    ∃ c : ℕ, ∀ s a w, w ∈ F (s, a) →
      oraclePrefixComplexityNat A w a ≤
        oraclePrefixComplexityNat A s a + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pa =>
    (U pa).bind (fun s => F (s, pa.2))
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn _ _).mp hU.1
  have htailArgs : Computable
      (fun z : (BitString × BitString) × BitString =>
        (z.2, z.1.2)) := by
    have hleft : Computable
        (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have hright : Computable
        (fun z : (BitString × BitString) × BitString => z.1.2) := by
      have hfirst : Computable
          (@Prod.fst (BitString × BitString) BitString) :=
        Computable.fst
      have hsecond : Computable
          (@Prod.snd BitString BitString) :=
        Computable.snd
      exact hsecond.comp hfirst
    exact hleft.pair hright
  have htail : PartrecIn {charOracle A}
      (fun z : (BitString × BitString) × BitString =>
        F (z.2, z.1.2)) :=
    hF.comp htailArgs.computableIn
  have hDpart : PartrecIn {charOracle A} D := by
    have h := hUpart.bind htail.to₂
    exact h
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn _ _).mpr hDpart
  have hDpre : IsPrefixMachine D := by
    intro a p hp q hq hpre
    have hp' : (U (p, a)).Dom := by
      change ((U (p, a)).bind (fun s => F (s, a))).Dom at hp
      exact hp.1
    have hq' : (U (q, a)).Dom := by
      change ((U (q, a)).bind (fun s => F (s, a))).Dom at hq
      exact hq.1
    exact hU.2.1 a hp' hq' hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDpre
  refine ⟨c, ?_⟩
  intro s a w hw
  obtain ⟨p, hp, hlen⟩ :=
    exists_program_of_KP_ne_top
      (exists_optimalOraclePrefix_finite A s a)
  have hlenNat : p.length = oraclePrefixComplexityNat A s a := by
    have hcast :
        (p.length : ENat) =
          (oraclePrefixComplexityNat A s a : ENat) := by
      calc
        (p.length : ENat) = oraclePrefixComplexity A s a := hlen
        _ = (oraclePrefixComplexityNat A s a : ENat) :=
          (oraclePrefixComplexity_coe A s a).symm
    exact_mod_cast hcast
  have hproduces : produces D p a w :=
    Part.mem_bind_iff.mpr ⟨s, hp, hw⟩
  have hbound :
      (oraclePrefixComplexityNat A w a : ENat) ≤
        ((oraclePrefixComplexityNat A s a + c : ℕ) : ENat) := by
    calc
      (oraclePrefixComplexityNat A w a : ENat) = KP U w a :=
        oraclePrefixComplexity_coe A w a
      _ ≤ KP D w a + (c : ENat) := hc w a
      _ ≤ (programLength p : ENat) + (c : ENat) :=
        add_le_add (KP_le_programLength_of_produces hproduces) le_rfl
      _ = ((oraclePrefixComplexityNat A s a + c : ℕ) : ENat) := by
        simp only [programLength, hlenNat, Nat.cast_add]
  exact ENat.natCast_le_natCast.mp hbound

/-- A record is a program of the prescribed length producing the
prescribed output from the prescribed condition. The parameter
encodes the condition, output, and length in that order.
See Lutz–Stull (2020), Lemma 3.3. -/
def shortestProgramRecord (A : Set ℕ)
    (q p : BitString) : Prop :=
  p.length = decodeBits (decodeSecond q) ∧
    produces (optimalOraclePrefix A) p
      (decodeFirst (decodeFirst q))
      (decodeSecond (decodeFirst q))

/-- The relation of shortest-program records is uniformly enumerable
relative to the fixed oracle, simultaneously in its parameter and
program. See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestProgramRecord_uniformlyREIn (A : Set ℕ) :
    UniformlyREIn A (shortestProgramRecord A) := by
  have houter : Computable
      (@Prod.fst BitString BitString) := Computable.fst
  have hprogram : Computable
      (@Prod.snd BitString BitString) := Computable.snd
  have hhead : Computable
      (fun z : BitString × BitString => decodeFirst z.1) :=
    decodeFirst_computable.comp houter
  have hcondition : Computable
      (fun z : BitString × BitString =>
        decodeFirst (decodeFirst z.1)) :=
    decodeFirst_computable.comp hhead
  have houtput : Computable
      (fun z : BitString × BitString =>
        decodeSecond (decodeFirst z.1)) :=
    decodeSecond_computable.comp hhead
  have hproduceArgs : Computable
      (fun z : BitString × BitString =>
        ((z.2, decodeFirst (decodeFirst z.1)),
          decodeSecond (decodeFirst z.1))) :=
    (hprogram.pair hcondition).pair houtput
  have hproduces : IsREIn A
      (fun z : BitString × BitString =>
        produces (optimalOraclePrefix A) z.2
          (decodeFirst (decodeFirst z.1))
          (decodeSecond (decodeFirst z.1))) :=
    (isREIn_produces_optimalOraclePrefix_condition A).comp
      hproduceArgs.computableIn
  have hlength : Computable
      (fun z : BitString × BitString => z.2.length) :=
    Computable.list_length.comp hprogram
  have hcount : Computable
      (fun z : BitString × BitString =>
        decodeBits (decodeSecond z.1)) := by
    have htail : Computable
        (fun z : BitString × BitString => decodeSecond z.1) :=
      decodeSecond_computable.comp houter
    exact decodeBits_computable.comp htail
  have hbeq : Computable
      (fun z : ℕ × ℕ => decide (z.1 = z.2)) :=
    Primrec.beq.to_comp
  have hdecide : Computable
      (fun z : BitString × BitString =>
        decide (z.2.length = decodeBits (decodeSecond z.1))) :=
    hbeq.comp (hlength.pair hcount)
  have hlengthRE : IsREIn A
      (fun z : BitString × BitString =>
        z.2.length = decodeBits (decodeSecond z.1)) :=
    isREIn_of_computable_decide hdecide
  change IsREIn A
    (fun z : BitString × BitString =>
      z.2.length = decodeBits (decodeSecond z.1) ∧
      produces (optimalOraclePrefix A) z.2
        (decodeFirst (decodeFirst z.1))
        (decodeSecond (decodeFirst z.1)))
  exact hlengthRE.and hproduces

/-- The finite parameter for a shortest conditional program
packages its input condition, output word, and minimum length.
See Lutz–Stull (2020), Lemma 3.3. -/
private noncomputable def shortestProgramParameter (A : Set ℕ)
    (w x : BitString) : BitString :=
  pairCode (pairCode w x)
    (natBits (oraclePrefixComplexityNat A x w))

private theorem shortestProgramRecord_nonempty (A : Set ℕ)
    (w x : BitString) :
    ∃ p, shortestProgramRecord A
      (shortestProgramParameter A w x) p := by
  obtain ⟨p, hp, hlen⟩ :=
    exists_program_of_KP_ne_top
      (exists_optimalOraclePrefix_finite A x w)
  have hlenNat : p.length = oraclePrefixComplexityNat A x w := by
    have hcast :
        (p.length : ENat) =
          (oraclePrefixComplexityNat A x w : ENat) := by
      calc
        (p.length : ENat) = oraclePrefixComplexity A x w := hlen
        _ = (oraclePrefixComplexityNat A x w : ENat) :=
          (oraclePrefixComplexity_coe A x w).symm
    exact_mod_cast hcast
  refine ⟨p, ?_⟩
  constructor
  · simpa only [shortestProgramParameter,
      decodeSecond_pairCode, natBits, decodeBits_natBits] using hlenNat
  · simpa only [shortestProgramParameter,
      decodeFirst_pairCode, decodeSecond_pairCode] using hp

private theorem shortestProgramRecord_first (A : Set ℕ)
    (w x : BitString) :
    ∃ p, p ∈ enumRecord A (shortestProgramRecord A)
      (shortestProgramRecord_uniformlyREIn A)
      (shortestProgramParameter A w x) 0 := by
  obtain ⟨p, hp⟩ := shortestProgramRecord_nonempty A w x
  obtain ⟨j, hj⟩ :=
    (enumRecord_range A (shortestProgramRecord A)
      (shortestProgramRecord_uniformlyREIn A)
      (shortestProgramParameter A w x) p).mp hp
  exact enumRecord_initial_segment A (shortestProgramRecord A)
    (shortestProgramRecord_uniformlyREIn A)
    (shortestProgramParameter A w x) (Nat.zero_le j) ⟨p, hj⟩

/-- The first emitted minimum-length conditional program in a single
fixed relative enumeration. The decoder position is zero, not an
undecidable lexicographic minimum among halting programs.
See Lutz–Stull (2020), Lemma 3.3. -/
noncomputable def shortestConditionalProgram (A : Set ℕ)
    (w x : BitString) : BitString :=
  Classical.choose (shortestProgramRecord_first A w x)

private theorem shortestConditionalProgram_first (A : Set ℕ)
    (w x : BitString) :
    shortestConditionalProgram A w x ∈
      enumRecord A (shortestProgramRecord A)
        (shortestProgramRecord_uniformlyREIn A)
        (shortestProgramParameter A w x) 0 := by
  unfold shortestConditionalProgram
  exact Classical.choose_spec (shortestProgramRecord_first A w x)

private theorem shortestConditionalProgram_record (A : Set ℕ)
    (w x : BitString) :
    shortestProgramRecord A (shortestProgramParameter A w x)
      (shortestConditionalProgram A w x) :=
  enumRecord_sound A (shortestProgramRecord A)
    (shortestProgramRecord_uniformlyREIn A)
    (shortestProgramParameter A w x) 0
    (shortestConditionalProgram A w x)
    (shortestConditionalProgram_first A w x)

/-- The time-first shortest conditional program produces its prescribed
output from the original condition, using the fixed optimal oracle
machine. See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_produces (A : Set ℕ)
    (w x : BitString) :
    produces (optimalOraclePrefix A)
      (shortestConditionalProgram A w x) w x := by
  have h := (shortestConditionalProgram_record A w x).2
  simpa only [shortestProgramParameter,
    decodeFirst_pairCode, decodeSecond_pairCode] using h

/-- The time-first conditional program has exactly the minimum
conditional prefix complexity as its length.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_length (A : Set ℕ)
    (w x : BitString) :
    (shortestConditionalProgram A w x).length =
      oraclePrefixComplexityNat A x w := by
  have h := (shortestConditionalProgram_record A w x).1
  simpa only [shortestProgramParameter,
    decodeSecond_pairCode, natBits, decodeBits_natBits] using h

/-- The shortest conditional program is computable from the input
condition, output, and its minimum length by a single partial
oracle-relative decoder. Its additive complexity constant is
independent of these three strings and the outer condition.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_recoverable (A : Set ℕ) :
    ∃ c : ℕ, ∀ w x z : BitString,
      oraclePrefixComplexityNat A (shortestConditionalProgram A w x) z ≤
        oraclePrefixComplexityNat A
          (pairCode (pairCode w x)
            (natBits (oraclePrefixComplexityNat A x w))) z + c := by
  let F : BitString × BitString →. BitString :=
    fun sa => enumRecord A (shortestProgramRecord A)
      (shortestProgramRecord_uniformlyREIn A) sa.1 0
  have hargs : Computable
      (fun sa : BitString × BitString => (sa.1, (0 : ℕ))) :=
    (Computable.fst :
      Computable (@Prod.fst BitString BitString)).pair
        (Computable.const 0)
  have hrec : PartrecIn {charOracle A}
      (fun q : BitString × ℕ =>
        enumRecord A (shortestProgramRecord A)
          (shortestProgramRecord_uniformlyREIn A) q.1 q.2) :=
    enumRecord_partrecIn A (shortestProgramRecord A)
      (shortestProgramRecord_uniformlyREIn A)
  have hF : PartrecIn {charOracle A} F := by
    have h := hrec.comp hargs.computableIn
    exact h
  obtain ⟨c, hc⟩ := oracle_partial_map_le A F hF
  refine ⟨c, ?_⟩
  intro w x z
  have hmem :
      shortestConditionalProgram A w x ∈
        F (shortestProgramParameter A w x, z) :=
    shortestConditionalProgram_first A w x
  have hbound := hc (shortestProgramParameter A w x) z
    (shortestConditionalProgram A w x) hmem
  simpa only [shortestProgramParameter] using hbound

/-- A selected shortest program is incompressible relative to its
original condition up to one fixed additive constant: any shorter
description of the program could be run to produce its output.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_incompressible (A : Set ℕ) :
    ∃ c : ℕ, ∀ w x : BitString,
      oraclePrefixComplexityNat A x w ≤
        oraclePrefixComplexityNat A
          (shortestConditionalProgram A w x) w + c := by
  have hU : PartrecIn {charOracle A} (optimalOraclePrefix A) :=
    (isDecompressorIn_iff_partrecIn _ _).mp
      (exists_optimalOraclePrefix_spec A).1
  obtain ⟨c, hc⟩ :=
    oracle_partial_map_le A (optimalOraclePrefix A) hU
  refine ⟨c, ?_⟩
  intro w x
  exact hc (shortestConditionalProgram A w x) w x
    (shortestConditionalProgram_produces A w x)

end Kolmogorov.PointToSet
