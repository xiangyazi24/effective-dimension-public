/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.Oracle.Universal.Optimal
import KolmogorovMathlib.Foundation.NatEncoding

/-!
# Literal descriptions: complexity is at most length plus a logarithm

A self-delimiting length header followed by the bits of a string is a prefix description of that
string. Relative to any oracle `A`, the complexity of a string is at most its length plus
`2 log₂ (length + 1)` plus a constant (`oracleComplexity_le_length_add_log`), also when the
condition is arbitrary (`oraclePrefixComplexityNat_le_length_add_log`). For a computable
assembly of a fixed number of literal fields into one string, the complexity of the assembled
string is at most the total length of the fields plus a logarithmic term in the total length
(`oracleComplexity_framed_le_length_add_log`).

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, coding estimates of Section 4.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- A self-delimiting length header followed by exactly that many literal bits
defines a partial prefix decoder, as used in the coding estimates of
Lutz–Lutz (2018). -/
private def lengthLiteralDecoder : Map := fun pr =>
  if pr.1 = pairCode (decodeFirst pr.1) (decodeSecond pr.1) ∧
      (decodeSecond pr.1).length = decodeBits (decodeFirst pr.1)
  then Part.some (decodeSecond pr.1) else Part.none

/-- A valid length header followed by its literal payload produces that payload. -/
private lemma lengthLiteralDecoder_produces (m : ℕ) (w y : BitString)
    (h : w.length = m) :
    produces lengthLiteralDecoder (pairCode (natBits m) w) y w := by
  change _ ∈ (if _ then _ else _)
  have h1 : (pairCode (natBits m) w, y).1 = pairCode (natBits m) w := rfl
  have h2 : decodeBits (natBits m) = m := by
    simpa only [natBits] using decodeBits_natBits m
  rw [h1, decodeFirst_pairCode, decodeSecond_pairCode, h2, h]
  simp only [and_self, ↓reduceIte]
  exact ⟨trivial, rfl⟩

/-- Two comparable valid descriptions have the same length header and payload. -/
private lemma lengthLiteralDecoder_isPrefixMachine :
    IsPrefixMachine lengthLiteralDecoder := by
  intro y p hp q hq hpre
  change (lengthLiteralDecoder (p, y)).Dom at hp
  change (lengthLiteralDecoder (q, y)).Dom at hq
  dsimp [lengthLiteralDecoder] at hp hq
  split_ifs at hp with hpvalid
  · split_ifs at hq with hqvalid
    · have hparsed : decodeFirst p = decodeFirst q ∧ decodeSecond p <+: decodeSecond q := by
        obtain ⟨r, hr⟩ := hpre
        have hr2 : p ++ r = q := hr
        rw [hpvalid.1, hqvalid.1] at hr2
        have hn := natCode_append_inj (by simpa [pairCode, List.append_assoc] using hr2)
        obtain ⟨hx, hpq⟩ := List.append_inj hn.2 hn.1
        exact ⟨hx, ⟨r, hpq⟩⟩
      have hlen : (decodeSecond p).length = (decodeSecond q).length := by
        rw [hpvalid.2, hqvalid.2, hparsed.1]
      have hsuffix : decodeSecond p = decodeSecond q := hparsed.2.eq_of_length hlen
      rw [hpvalid.1, hqvalid.1, hparsed.1, hsuffix]
    · exact False.elim hq
  · exact False.elim hp

/-- Testing a length header and returning its literal payload is computable
relative to any oracle. -/
private lemma lengthLiteralDecoder_isDecompressorIn (O : ℕ →. ℕ) :
    IsDecompressorIn O lengthLiteralDecoder := by
  unfold IsDecompressorIn
  rw [RecursiveIn.iff_nat]
  have hfirst : Primrec (fun pr : BitString × BitString ↦ decodeFirst pr.1) :=
    CodedFiniteDistribution.decodeFirst_primrec.comp Primrec.fst
  have hsecond : Primrec (fun pr : BitString × BitString ↦ decodeSecond pr.1) :=
    CodedFiniteDistribution.decodeSecond_primrec.comp Primrec.fst
  have hpair : Primrec (fun pr : BitString × BitString ↦
      pairCode (decodeFirst pr.1) (decodeSecond pr.1)) :=
    CodedFiniteDistribution.pairCode_primrec.comp hfirst hsecond
  have hguard : Computable (fun pr : BitString × BitString ↦
      decide (pr.1 = pairCode (decodeFirst pr.1) (decodeSecond pr.1) ∧
          (decodeSecond pr.1).length = decodeBits (decodeFirst pr.1))) :=
    (PrimrecPred.and (Primrec.eq.comp Primrec.fst hpair)
      (Primrec.eq.comp (Primrec.list_length.comp hsecond)
        (primrec_decodeBits.comp hfirst))).decide.to_comp
  have hrun : PartrecIn {O}
      (fun pr : BitString × BitString ↦ Part.some (decodeSecond pr.1)) :=
    hsecond.to_comp.partrec.partrecIn
  exact (PartrecIn.cond hguard.computableIn hrun PartrecIn.none).of_eq (fun pr ↦ by
    dsimp [lengthLiteralDecoder]
    simp only [Bool.cond_decide])

/-- Literal descriptions give a length-plus-logarithm bound uniformly over all
conditional contexts, the oracle-relative coding estimate of Lutz–Lutz (2018). -/
private theorem oraclePrefixComplexityNat_literal_length (A : Set ℕ) :
    ∃ c : ℝ, ∀ s y : BitString,
      (oraclePrefixComplexityNat A s y : ℝ) ≤
        (s.length : ℝ) + 2 * Real.logb 2 (s.length + 1) + c := by
  obtain ⟨c, hc⟩ := (exists_optimalOraclePrefix_spec A).2.2 lengthLiteralDecoder
    (lengthLiteralDecoder_isDecompressorIn _) lengthLiteralDecoder_isPrefixMachine
  refine ⟨(c : ℝ) + 3, ?_⟩
  intro s y
  have hprod := lengthLiteralDecoder_produces s.length s y rfl
  have hbound : (oraclePrefixComplexityNat A s y : ENat) ≤
      ((2 * (Nat.bits s.length).length + 1 + s.length + c : ℕ) : ENat) := by
    calc
      (oraclePrefixComplexityNat A s y : ENat) =
          KP (optimalOraclePrefix A) s y := oraclePrefixComplexity_coe A s y
      _ ≤ KP lengthLiteralDecoder s y + c := hc s y
      _ ≤ ((pairCode (natBits s.length) s).length : ENat) + c := by
        gcongr
        exact KP_le_programLength_of_produces hprod
      _ = ((2 * (Nat.bits s.length).length + 1 + s.length + c : ℕ) : ENat) := by
        rw [length_pairCode]
        dsimp [natBits]
        push_cast
        ring
  have hreal : (oraclePrefixComplexityNat A s y : ℝ) ≤
      2 * ((Nat.bits s.length).length : ℝ) + 1 + s.length + c := by
    exact_mod_cast ENat.natCast_le_natCast.mp hbound
  have hlog := length_bits_le_logb_add_one s.length
  linarith

/-- Every binary string has an oracle-relative prefix description consisting
of its literal bits and a self-delimiting length header; the complexity bound
used in Lutz–Lutz (2018). -/
theorem oracleComplexity_le_length_add_log (A : Set ℕ) :
    ∃ c : ℝ, ∀ s : BitString,
      (oracleComplexity A s : ℝ) ≤
        (s.length : ℝ) + 2 * Real.logb 2 (s.length + 1) + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_literal_length A
  refine ⟨c, ?_⟩
  intro s
  simpa only [oracleComplexity] using hc s []

/-- The same literal prefix description works in every condition string,
with a constant independent of the condition; the relative bound used in
Lutz–Lutz (2018). -/
theorem oraclePrefixComplexityNat_le_length_add_log (A : Set ℕ) :
    ∃ c : ℝ, ∀ s y : BitString,
      (oraclePrefixComplexityNat A s y : ℝ) ≤
        (s.length : ℝ) + 2 * Real.logb 2 (s.length + 1) + c :=
  oraclePrefixComplexityNat_literal_length A

/-- A fixed computable function of a fixed number of strings has an
oracle-relative prefix description using self-delimiting lengths for all fields;
the finite-tuple coding estimate associated with Lutz–Lutz (2018). -/
theorem oracleComplexity_framed_le_length_add_log
    (A : Set ℕ) (k : ℕ) (F : List BitString → BitString)
    (hF : Computable F) :
    ∃ c : ℝ, ∀ fs : List BitString, fs.length = k →
      (oracleComplexity A (F fs) : ℝ) ≤
        (fs.map List.length).sum +
          2 * k * Real.logb 2 ((fs.map List.length).sum + 2) + c := by
  let G : List BitString →. BitString := fun fs => Part.some (F fs)
  have hG : PartrecIn {charOracle A} G := hF.partrecIn
  obtain ⟨ccomp, hccomp⟩ := oracle_tuple_bounds_composition A k G hG
  obtain ⟨clit, hclit⟩ := oracleComplexity_le_length_add_log A
  have hcast : ∀ ws : List BitString,
      ((ws.map (oracleComplexity A)).sum : ℝ) =
        (ws.map (fun w => (oracleComplexity A w : ℝ))).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih => simp [ih]
  have hsum :
      ∀ (ws : List BitString) (N : ℕ),
        (ws.map List.length).sum ≤ N →
        (ws.map (fun w => (oracleComplexity A w : ℝ))).sum ≤
          ((ws.map List.length).sum : ℝ) +
            2 * (ws.length : ℝ) * Real.logb 2 ((N : ℝ) + 2) +
            (ws.length : ℝ) * clit := by
    intro ws
    induction ws with
    | nil =>
        intro N hN
        simp
    | cons w ws ih =>
        intro N hN
        have htotal : w.length + (ws.map List.length).sum ≤ N := by
          simpa only [List.map_cons, List.sum_cons] using hN
        have hw : w.length ≤ N := by omega
        have hws : (ws.map List.length).sum ≤ N := by omega
        have hlog :
            Real.logb 2 ((w.length : ℝ) + 1) ≤
              Real.logb 2 ((N : ℝ) + 2) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          exact_mod_cast (show w.length + 1 ≤ N + 2 by omega)
        have hhead := hclit w
        have htail := ih N hws
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        nlinarith
  refine ⟨(ccomp : ℝ) + (k : ℝ) * clit, ?_⟩
  intro fs hlen
  have hcomp : oracleComplexity A (F fs) ≤
      (fs.map (oracleComplexity A)).sum + ccomp :=
    hccomp fs (F fs) hlen (Part.mem_some _)
  have hcomp_real : (oracleComplexity A (F fs) : ℝ) ≤
      ((fs.map (oracleComplexity A)).sum : ℝ) + (ccomp : ℝ) := by
    exact_mod_cast hcomp
  rw [hcast fs] at hcomp_real
  have hfields := hsum fs ((fs.map List.length).sum) le_rfl
  rw [hlen] at hfields
  nlinarith

end Kolmogorov.PointToSet
