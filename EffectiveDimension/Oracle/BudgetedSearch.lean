/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.ShortestProgram

/-!
# Length-bounded conditional oracle program search

A fixed relative enumeration selects the first program-output record
whose program is within a prescribed length budget and whose output
passes a computable test. This gives a partial selection function
computable relative to the same oracle and uniformly in the condition.

Reference: Lutz–Stull (2020), proof of Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- A program-output record is canonically paired, has program length
at most the encoded budget, produces its output under the encoded
condition, and passes the encoded test.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
def budgetedSearchRecord (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (q record : BitString) : Prop :=
  record = pairCode (decodeFirst record) (decodeSecond record) ∧
    (decodeFirst record).length ≤ decodeBits (decodeSecond q) ∧
    produces (optimalOraclePrefix A) (decodeFirst record)
      (decodeFirst (decodeFirst q)) (decodeSecond record) ∧
    T (decodeSecond (decodeFirst q)) (decodeSecond record) = true

/-- The length-bounded, test-passing program-output relation is
uniformly relatively enumerable for every computable Boolean test.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
theorem budgetedSearchRecord_uniformlyREIn (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    UniformlyREIn A (budgetedSearchRecord A T) := by
  have hfirst : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hsecond : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hprogram : Computable
      (fun q : BitString × BitString => decodeFirst q.2) := by
    have h := decodeFirst_computable.comp hsecond
    exact h
  have houtput : Computable
      (fun q : BitString × BitString => decodeSecond q.2) := by
    have h := decodeSecond_computable.comp hsecond
    exact h
  have hparamHead : Computable
      (fun q : BitString × BitString => decodeFirst q.1) := by
    have h := decodeFirst_computable.comp hfirst
    exact h
  have hcondition : Computable
      (fun q : BitString × BitString =>
        decodeFirst (decodeFirst q.1)) := by
    have h := decodeFirst_computable.comp hparamHead
    exact h
  have htestInput : Computable
      (fun q : BitString × BitString =>
        decodeSecond (decodeFirst q.1)) := by
    have h := decodeSecond_computable.comp hparamHead
    exact h
  have hproduceArgs : Computable
      (fun q : BitString × BitString =>
        ((decodeFirst q.2, decodeFirst (decodeFirst q.1)),
          decodeSecond q.2)) := by
    have h := (hprogram.pair hcondition).pair houtput
    exact h
  have hproduces : IsREIn A
      (fun q : BitString × BitString =>
        produces (optimalOraclePrefix A) (decodeFirst q.2)
          (decodeFirst (decodeFirst q.1)) (decodeSecond q.2)) := by
    have h := (isREIn_produces_optimalOraclePrefix_condition A).comp
      hproduceArgs.computableIn
    exact h
  have hlength : Computable
      (fun q : BitString × BitString => (decodeFirst q.2).length) := by
    have h := Computable.list_length.comp hprogram
    exact h
  have hbudget : Computable
      (fun q : BitString × BitString =>
        decodeBits (decodeSecond q.1)) := by
    have htail := decodeSecond_computable.comp hfirst
    have h := decodeBits_computable.comp htail
    exact h
  have hlengthTest : Computable
      (fun q : BitString × BitString =>
        decide ((decodeFirst q.2).length ≤
          decodeBits (decodeSecond q.1))) := by
    have h := (Primrec.nat_le.decide.to_comp).comp hlength hbudget
    exact h
  have hlengthRE : IsREIn A
      (fun q : BitString × BitString =>
        (decodeFirst q.2).length ≤ decodeBits (decodeSecond q.1)) :=
    isREIn_of_computable_decide hlengthTest
  have htestArgs : Computable
      (fun q : BitString × BitString =>
        (decodeSecond (decodeFirst q.1), decodeSecond q.2)) := by
    have h := htestInput.pair houtput
    exact h
  have htestBool : Computable
      (fun q : BitString × BitString =>
        T (decodeSecond (decodeFirst q.1)) (decodeSecond q.2)) := by
    have h := hT.comp htestArgs
    exact h
  have htestDecide : Computable
      (fun q : BitString × BitString =>
        decide
          (T (decodeSecond (decodeFirst q.1)) (decodeSecond q.2) = true)) := by
    exact htestBool.of_eq (fun q => by simp)
  have htestRE : IsREIn A
      (fun q : BitString × BitString =>
        T (decodeSecond (decodeFirst q.1)) (decodeSecond q.2) = true) :=
    isREIn_of_computable_decide htestDecide
  have hcanonCode : Computable
      (fun record : BitString =>
        pairCode (decodeFirst record) (decodeSecond record)) := by
    have h := pairCode_computable.comp
      (decodeFirst_computable.pair decodeSecond_computable)
    exact h
  have hcanonPair : Computable
      (fun q : BitString × BitString =>
        (q.2, pairCode (decodeFirst q.2) (decodeSecond q.2))) := by
    have h := hsecond.pair (hcanonCode.comp hsecond)
    exact h
  have hbeq : Computable
      (fun q : BitString × BitString => decide (q.1 = q.2)) :=
    Primrec.beq.to_comp
  have hcanonTest : Computable
      (fun q : BitString × BitString =>
        decide (q.2 = pairCode (decodeFirst q.2) (decodeSecond q.2))) := by
    have h := hbeq.comp hcanonPair
    exact h
  have hcanonRE : IsREIn A
      (fun q : BitString × BitString =>
        q.2 = pairCode (decodeFirst q.2) (decodeSecond q.2)) :=
    isREIn_of_computable_decide hcanonTest
  change IsREIn A (fun q : BitString × BitString =>
    q.2 = pairCode (decodeFirst q.2) (decodeSecond q.2) ∧
      (decodeFirst q.2).length ≤ decodeBits (decodeSecond q.1) ∧
      produces (optimalOraclePrefix A) (decodeFirst q.2)
        (decodeFirst (decodeFirst q.1)) (decodeSecond q.2) ∧
      T (decodeSecond (decodeFirst q.1)) (decodeSecond q.2) = true)
  exact hcanonRE.and (hlengthRE.and (hproduces.and htestRE))

/-- The parameter of a length-bounded program search packages
the machine condition, the input to the test, and the program budget.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
private def budgetedSearchParameter
    (z w : BitString) (budget : ℕ) : BitString :=
  pairCode (pairCode z w) (natBits budget)

private theorem budgetedSearchRecord_pair
    (A : Set ℕ) (T : BitString → BitString → Bool)
    (z w p y : BitString) (budget : ℕ) :
    budgetedSearchRecord A T (budgetedSearchParameter z w budget)
      (pairCode p y) ↔
        p.length ≤ budget ∧
          produces (optimalOraclePrefix A) p z y ∧ T w y = true := by
  simp [budgetedSearchRecord, budgetedSearchParameter,
    decodeFirst_pairCode, decodeSecond_pairCode,
    natBits, decodeBits_natBits]

/-- The first program-output record passing a computable test
under the given condition and length budget, projected to its output.
The search is partial when no acceptable program exists.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
noncomputable def budgetedSearchOutput (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (z w : BitString) (budget : ℕ) : Part BitString :=
  (enumRecord A (budgetedSearchRecord A T)
    (budgetedSearchRecord_uniformlyREIn A T hT)
    (budgetedSearchParameter z w budget) 0).map decodeSecond

/-- If any program within the budget passes the computable test,
the first-record output search terminates.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
theorem budgetedSearchOutput_exists (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (z w : BitString) (budget : ℕ)
    (hex : ∃ p y : BitString,
      p.length ≤ budget ∧
        produces (optimalOraclePrefix A) p z y ∧ T w y = true) :
    (budgetedSearchOutput A T hT z w budget).Dom := by
  obtain ⟨p, y, hlen, hproduces, htest⟩ := hex
  have hrecord :
      budgetedSearchRecord A T (budgetedSearchParameter z w budget)
        (pairCode p y) :=
    (budgetedSearchRecord_pair A T z w p y budget).2
      ⟨hlen, hproduces, htest⟩
  obtain ⟨j, hj⟩ :=
    (enumRecord_range A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
      (budgetedSearchParameter z w budget) (pairCode p y)).mp hrecord
  obtain ⟨record, hfirst⟩ :=
    enumRecord_initial_segment A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
      (budgetedSearchParameter z w budget) (Nat.zero_le j)
      ⟨pairCode p y, hj⟩
  have hout :
      decodeSecond record ∈ budgetedSearchOutput A T hT z w budget := by
    change decodeSecond record ∈
      (enumRecord A (budgetedSearchRecord A T)
        (budgetedSearchRecord_uniformlyREIn A T hT)
        (budgetedSearchParameter z w budget) 0).map decodeSecond
    exact Part.mem_map decodeSecond hfirst
  exact Part.dom_iff_mem.mpr ⟨decodeSecond record, hout⟩

/-- The first accepted output passes its test and has conditional
oracle prefix complexity at most the program-length budget.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
theorem budgetedSearchOutput_sound (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (z w : BitString) (budget : ℕ) (y : BitString)
    (hy : y ∈ budgetedSearchOutput A T hT z w budget) :
    T w y = true ∧ oraclePrefixComplexityNat A y z ≤ budget := by
  change y ∈
    (enumRecord A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
      (budgetedSearchParameter z w budget) 0).map decodeSecond at hy
  obtain ⟨record, hrecord, hdecode⟩ := (Part.mem_map_iff _).mp hy
  have hpred :=
    enumRecord_sound A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
      (budgetedSearchParameter z w budget) 0 record hrecord
  have hlen : (decodeFirst record).length ≤ budget := by
    simpa only [budgetedSearchParameter,
      decodeSecond_pairCode, natBits, decodeBits_natBits] using hpred.2.1
  have hproduces :
      produces (optimalOraclePrefix A) (decodeFirst record)
        z (decodeSecond record) := by
    simpa only [budgetedSearchParameter, decodeFirst_pairCode,
      decodeSecond_pairCode] using hpred.2.2.1
  have htest : T w (decodeSecond record) = true := by
    simpa only [budgetedSearchParameter, decodeFirst_pairCode,
      decodeSecond_pairCode] using hpred.2.2.2
  have hKP :
      (oraclePrefixComplexityNat A (decodeSecond record) z : ENat) ≤
        ((decodeFirst record).length : ENat) := by
    calc
      (oraclePrefixComplexityNat A (decodeSecond record) z : ENat) =
          KP (optimalOraclePrefix A) (decodeSecond record) z :=
        oraclePrefixComplexity_coe A (decodeSecond record) z
      _ ≤ ((decodeFirst record).length : ENat) :=
        KP_le_programLength_of_produces hproduces
  have hcomplexity :
      oraclePrefixComplexityNat A (decodeSecond record) z ≤ budget :=
    (ENat.natCast_le_natCast.mp hKP).trans hlen
  constructor
  · simpa only [hdecode] using htest
  · simpa only [hdecode] using hcomplexity

private theorem budgetedSearchOutput_partrecIn (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    PartrecIn {charOracle A}
      (fun sa : BitString × BitString =>
        budgetedSearchOutput A T hT sa.2
          (decodeFirst sa.1) (decodeBits (decodeSecond sa.1))) := by
  have hfirst : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hsecond : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hinput : Computable
      (fun sa : BitString × BitString => decodeFirst sa.1) := by
    have h := decodeFirst_computable.comp hfirst
    exact h
  have hbudget : Computable
      (fun sa : BitString × BitString =>
        decodeBits (decodeSecond sa.1)) := by
    have htail := decodeSecond_computable.comp hfirst
    have h := decodeBits_computable.comp htail
    exact h
  have hcondParam : Computable
      (fun sa : BitString × BitString =>
        pairCode sa.2 (decodeFirst sa.1)) := by
    have h := pairCode_computable.comp (hsecond.pair hinput)
    exact h
  have hbits : Computable
      (fun sa : BitString × BitString =>
        natBits (decodeBits (decodeSecond sa.1))) := by
    have h := natBits_computable.comp hbudget
    exact h
  have hparam : Computable
      (fun sa : BitString × BitString =>
        budgetedSearchParameter sa.2
          (decodeFirst sa.1) (decodeBits (decodeSecond sa.1))) := by
    have h := pairCode_computable.comp (hcondParam.pair hbits)
    exact h
  have hargs : Computable
      (fun sa : BitString × BitString =>
        (budgetedSearchParameter sa.2
          (decodeFirst sa.1) (decodeBits (decodeSecond sa.1)), (0 : ℕ))) := by
    have h := hparam.pair (Computable.const 0)
    exact h
  have hrecord :
      PartrecIn {charOracle A}
        (fun q : BitString × ℕ =>
          enumRecord A (budgetedSearchRecord A T)
            (budgetedSearchRecord_uniformlyREIn A T hT) q.1 q.2) :=
    enumRecord_partrecIn A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
  have hsearch : PartrecIn {charOracle A}
      (fun sa : BitString × BitString =>
        enumRecord A (budgetedSearchRecord A T)
          (budgetedSearchRecord_uniformlyREIn A T hT)
          (budgetedSearchParameter sa.2
            (decodeFirst sa.1) (decodeBits (decodeSecond sa.1))) 0) := by
    have h := hrecord.comp hargs.computableIn
    exact h
  have hdecode : Computable
      (fun q : (BitString × BitString) × BitString =>
        decodeSecond q.2) := by
    have hsnd : Computable
        (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have h := decodeSecond_computable.comp hsnd
    exact h
  have houtput := hsearch.map hdecode.computableIn.to₂
  exact houtput

/-- The first test-passing output is recovered uniformly from the
test input and length budget, given the machine condition.
The oracle and the decoding program are independent of the data.
See Lutz–Stull (2020), proof of Lemma 3.1. -/
theorem budgetedSearchOutput_recoverable (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    ∃ c : ℕ, ∀ z w budget y,
      y ∈ budgetedSearchOutput A T hT z w budget →
        oraclePrefixComplexityNat A y z ≤
          oraclePrefixComplexityNat A
            (pairCode w (natBits budget)) z + c := by
  let F : BitString × BitString →. BitString :=
    fun sa => budgetedSearchOutput A T hT sa.2
      (decodeFirst sa.1) (decodeBits (decodeSecond sa.1))
  have hF : PartrecIn {charOracle A} F :=
    budgetedSearchOutput_partrecIn A T hT
  obtain ⟨c, hc⟩ := oracle_partial_map_le A F hF
  refine ⟨c, ?_⟩
  intro z w budget y hy
  let s : BitString := pairCode w (natBits budget)
  have hdecode :
      F (s, z) = budgetedSearchOutput A T hT z w budget := by
    simp only [F, s, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmem : y ∈ F (s, z) := by
    rw [hdecode]
    exact hy
  have hh := hc s z y hmem
  simpa only [s] using hh

end Kolmogorov.PointToSet
