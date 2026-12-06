/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionIncidenceSearch
import EffectiveDimension.Oracle.ShortestProgram

/-!
# Uniform first-hit decoding on projection fibres

The first-hit search in the projection-incidence API is a partial
function obtained from the zero position of a relative enumeration.
This file records its observer-relative computability and gives the
corresponding base-oracle enumeration that a finite-condition
decoder requires.

References: Lutz–Stull (2018), MFCS Lemma 8; Lutz–Stull (2020),
Lemma 3.1; Stull, Theorem 13, equations (3.4)–(3.5).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

/-- The observer-relative decoder takes a program parameter and a
finite condition. The parameter contains the query and length
budget; the condition is passed unchanged to the base machine.
Lutz–Stull (2018), MFCS Lemma 8. -/
private def projectionIncidenceObserverDecoder
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (sa : BitString × BitString) : Part BitString :=
  projectionIncidenceFirstHit B A e q₀ M sa.2
    (decodeFirst sa.1) (decodeBits (decodeSecond sa.1))

/-- The observer-relative first-hit procedure is partial recursive
relative to the joined observer oracle. Its output is the record at
position zero of the observer's fixed relative enumeration.
Lutz–Stull (2018), MFCS Lemma 8. -/
private theorem projectionIncidenceObserverDecoder_partrecIn
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    PartrecIn {charOracle (projectionObserverOracle B A e)}
      (projectionIncidenceObserverDecoder B A e q₀ M) := by
  let O := projectionObserverOracle B A e
  let R := budgetedSearchRecord B (projectionIncidenceTest q₀ M)
  let hR := projectionIncidenceRecord_uniformlyREIn B A e q₀ M
  have hfst : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hquery : Computable
      (fun sa : BitString × BitString => decodeFirst sa.1) := by
    have h := decodeFirst_computable.comp hfst
    exact h
  have htail : Computable
      (fun sa : BitString × BitString => decodeSecond sa.1) := by
    have h := decodeSecond_computable.comp hfst
    exact h
  have hbudget : Computable
      (fun sa : BitString × BitString =>
        decodeBits (decodeSecond sa.1)) := by
    have h := decodeBits_computable.comp htail
    exact h
  have hcondition : Computable
      (fun sa : BitString × BitString =>
        pairCode sa.2 (decodeFirst sa.1)) := by
    have h := pairCode_computable.comp (hsnd.pair hquery)
    exact h
  have hbits : Computable
      (fun sa : BitString × BitString =>
        natBits (decodeBits (decodeSecond sa.1))) := by
    have h := natBits_computable.comp hbudget
    exact h
  have hparameter : Computable
      (fun sa : BitString × BitString =>
        pairCode (pairCode sa.2 (decodeFirst sa.1))
          (natBits (decodeBits (decodeSecond sa.1)))) := by
    have h := pairCode_computable.comp (hcondition.pair hbits)
    exact h
  have hargs : Computable
      (fun sa : BitString × BitString =>
        (pairCode (pairCode sa.2 (decodeFirst sa.1))
          (natBits (decodeBits (decodeSecond sa.1))), (0 : ℕ))) := by
    have h := hparameter.pair (Computable.const (0 : ℕ))
    exact h
  have hrecord :
      PartrecIn {charOracle O}
        (fun q : BitString × ℕ => enumRecord O R hR q.1 q.2) :=
    enumRecord_partrecIn O R hR
  have hsearch :
      PartrecIn {charOracle O}
        (fun sa : BitString × BitString =>
          enumRecord O R hR
            (pairCode (pairCode sa.2 (decodeFirst sa.1))
              (natBits (decodeBits (decodeSecond sa.1)))) 0) := by
    have h := hrecord.comp hargs.computableIn
    exact h
  have hdecode : Computable
      (fun q : (BitString × BitString) × BitString =>
        decodeSecond q.2) := by
    have hs : Computable
        (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have h := decodeSecond_computable.comp hs
    exact h
  have hresult := hsearch.map hdecode.computableIn.to₂
  exact hresult.of_eq (fun sa => by
    simp only [projectionIncidenceObserverDecoder,
      projectionIncidenceFirstHit, O, R])

/-- The original first-hit output is a single partial value, not a
set of possible values. Any two proofs of membership identify the
same output. Lutz–Stull (2018), MFCS Lemma 8, enumeration index zero. -/
theorem projectionIncidenceFirstHit_unique
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (σ query : BitString) (budget : ℕ)
    (y z : BitString)
    (hy : y ∈ projectionIncidenceFirstHit B A e q₀ M σ query budget)
    (hz : z ∈ projectionIncidenceFirstHit B A e q₀ M σ query budget) :
    y = z :=
  Part.mem_unique hy hz

/-- The original first-hit decoder is recoverable relative to the
joined observer oracle. This is not yet a bound relative to B alone.
Lutz–Stull (2020), Lemma 3.1. -/
theorem projectionIncidenceFirstHit_observer_recoverable
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    ∃ c : ℕ, ∀ (σ query : BitString) (budget : ℕ) (y : BitString),
      y ∈ projectionIncidenceFirstHit B A e q₀ M σ query budget →
      oraclePrefixComplexityNat
          (projectionObserverOracle B A e) y σ ≤
        oraclePrefixComplexityNat
          (projectionObserverOracle B A e)
          (pairCode query (natBits budget)) σ + c := by
  let O := projectionObserverOracle B A e
  let F : BitString × BitString →. BitString :=
    projectionIncidenceObserverDecoder B A e q₀ M
  have hF : PartrecIn {charOracle O} F := by
    simpa only [F, O] using
      projectionIncidenceObserverDecoder_partrecIn B A e q₀ M
  obtain ⟨c, hc⟩ := oracle_partial_map_le O F hF
  refine ⟨c, ?_⟩
  intro σ query budget y hy
  let s := pairCode query (natBits budget)
  have hread :
      F (s, σ) =
        projectionIncidenceFirstHit B A e q₀ M σ query budget := by
    simp [F, projectionIncidenceObserverDecoder, s,
      decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmem : y ∈ F (s, σ) := by
    rw [hread]
    exact hy
  exact hc s σ y hmem

/-- A first hit enumerated directly relative to B. Unlike the
observer-relative API, this partial function uses only the base
oracle and the finite query. Lutz–Stull (2020), Lemma 3.1. -/
noncomputable def projectionIncidenceBaseFirstHit
    (B : Set ℕ) (q₀ : Fin 2 → ℚ) (M : ℚ)
    (σ query : BitString) (budget : ℕ) : Part BitString :=
  (enumRecord B (budgetedSearchRecord B (projectionIncidenceTest q₀ M))
    (budgetedSearchRecord_uniformlyREIn B
      (projectionIncidenceTest q₀ M)
      (projectionIncidenceTest_computable q₀ M))
    (pairCode (pairCode σ query) (natBits budget)) 0).map decodeSecond

/-- Every base-oracle first-hit output passes the rational test and
has a B-program of length at most the prescribed budget.
Lutz–Stull (2020), Lemma 3.1. -/
theorem projectionIncidenceBaseFirstHit_sound
    (B : Set ℕ) (q₀ : Fin 2 → ℚ) (M : ℚ)
    (σ query : BitString) (budget : ℕ) (y : BitString)
    (hy : y ∈ projectionIncidenceBaseFirstHit B q₀ M σ query budget) :
    projectionIncidenceTest q₀ M query y = true ∧
      oraclePrefixComplexityNat B y σ ≤ budget := by
  let R := budgetedSearchRecord B (projectionIncidenceTest q₀ M)
  let hR := budgetedSearchRecord_uniformlyREIn B
    (projectionIncidenceTest q₀ M) (projectionIncidenceTest_computable q₀ M)
  let p := pairCode (pairCode σ query) (natBits budget)
  change y ∈ (enumRecord B R hR p 0).map decodeSecond at hy
  obtain ⟨record, hrecord, hyEq⟩ := (Part.mem_map_iff _).mp hy
  have hp := enumRecord_sound B R hR p 0 record hrecord
  have hlen : (decodeFirst record).length ≤ budget := by
    simpa only [R, budgetedSearchRecord, p,
      decodeSecond_pairCode, natBits, decodeBits_natBits] using hp.2.1
  have hprod : produces (optimalOraclePrefix B) (decodeFirst record)
      σ (decodeSecond record) := by
    simpa only [R, budgetedSearchRecord, p,
      decodeFirst_pairCode, decodeSecond_pairCode] using hp.2.2.1
  have htest :
      projectionIncidenceTest q₀ M query (decodeSecond record) = true := by
    simpa only [R, budgetedSearchRecord, p,
      decodeFirst_pairCode, decodeSecond_pairCode] using hp.2.2.2
  have hcost :
      (oraclePrefixComplexityNat B (decodeSecond record) σ : ENat) ≤
        ((decodeFirst record).length : ENat) := by
    calc
      (oraclePrefixComplexityNat B (decodeSecond record) σ : ENat) =
          KP (optimalOraclePrefix B) (decodeSecond record) σ :=
        oraclePrefixComplexity_coe B _ _
      _ ≤ ((decodeFirst record).length : ENat) :=
        KP_le_programLength_of_produces hprod
  constructor
  · simpa only [hyEq] using htest
  · have hc : oraclePrefixComplexityNat B (decodeSecond record) σ ≤
        budget :=
      (ENat.natCast_le_natCast.mp hcost).trans hlen
    simpa only [hyEq] using hc

/-- The base-oracle first-hit decoder is partial recursive in B,
uniformly in the finite query, advice, and budget.
Lutz–Stull (2020), Lemma 3.1. -/
private def projectionIncidenceBaseDecoder
    (B : Set ℕ) (q₀ : Fin 2 → ℚ) (M : ℚ)
    (sa : BitString × BitString) : Part BitString :=
  projectionIncidenceBaseFirstHit B q₀ M
    (decodeFirst sa.2) (decodeSecond sa.2) (decodeBits sa.1)

/-- The base-oracle first-hit decoder is partial recursive in B.
Its condition packages the advice and the finite incidence query;
its program parameter is the length budget.
Lutz–Stull (2020), Lemma 3.1. -/
private theorem projectionIncidenceBaseDecoder_partrecIn
    (B : Set ℕ) (q₀ : Fin 2 → ℚ) (M : ℚ) :
    PartrecIn {charOracle B}
      (projectionIncidenceBaseDecoder B q₀ M) := by
  let R := budgetedSearchRecord B (projectionIncidenceTest q₀ M)
  let hR := budgetedSearchRecord_uniformlyREIn B
    (projectionIncidenceTest q₀ M) (projectionIncidenceTest_computable q₀ M)
  have hfst : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hbudget : Computable
      (fun sa : BitString × BitString => decodeBits sa.1) := by
    have h := decodeBits_computable.comp hfst
    exact h
  have hbits : Computable
      (fun sa : BitString × BitString => natBits (decodeBits sa.1)) := by
    have h := natBits_computable.comp hbudget
    exact h
  have hσ : Computable
      (fun sa : BitString × BitString => decodeFirst sa.2) := by
    have h := decodeFirst_computable.comp hsnd
    exact h
  have hquery : Computable
      (fun sa : BitString × BitString => decodeSecond sa.2) := by
    have h := decodeSecond_computable.comp hsnd
    exact h
  have hcondition : Computable
      (fun sa : BitString × BitString =>
        pairCode (decodeFirst sa.2) (decodeSecond sa.2)) := by
    have h := pairCode_computable.comp (hσ.pair hquery)
    exact h
  have hparameter : Computable
      (fun sa : BitString × BitString =>
        pairCode (pairCode (decodeFirst sa.2) (decodeSecond sa.2))
          (natBits (decodeBits sa.1))) := by
    have h := pairCode_computable.comp (hcondition.pair hbits)
    exact h
  have hargs : Computable
      (fun sa : BitString × BitString =>
        (pairCode (pairCode (decodeFirst sa.2) (decodeSecond sa.2))
          (natBits (decodeBits sa.1)), (0 : ℕ))) := by
    have h := hparameter.pair (Computable.const (0 : ℕ))
    exact h
  have hrecord :
      PartrecIn {charOracle B}
        (fun q : BitString × ℕ => enumRecord B R hR q.1 q.2) :=
    enumRecord_partrecIn B R hR
  have hsearch :
      PartrecIn {charOracle B}
        (fun sa : BitString × BitString =>
          enumRecord B R hR
            (pairCode (pairCode (decodeFirst sa.2) (decodeSecond sa.2))
              (natBits (decodeBits sa.1))) 0) := by
    have h := hrecord.comp hargs.computableIn
    exact h
  have hdecode : Computable
      (fun q : (BitString × BitString) × BitString =>
        decodeSecond q.2) := by
    have hs : Computable
        (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have h := decodeSecond_computable.comp hs
    exact h
  have hresult := hsearch.map hdecode.computableIn.to₂
  exact hresult.of_eq (fun sa => by
    simp only [projectionIncidenceBaseDecoder,
      projectionIncidenceBaseFirstHit, R])

/-- The base-oracle first hit has a conditional description from
the finite advice/query condition and the binary budget parameter.
The additive constant is independent of all three inputs.
Lutz–Stull (2020), Lemma 3.1. -/
theorem projectionIncidenceBaseFirstHit_recoverable
    (B : Set ℕ) (q₀ : Fin 2 → ℚ) (M : ℚ) :
    ∃ c : ℕ, ∀ (σ query : BitString) (budget : ℕ) (y : BitString),
      y ∈ projectionIncidenceBaseFirstHit B q₀ M σ query budget →
      oraclePrefixComplexityNat B y (pairCode σ query) ≤
        oraclePrefixComplexityNat B (natBits budget)
          (pairCode σ query) + c := by
  let F : BitString × BitString →. BitString :=
    projectionIncidenceBaseDecoder B q₀ M
  have hF : PartrecIn {charOracle B} F := by
    simpa only [F] using
      projectionIncidenceBaseDecoder_partrecIn B q₀ M
  obtain ⟨c, hc⟩ := oracle_partial_map_le B F hF
  refine ⟨c, ?_⟩
  intro σ query budget y hy
  let a := pairCode σ query
  have hread :
      F (natBits budget, a) =
        projectionIncidenceBaseFirstHit B q₀ M σ query budget := by
    simp [F, projectionIncidenceBaseDecoder, projectionIncidenceBaseFirstHit,
      a, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmem : y ∈ F (natBits budget, a) := by
    rw [hread]
    exact hy
  exact hc (natBits budget) a y hmem

end

end Kolmogorov.PointToSet
