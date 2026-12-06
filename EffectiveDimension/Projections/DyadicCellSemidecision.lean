/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicCellEnumerator

/-!
# Semidecision of complexity-bounded dyadic cells

Canonical cell words are checked by decoding and re-encoding their scale and
coordinates. A length-bounded halting program witnesses the complexity bound.
Existential relative enumeration supplies one search over these witnesses.

Reference: Csörnyei–Stull, p. 6, equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private abbrev IsNormalizedCellWord (n : ℕ) (z : BitString) : Prop :=
  z = pairCode (natBits n)
      (pairCode
        (natBits (decodeBits (decodeFirst (decodeSecond z))))
        (natBits (decodeBits (decodeSecond (decodeSecond z))))) ∧
    decodeBits (decodeFirst (decodeSecond z)) < 2 ^ n ∧
    decodeBits (decodeSecond (decodeSecond z)) < 2 ^ n

private theorem normalizedCellWord_iff (n : ℕ) (z : BitString) :
    IsNormalizedCellWord n z ↔
      ∃ Q : DyadicCellCode, z = dyadicCellWord n Q ∧
        ∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n := by
  constructor
  · rintro ⟨hz, hx, hy⟩
    refine ⟨fun i =>
      if i = 0 then
        (decodeBits (decodeFirst (decodeSecond z)) : ℤ)
      else
        (decodeBits (decodeSecond (decodeSecond z)) : ℤ), ?_, ?_⟩
    · simpa [dyadicCellWord] using hz
    · intro i
      fin_cases i
      · change
          0 ≤ (decodeBits (decodeFirst (decodeSecond z)) : ℤ) ∧
          (decodeBits (decodeFirst (decodeSecond z)) : ℤ) < (2 : ℤ) ^ n
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast hx⟩
      · change
          0 ≤ (decodeBits (decodeSecond (decodeSecond z)) : ℤ) ∧
          (decodeBits (decodeSecond (decodeSecond z)) : ℤ) < (2 : ℤ) ^ n
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast hy⟩
  · rintro ⟨Q, rfl, hQ⟩
    have hdecode (k : ℕ) : decodeBits (natBits k) = k :=
      decodeBits_natBits k
    have hcoord (i : Fin 2) : (Q i).toNat < 2 ^ n := by
      have hi := (hQ i).2
      rw [← Int.toNat_of_nonneg (hQ i).1] at hi
      exact_mod_cast hi
    simpa only [IsNormalizedCellWord, dyadicCellWord, decodeFirst_pairCode,
      decodeSecond_pairCode, hdecode] using
      (show dyadicCellWord n Q = dyadicCellWord n Q ∧
        (Q 0).toNat < 2 ^ n ∧ (Q 1).toNat < 2 ^ n from
        ⟨rfl, hcoord 0, hcoord 1⟩)

private theorem normalizedCellWord_decide_computable
    {α : Type*} [Primcodable α]
    (n : α → ℕ) (z : α → BitString)
    (hn : Computable n) (hz : Computable z) :
    Computable (fun a => decide (IsNormalizedCellWord (n a) (z a))) := by
  have htail := decodeSecond_computable.comp hz
  have hleft := decodeFirst_computable.comp htail
  have hright := decodeSecond_computable.comp htail
  have hx := decodeBits_computable.comp hleft
  have hy := decodeBits_computable.comp hright
  have hxn := natBits_computable.comp hx
  have hyn := natBits_computable.comp hy
  have hnn := natBits_computable.comp hn
  have haddress := pairCode_computable.comp (hxn.pair hyn)
  have hword := pairCode_computable.comp (hnn.pair haddress)
  have heq : Computable
      (fun p : BitString × BitString => decide (p.1 = p.2)) :=
    Primrec.beq.to_comp
  have hcanonical := heq.comp (hz.pair hword)
  have hpowPrim : Primrec₂ (fun u v : ℕ => u ^ v) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hpow : Computable (fun p : ℕ × ℕ => p.1 ^ p.2) :=
    hpowPrim.to_comp
  have hlimit := hpow.comp ((Computable.const 2).pair hn)
  have hlt : Computable
      (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    Primrec.nat_lt.decide.to_comp
  have hxlt := hlt.comp (hx.pair hlimit)
  have hylt := hlt.comp (hy.pair hlimit)
  have hand : Computable (fun p : Bool × Bool => p.1 && p.2) :=
    Primrec.and.to_comp
  have hbounds := hand.comp (hxlt.pair hylt)
  have h := hand.comp (hcanonical.pair hbounds)
  exact h.of_eq fun a => by
    simp only [IsNormalizedCellWord, natBits]
    rw [← Bool.decide_and, ← Bool.decide_and]
    rfl

theorem complexity_le_iff_program (A : Set ℕ)
    (z w : BitString) (bound : ℕ) :
    oraclePrefixComplexityNat A z w ≤ bound ↔
      ∃ p : BitString, p.length ≤ bound ∧
        produces (optimalOraclePrefix A) p w z := by
  constructor
  · intro h
    refine ⟨shortestConditionalProgram A w z, ?_,
      shortestConditionalProgram_produces A w z⟩
    simpa only [shortestConditionalProgram_length] using h
  · rintro ⟨p, hlen, hp⟩
    have hK : oraclePrefixComplexityNat A z w ≤ p.length := by
      apply ENat.natCast_le_natCast.mp
      rw [oraclePrefixComplexity_coe A z w]
      exact KP_le_programLength_of_produces hp
    exact hK.trans hlen

theorem complexity_bound_isREIn
    {α : Type*} [Primcodable α] (A : Set ℕ)
    (out condition : α → BitString) (bound : α → ℕ)
    (hout : Computable out) (hcondition : Computable condition)
    (hbound : Computable bound) :
    IsREIn A (fun x =>
      oraclePrefixComplexityNat A (out x) (condition x) ≤ bound x) := by
  have hx : Computable (@Prod.fst α BitString) := Computable.fst
  have hp : Computable (@Prod.snd α BitString) := Computable.snd
  have ho := hout.comp hx
  have hc := hcondition.comp hx
  have hargs := (hp.pair hc).pair ho
  have hproduces := (isREIn_produces_optimalOraclePrefix_condition A).comp
    hargs.computableIn
  have hlen := (Computable.list_length :
    Computable (fun p : BitString => p.length)).comp hp
  have hb := hbound.comp hx
  have hle : Computable
      (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) :=
    Primrec.nat_le.decide.to_comp
  have hguard := hle.comp (hlen.pair hb)
  have hlengthRE : IsREIn A
      (fun q : α × BitString => q.2.length ≤ bound q.1) :=
    isREIn_of_computable_decide hguard
  have hsearch := (hlengthRE.and hproduces).exists
  obtain ⟨f, hf, hdom⟩ := hsearch
  refine ⟨f, hf, fun x => ?_⟩
  exact (complexity_le_iff_program A (out x) (condition x) (bound x)).trans
    (hdom x)

/-- One relative partial recursive procedure semidecides the packed
complexity-bounded normalized-cell relation uniformly in both input strings.
Csörnyei–Stull, p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityRelation_uniformlyRE (A : Set ℕ) :
    UniformlyREIn A (fun (a z : BitString) =>
      dyadicCellComplexityRelationPacked A a z) := by
  have ha : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hz : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hhead := decodeFirst_computable.comp ha
  have hthresholdBits := decodeFirst_computable.comp hhead
  have hbound := decodeBits_computable.comp hthresholdBits
  have hcondition := decodeSecond_computable.comp hhead
  have hscaleBits := decodeSecond_computable.comp ha
  have hscale := decodeBits_computable.comp hscaleBits
  have hnormal := isREIn_of_computable_decide (A := A)
    (normalizedCellWord_decide_computable _ _ hscale hz)
  have hcomplexity := complexity_bound_isREIn A _ _ _ hz hcondition hbound
  obtain ⟨f, hf, hdom⟩ := hnormal.and hcomplexity
  refine uniformlyREIn_of_domain A _ f hf ?_
  intro a z
  constructor
  · rintro ⟨Q, hword, hQ, hK⟩
    apply (hdom (a, z)).mp
    exact ⟨(normalizedCellWord_iff _ _).mpr ⟨Q, hword, hQ⟩, hK⟩
  · intro h
    obtain ⟨hnormal, hK⟩ := (hdom (a, z)).mpr h
    obtain ⟨Q, hword, hQ⟩ := (normalizedCellWord_iff _ _).mp hnormal
    exact ⟨Q, hword, hQ, hK⟩

/-- The packed relation has a single partial recursive domain witness
relative to its characteristic oracle.
Csörnyei–Stull, p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityRelation_semidecisionExistence (A : Set ℕ) :
    dyadicCellComplexityRelationSemidecisionExistence A := by
  obtain ⟨f, hf, hdom⟩ := dyadicCellComplexityRelation_uniformlyRE A
  exact ⟨f, hf, fun a z => hdom (a, z)⟩

/-- The finite fiber of normalized cells whose conditional prefix complexity
is bounded by the specified threshold.
Csörnyei–Stull, p. 6, equations (10)–(11). -/
noncomputable def dyadicCellComplexityFiber (A : Set ℕ)
    (bound n : ℕ) (w : BitString) : Finset DyadicCellCode := by
  classical
  exact ((Finset.univ : Finset (Fin 2 → Fin (2 ^ n))).image
    (fun q => fun i => ((q i : ℕ) : ℤ))).filter
      (fun Q => oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ bound)

/-- Membership in the complexity fiber is precisely normalization together
with the conditional prefix-complexity bound.
Csörnyei–Stull, p. 6, equations (10)–(11). -/
theorem mem_dyadicCellComplexityFiber (A : Set ℕ)
    (bound n : ℕ) (w : BitString) (Q : DyadicCellCode) :
    Q ∈ dyadicCellComplexityFiber A bound n w ↔
      (∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n) ∧
      oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ bound := by
  classical
  unfold dyadicCellComplexityFiber
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hQ, hK⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hQ
    refine ⟨?_, hK⟩
    intro i
    constructor
    · show (0 : ℤ) ≤ ((q i : ℕ) : ℤ)
      exact Int.natCast_nonneg _
    · show ((q i : ℕ) : ℤ) < (2 : ℤ) ^ n
      exact_mod_cast (q i).isLt
  · rintro ⟨hQ, hK⟩
    let q : Fin 2 → Fin (2 ^ n) := fun i =>
      ⟨(Q i).toNat, by
        have hi := (hQ i).2
        rw [← Int.toNat_of_nonneg (hQ i).1] at hi
        exact_mod_cast hi⟩
    refine ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩, hK⟩
    funext i
    exact Int.toNat_of_nonneg (hQ i).1

/-- The packed complexity relation enumerates exactly its finite cell fiber.
The enumeration advice includes the threshold and the original advice.
Csörnyei–Stull, p. 6, equations (10)–(11). -/
theorem enumeratesDyadicCellComplexityFiber (A : Set ℕ)
    (bound n : ℕ) (w : BitString) :
    EnumeratesDyadicFamily (dyadicCellComplexityRelationPacked A)
      n (pairCode (natBits bound) w)
      (dyadicCellComplexityFiber A bound n w) := by
  classical
  refine enumeratesDyadicFamily_of_complexity A bound n w
    (dyadicCellComplexityFiber A bound n w) ?_
  · intro z
    have hbound : decodeBits (natBits bound) = bound :=
      decodeBits_natBits bound
    have hn : decodeBits (natBits n) = n := decodeBits_natBits n
    simp only [dyadicCellComplexityRelationPacked, decodeFirst_pairCode,
      decodeSecond_pairCode, hbound, hn, dyadicCellComplexityRelation]
    constructor
    · rintro ⟨Q, rfl, hQ, hK⟩
      exact Finset.mem_image.mpr
        ⟨Q, (mem_dyadicCellComplexityFiber A bound n w Q).mpr ⟨hQ, hK⟩, rfl⟩
    · intro hz
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hQnorm, hK⟩ :=
        (mem_dyadicCellComplexityFiber A bound n w Q).mp hQ
      exact ⟨Q, rfl, hQnorm, hK⟩

/-- Every cell in a complexity fiber has a cardinality description conditional
on the packed threshold and advice, with one constant for all thresholds,
scales, advice strings, and cells.
Csörnyei–Stull, p. 6, equations (10)–(11). -/
theorem dyadicCellComplexityRelation_cardinality (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (bound n : ℕ) (w : BitString) (Q : DyadicCellCode),
        Q ∈ dyadicCellComplexityFiber A bound n w →
        (oraclePrefixComplexityNat A (dyadicCellWord n Q)
          (pairCode (natBits bound) w) : ℝ) ≤
          Real.logb 2 ((dyadicCellComplexityFiber A bound n w).card : ℝ) +
            4 * Real.logb 2 ((n : ℝ) + 2) + c := by
  obtain ⟨c, hc0, hc⟩ := dyadicCell_conditional_cardinality A
    (dyadicCellComplexityRelationPacked A)
    (dyadicCellComplexityRelation_uniformlyRE A)
  refine ⟨c, hc0, ?_⟩
  intro bound n w Q hQ
  apply hc n (pairCode (natBits bound) w)
    (dyadicCellComplexityFiber A bound n w) Q
  · intro T hT
    exact ((mem_dyadicCellComplexityFiber A bound n w T).mp hT).1
  · exact enumeratesDyadicCellComplexityFiber A bound n w
  · exact hQ

end Kolmogorov.PointToSet
