/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyGale
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.Oracle.KraftChaitin
import KolmogorovMathlib.Entropy.Codes.Alphabet
import KolmogorovMathlib.PointToSet.Dynamics.BowenBalls
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Enumerable Billingsley coding domains and upper costs

A constructive Billingsley capital supplies a relatively enumerable
positive-capital word domain. Its image under the fixed-width
alphabet encoding is the binary coding domain. Rational upper cuts
for an information-and-length cost transport to that domain.

Lutz–Mayordomo (2008), Section 3 and Theorem 4.1;
Mayordomo (2002), effective coding argument.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

noncomputable section

/-- Binary codes of finite words of capital greater than one.
Lutz–Mayordomo (2008), Theorem 4.1. -/
def billingsleyWordCodeDomain {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) (x : BitString) : Prop :=
  ∃ w : List (Fin k),
    (1 : ℝ≥0∞) < d w ∧ wordBits (Fin k) w = x

/-- Membership in the binary coding domain is equivalent to the
word-existence description. Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyWordCodeDomain_iff {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) (x : BitString) :
    billingsleyWordCodeDomain d x ↔
      ∃ w : List (Fin k),
        x = wordBits (Fin k) w ∧ (1 : ℝ≥0∞) < d w := by
  constructor
  · rintro ⟨w, hd, hx⟩
    exact ⟨w, hx.symm, hd⟩
  · rintro ⟨w, hx, hd⟩
    exact ⟨w, hd, hx.symm⟩

/-- A constructive capital has an enumerable strict rational
lower cut at one, without a decision procedure for the domain.
Lutz–Mayordomo (2008), constructive supergales. -/
theorem billingsleyActiveWords_isREIn {k : ℕ}
    (A : Set ℕ) (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyConstructiveIn A d) :
    IsREIn A (fun w : List (Fin k) => (1 : ℝ≥0∞) < d w) := by
  have hMap : Computable
      (fun w : List (Fin k) => (w, (1 : ℚ))) :=
    (Computable.id : Computable
      (fun w : List (Fin k) => w)).pair (Computable.const (1 : ℚ))
  have hCut : IsREIn A
      (fun w : List (Fin k) => (1 : ℝ) < (d w).toReal) := by
    have hLower : IsREIn A
        (fun wq : List (Fin k) × ℚ =>
          (wq.2 : ℝ) < (d wq.1).toReal) := hd.2
    have h := hLower.comp hMap.computableIn
    simpa only [Rat.cast_one] using h
  have hEq (w : List (Fin k)) :
      (1 : ℝ) < (d w).toReal ↔ (1 : ℝ≥0∞) < d w := by
    have h :=
      ENNReal.ofReal_lt_iff_lt_toReal
        (by norm_num : (0 : ℝ) ≤ 1) (hd.1 w)
    simpa using h.symm
  simpa only [hEq] using hCut

/-- The effective image of the active-word enumeration is the
binary code domain. Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyWordCodeDomain_isREIn {k : ℕ}
    (A : Set ℕ) (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyConstructiveIn A d)
    (hCode : Computable (wordBits (Fin k))) :
    IsREIn A (billingsleyWordCodeDomain d) := by
  exact (billingsleyActiveWords_isREIn A d hd).image hCode

/-- The finite word represented by a bit string in the range of
the fixed-width encoding. Lutz–Mayordomo (2008), Section 3. -/
def billingsleyWordCodeDecode (k : ℕ) (x : BitString) :
    List (Fin k) := by
  classical
  exact if h : ∃ w : List (Fin k), wordBits (Fin k) w = x then
    Classical.choose h
  else []

/-- The fixed-width alphabet decoder is a left inverse of
wordBits. Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyWordCodeDecode_wordBits
    (k : ℕ) (w : List (Fin k)) :
    billingsleyWordCodeDecode k (wordBits (Fin k) w) = w := by
  classical
  have h : ∃ v : List (Fin k),
      wordBits (Fin k) v = wordBits (Fin k) w := ⟨w, rfl⟩
  simp only [billingsleyWordCodeDecode, dite_eq_left h]
  exact (kAryWordBits_injective k) (Classical.choose_spec h)

/-- The rationally weighted Billingsley information and the
binary header length of the word's order.
Lutz–Mayordomo (2008), Theorem 4.1, coding cost. -/
def billingsleyWordCodingCost {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (lengthCode : ℕ → BitString) (w : List (Fin k)) : ℝ :=
  (s : ℝ) * billingsleyInformation π w +
    ((lengthCode w.length).length : ℝ)

/-- The cost of a valid binary code is the cost of its unique
finite-word preimage. Lutz–Mayordomo (2008), Theorem 4.1. -/
def billingsleyEncodedWordCost {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (lengthCode : ℕ → BitString)
    (d : List (Fin k) → ℝ≥0∞)
    (x : Subtype (billingsleyWordCodeDomain d)) : ℝ :=
  billingsleyWordCodingCost π s lengthCode
    (billingsleyWordCodeDecode k x.val)

/-- Strict rational upper bounds on information and a computable
length header give enumerable strict upper bounds on their
weighted sum. Lutz–Mayordomo (2008), effective coding. -/
theorem billingsleyWordCodingCost_upperCut {k : ℕ}
    (A : Set ℕ) (π : BillingsleyProbability k)
    (s : ℚ) (hs : 0 < s)
    (lengthCode : ℕ → BitString)
    (hLength : Computable
      (fun n : ℕ => (lengthCode n).length))
    (hInformation : IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        billingsleyInformation π wq.1 < (wq.2 : ℝ))) :
    IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        billingsleyWordCodingCost π s lengthCode wq.1 <
          (wq.2 : ℝ)) := by
  have hLengthWords : Computable
      (fun w : List (Fin k) => (lengthCode w.length).length) := by
    have h := hLength.comp (Primrec.list_length (α := Fin k)).to_comp
    exact h.of_eq fun _ => rfl
  have hLengthRat : Computable
      (fun w : List (Fin k) =>
        ((lengthCode w.length).length : ℚ)) := by
    have h := computable_nat_to_rat.comp hLengthWords
    exact h.of_eq fun _ => rfl
  have hFirst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1) := Computable.fst
  have hSecond : Computable
      (fun wq : List (Fin k) × ℚ => wq.2) := Computable.snd
  have hLengthPair := hLengthRat.comp hFirst
  have hSub := computable₂_ratSub.comp hSecond hLengthPair
  have hMultiply :=
    computable₂_ratMul.comp hSub (Computable.const s⁻¹)
  have hMap := hFirst.pair hMultiply
  have hCut : IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        billingsleyInformation π wq.1 <
          (((wq.2 -
            ((lengthCode wq.1.length).length : ℚ)) * s⁻¹ : ℚ) : ℝ)) := by
    simpa only [] using hInformation.comp hMap.computableIn
  have hsReal : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hEq (wq : List (Fin k) × ℚ) :
      (billingsleyInformation π wq.1 <
        (((wq.2 -
          ((lengthCode wq.1.length).length : ℚ)) * s⁻¹ : ℚ) : ℝ)) ↔
        billingsleyWordCodingCost π s lengthCode wq.1 <
          (wq.2 : ℝ) := by
    simp only [billingsleyWordCodingCost, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast]
    rw [← div_eq_mul_inv, lt_div_iff₀ hsReal]
    constructor <;> intro h <;> nlinarith only [h]
  simpa only [hEq] using hCut

/-- An oracle-computable real information family has enumerable
strict rational upper cuts. Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyWordInformation_upperCut {k : ℕ}
    (A : Set ℕ) (π : BillingsleyProbability k)
    (hInformation :
      IsComputableRealFamilyIn A (billingsleyInformation π)) :
    IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        billingsleyInformation π wq.1 < (wq.2 : ℝ)) := by
  exact birkhoff_computableIn_lt A (billingsleyInformation π) hInformation

/-- The rational upper-cut relation on binary codes records
a positive-capital word and a strict upper cost bound.
Lutz–Mayordomo (2008), Theorem 4.1. -/
def billingsleyCodeUpperRelation {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (lengthCode : ℕ → BitString)
    (d : List (Fin k) → ℝ≥0∞)
    (xq : BitString × ℚ) : Prop :=
  ∃ w : List (Fin k),
    (1 : ℝ≥0∞) < d w ∧
    wordBits (Fin k) w = xq.1 ∧
    billingsleyWordCodingCost π s lengthCode w < (xq.2 : ℝ)

/-- The combined code relation is enumerable by intersecting
the active-word and strict cost cuts, then applying the
computable word encoding. Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyCodeUpperRelation_isREIn {k : ℕ}
    (A : Set ℕ) (π : BillingsleyProbability k) (s : ℚ)
    (lengthCode : ℕ → BitString)
    (d : List (Fin k) → ℝ≥0∞)
    (hActive : IsREIn A
      (fun w : List (Fin k) => (1 : ℝ≥0∞) < d w))
    (hCost : IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        billingsleyWordCodingCost π s lengthCode wq.1 <
          (wq.2 : ℝ)))
    (hCode : Computable (wordBits (Fin k))) :
    IsREIn A (billingsleyCodeUpperRelation π s lengthCode d) := by
  let E : List (Fin k) × ℚ → Prop := fun wq =>
    (1 : ℝ≥0∞) < d wq.1 ∧
      billingsleyWordCodingCost π s lengthCode wq.1 < (wq.2 : ℝ)
  have hE : IsREIn A E :=
    (hActive.comp (Computable.fst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1)).computableIn).and hCost
  have hFirst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1) := Computable.fst
  have hSecond : Computable
      (fun wq : List (Fin k) × ℚ => wq.2) := Computable.snd
  have hCodeOnPair := hCode.comp hFirst
  have hMap := hCodeOnPair.pair hSecond
  have hImage := hE.image hMap
  have hEq (xq : BitString × ℚ) :
      (∃ wq : List (Fin k) × ℚ,
        E wq ∧ (wordBits (Fin k) wq.1, wq.2) = xq) ↔
        billingsleyCodeUpperRelation π s lengthCode d xq := by
    constructor
    · rintro ⟨⟨w, q⟩, ⟨hw, hcost⟩, hpair⟩
      have hx : wordBits (Fin k) w = xq.1 :=
        congrArg Prod.fst hpair
      have hq : q = xq.2 := congrArg Prod.snd hpair
      exact ⟨w, hw, hx, by simpa only [hq] using hcost⟩
    · rintro ⟨w, hw, hx, hcost⟩
      exact ⟨(w, xq.2), ⟨hw, hcost⟩, Prod.ext hx rfl⟩
  have hFunctions :
      (fun xq : BitString × ℚ =>
        ∃ wq : List (Fin k) × ℚ,
          E wq ∧ (wordBits (Fin k) wq.1, wq.2) = xq) =
        billingsleyCodeUpperRelation π s lengthCode d := by
    funext xq
    exact propext (hEq xq)
  change IsREIn A
      (fun xq : BitString × ℚ =>
        ∃ wq : List (Fin k) × ℚ,
          E wq ∧ (wordBits (Fin k) wq.1, wq.2) = xq)
    at hImage
  rw [hFunctions] at hImage
  exact hImage

/-- On the binary code domain, information plus header length
is upper semicomputable when its finite-word information family
and the encoder are computable. Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyEncodedWordCost_upperSemicomputable {k : ℕ}
    (A : Set ℕ) (π : BillingsleyProbability k)
    (s : ℚ) (hs : 0 < s)
    (lengthCode : ℕ → BitString)
    (hLength : Computable
      (fun n : ℕ => (lengthCode n).length))
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyConstructiveIn A d)
    (hCode : Computable (wordBits (Fin k)))
    (hInformation : IsComputableRealFamilyIn A
      (billingsleyInformation π)) :
    IsUpperSemicomputableOnIn A
      (billingsleyWordCodeDomain d)
      (billingsleyEncodedWordCost π s lengthCode d) := by
  have hActive := billingsleyActiveWords_isREIn A d hd
  have hInformationCut :=
    billingsleyWordInformation_upperCut A π hInformation
  have hCost :=
    billingsleyWordCodingCost_upperCut A π s hs
      lengthCode hLength hInformationCut
  have hU :=
    billingsleyCodeUpperRelation_isREIn A π s lengthCode d
      hActive hCost hCode
  refine ⟨billingsleyCodeUpperRelation π s lengthCode d,
    hU, ?_, ?_⟩
  · intro x q hxq
    obtain ⟨w, hw, hx, hcost⟩ := hxq
    have hmem : billingsleyWordCodeDomain d x :=
      ⟨w, hw, hx⟩
    refine ⟨hmem, ?_⟩
    change billingsleyWordCodingCost π s lengthCode
      (billingsleyWordCodeDecode k x) < (q : ℝ)
    simp only at hx
    rw [← hx, billingsleyWordCodeDecode_wordBits]
    exact hcost
  · intro x ε hε
    obtain ⟨w, hw, hx⟩ := x.property
    obtain ⟨q, hlow, hhigh⟩ :=
      exists_rat_btwn
        (lt_add_of_pos_right
          (billingsleyWordCodingCost π s lengthCode w) hε)
    refine ⟨q, ⟨w, hw, hx, hlow⟩, ?_⟩
    have hDecode :
        billingsleyWordCodeDecode k x.val = w := by
      rw [← hx, billingsleyWordCodeDecode_wordBits]
    simpa only [billingsleyEncodedWordCost, hDecode] using hhigh

/-- Finite exponential mass of the upper-semicomputable
coding cost yields one oracle-prefix description constant.
Lutz–Mayordomo (2008), Theorem 4.1; Kraft–Chaitin coding. -/
theorem billingsleyEncodedWordCost_oracle_bound {k : ℕ}
    (A : Set ℕ) (π : BillingsleyProbability k) (s : ℚ)
    (lengthCode : ℕ → BitString)
    (d : List (Fin k) → ℝ≥0∞)
    (hUpper : IsUpperSemicomputableOnIn A
      (billingsleyWordCodeDomain d)
      (billingsleyEncodedWordCost π s lengthCode d))
    (hMass :
      (∑' x : Subtype (billingsleyWordCodeDomain d),
        (2 : ℝ≥0∞) ^
          (-billingsleyEncodedWordCost π s lengthCode d x)) < ⊤) :
    ∃ c : ℕ,
      ∀ x : Subtype (billingsleyWordCodeDomain d),
        (oracleComplexity A x.val : ℝ) ≤
          billingsleyEncodedWordCost π s lengthCode d x + c := by
  exact oracle_coding_finite_mass A
    (billingsleyWordCodeDomain d)
    (billingsleyEncodedWordCost π s lengthCode d)
    hUpper _ le_rfl hMass

end

end Kolmogorov.PointToSet
