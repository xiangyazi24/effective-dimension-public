/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Projections.DyadicCellSemidecision
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform enumeration and cardinality of dyadic profiles

A single relative procedure enumerates every complexity fiber. A single
cardinality constant applies to every finite profile of scales and
thresholds. Numerals and the number of fields are framed explicitly.

Reference: Csörnyei–Stull, Proposition 3.4 and equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- One relative semidecision procedure and one cardinality constant work
for all thresholds, scales, advice strings, and complexity fibers.
Csörnyei–Stull, Proposition 3.4 and equations (10)–(11). -/
theorem dyadicCellComplexityFiber_uniform (A : Set ℕ) :
    ∃ f : BitString × BitString →. ℕ, ∃ c : ℝ,
      PartrecIn {charOracle A} f ∧ 0 ≤ c ∧
      (∀ a z : BitString,
        dyadicCellComplexityRelationPacked A a z ↔ (f (a, z)).Dom) ∧
      ∀ (bound n : ℕ) (w : BitString),
        IsNormalizedDyadicFamily n
          (dyadicCellComplexityFiber A bound n w) ∧
        EnumeratesDyadicFamily (dyadicCellComplexityRelationPacked A)
          n (pairCode (natBits bound) w)
          (dyadicCellComplexityFiber A bound n w) ∧
        ∀ Q : DyadicCellCode,
          Q ∈ dyadicCellComplexityFiber A bound n w →
          (oraclePrefixComplexityNat A (dyadicCellWord n Q)
            (pairCode (natBits bound) w) : ℝ) ≤
            Real.logb 2
              ((dyadicCellComplexityFiber A bound n w).card : ℝ) +
              4 * Real.logb 2 ((n : ℝ) + 2) + c := by
  obtain ⟨f, hf, hdom⟩ :=
    dyadicCellComplexityRelation_semidecisionExistence A
  obtain ⟨c, hc0, hc⟩ := dyadicCellComplexityRelation_cardinality A
  refine ⟨f, c, hf, hc0, hdom, ?_⟩
  intro bound n w
  refine ⟨?_, enumeratesDyadicCellComplexityFiber A bound n w,
    hc bound n w⟩
  intro Q hQ
  exact ((mem_dyadicCellComplexityFiber A bound n w Q).mp hQ).1

private theorem dyadicScaleLog_one_le (n : ℕ) :
    1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
  calc
    1 = Real.logb 2 2 :=
      (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((n : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

private theorem dyadicNumeral_length_le
    (B : ℝ) (hB : 0 ≤ B) (n m : ℕ)
    (hm : (m : ℝ) ≤ B * ((n : ℝ) + 2)) :
    ((natBits m).length : ℝ) ≤
      Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) + 1 := by
  have hbits :
      ((natBits m).length : ℝ) ≤
        Real.logb 2 ((m : ℝ) + 1) + 1 :=
    length_bits_le_logb_add_one m
  have hn : 1 ≤ (n : ℝ) + 2 := by
    linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hlog :
      Real.logb 2 ((m : ℝ) + 1) ≤
        Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) := by
    calc
      Real.logb 2 ((m : ℝ) + 1) ≤
          Real.logb 2 ((B + 1) * ((n : ℝ) + 2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        nlinarith only [hm, hn]
      _ = Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_mul (by positivity) (by positivity)
  linarith only [hbits, hlog]

/-- Normalized dyadic cell words have one linear conditional complexity
bound for all scales, addresses, and advice. Its coefficient is at
least one, so scales and complexity thresholds can share that bound.
Csörnyei–Stull, Proposition 3.4, complexity-bounded cell enumeration. -/
theorem dyadicCell_conditional_complexity_linear (A : Set ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (n : ℕ) (Q : DyadicCellCode) (w : BitString),
        (∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n) →
        (oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) ≤
          B * ((n : ℝ) + 2) := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨25 + max c 0, ?_, ?_⟩
  · have hmax0 : 0 ≤ max c 0 := le_max_right _ _
    linarith only [hmax0]
  intro n Q w hQ
  have hlen :
      ((dyadicCellWord n Q).length : ℝ) ≤ 5 * (n : ℝ) + 2 := by
    exact_mod_cast dyadicCellWord_length n Q hQ
  have hlen0 :
      (0 : ℝ) ≤ ((dyadicCellWord n Q).length : ℝ) :=
    Nat.cast_nonneg _
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos
      (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog :
      Real.logb 2 (((dyadicCellWord n Q).length : ℝ) + 1) ≤
        2 * ((dyadicCellWord n Q).length : ℝ) := by
    have hnatural := Real.log_le_sub_one_of_pos
      (show 0 < ((dyadicCellWord n Q).length : ℝ) + 1 by positivity)
    have hprod := mul_nonneg hlen0
      (show 0 ≤ 2 * Real.log 2 - 1 by
        linarith only [htwoLower])
    rw [Real.logb]
    apply (div_le_iff₀ htwo).mpr
    nlinarith only [hnatural, hprod]
  have hliteral := hc (dyadicCellWord n Q) w
  have hmax : c ≤ max c 0 := le_max_left _ _
  have hmax0 : 0 ≤ max c 0 := le_max_right _ _
  have hprod :=
    mul_nonneg hmax0
      (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
  nlinarith only [hliteral, hlog, hlen, hmax, hmax0, hprod]

/-- A cell in an enumerable normalized family forces an exponential
cardinality lower bound. The constant precedes precision, advice,
family, and cell. Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicCell_cardinality_lower
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (w : BitString)
        (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n w P → Q ∈ P →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              c * Real.logb 2 ((n : ℝ) + 2) - (w.length : ℝ)) ≤
          (P.card : ℝ) := by
  obtain ⟨a, ha0, ha⟩ := dyadicCell_plain_cardinality A R hR
  refine ⟨6 + a, by positivity, ?_⟩
  intro n w P Q hP hE hQ
  have hcode := ha n w P Q hP hE hQ
  have hL := dyadicScaleLog_one_le n
  have habsorb := mul_nonneg ha0 (sub_nonneg.mpr hL)
  have hcard : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨Q, hQ⟩)
  apply (Real.le_logb_iff_rpow_le (by norm_num) hcard).mp
  nlinarith only [hcode, habsorb]

/-- Removing a scale or threshold from the advice charges its binary
length twice and its framing separator once. The same constant works
for every numeral. Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicCell_cardinality_lower_packed
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n m : ℕ) (w : BitString)
        (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n (pairCode (natBits m) w) P →
        Q ∈ P →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              c * Real.logb 2 ((n : ℝ) + 2) -
              (2 * ((natBits m).length : ℝ) + 1) -
              (w.length : ℝ)) ≤ (P.card : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := dyadicCell_cardinality_lower A R hR
  refine ⟨c, hc0, ?_⟩
  intro n m w P Q hP hE hQ
  have hcard := hc n (pairCode (natBits m) w) P Q hP hE hQ
  have hlength :
      ((pairCode (natBits m) w).length : ℝ) =
        2 * ((natBits m).length : ℝ) + 1 + (w.length : ℝ) := by
    simp only [length_pairCode, Nat.cast_add, Nat.cast_one]
    ring
  rw [hlength] at hcard
  apply le_trans ?_ hcard
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

/-- A linearly bounded scale or threshold in the enumeration advice
contributes to one common logarithmic loss, uniformly in every
precision, numeral, advice, family, and member.
Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicCell_cardinality_lower_of_linear_numeral
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n m : ℕ) (w : BitString)
        (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        (m : ℝ) ≤ B * ((n : ℝ) + 2) →
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n (pairCode (natBits m) w) P →
        Q ∈ P →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              c * Real.logb 2 ((n : ℝ) + 2) - (w.length : ℝ)) ≤
          (P.card : ℝ) := by
  obtain ⟨a, ha0, ha⟩ := dyadicCell_cardinality_lower_packed A R hR
  have hlogB : 0 ≤ Real.logb 2 (B + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hB])
  refine ⟨a + 2 * Real.logb 2 (B + 1) + 5, by positivity, ?_⟩
  intro n m w P Q hm hP hE hQ
  have hbits := dyadicNumeral_length_le B hB n m hm
  have hL := dyadicScaleLog_one_le n
  have habsorb :=
    mul_nonneg
      (show 0 ≤ 2 * Real.logb 2 (B + 1) + 3 by
        linarith only [hlogB])
      (sub_nonneg.mpr hL)
  apply le_trans ?_ (ha n m w P Q hP hE hQ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [hbits, habsorb]

/-- The complexity fiber has the unconditional cardinality lower bound
with its threshold cost absorbed under an explicit linear bound.
One constant covers all thresholds, precisions, advice, and cells.
Csörnyei–Stull, Proposition 3.4 and equations (10)–(11). -/
theorem dyadicCellComplexityFiber_cardinality_lower
    (A : Set ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (bound n : ℕ) (w : BitString) (Q : DyadicCellCode),
        (bound : ℝ) ≤ B * ((n : ℝ) + 2) →
        Q ∈ dyadicCellComplexityFiber A bound n w →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              c * Real.logb 2 ((n : ℝ) + 2) - (w.length : ℝ)) ≤
          ((dyadicCellComplexityFiber A bound n w).card : ℝ) := by
  obtain ⟨c, hc0, hc⟩ :=
    dyadicCell_cardinality_lower_of_linear_numeral A
      (dyadicCellComplexityRelationPacked A)
      (dyadicCellComplexityRelation_uniformlyRE A) B hB
  refine ⟨c, hc0, ?_⟩
  intro bound n w Q hbound hQ
  apply hc n bound w (dyadicCellComplexityFiber A bound n w) Q hbound
  · intro T hT
    exact ((mem_dyadicCellComplexityFiber A bound n w T).mp hT).1
  · exact enumeratesDyadicCellComplexityFiber A bound n w
  · exact hQ

/-- A length-tagged list of scale and threshold numerals preceding the
family advice. Csörnyei–Stull, Proposition 3.4, finite profiles. -/
def dyadicProfileAdvice (L : List ℕ) (w : BitString) : BitString :=
  pairCode (natBits L.length)
    (L.foldr (fun m v => pairCode (natBits m) v) w)

/-- The profile pays exactly for the list-length header, each framed
numeral, and the original advice.
Csörnyei–Stull, Proposition 3.4, finite profiles. -/
theorem dyadicProfileAdvice_length (L : List ℕ) (w : BitString) :
    (dyadicProfileAdvice L w).length =
      w.length + 2 * (L.map (fun m => (natBits m).length)).sum +
        L.length + 2 * (natBits L.length).length + 1 := by
  have hfold : ∀ K : List ℕ,
      (K.foldr (fun m v => pairCode (natBits m) v) w).length =
        w.length + 2 * (K.map (fun m => (natBits m).length)).sum +
          K.length := by
    intro K
    induction K with
    | nil => simp
    | cons m K ih =>
        simp only [List.foldr_cons, length_pairCode, List.map_cons,
          List.sum_cons, List.length_cons]
        rw [ih]
        omega
  unfold dyadicProfileAdvice
  rw [length_pairCode, hfold]
  omega

/-- A profile needs twice the total binary numeral length, at most
three additional bits per numeral, and one separator, besides its
original advice. Csörnyei–Stull, Proposition 3.4, finite profiles. -/
theorem dyadicProfileAdvice_length_le (L : List ℕ) (w : BitString) :
    (dyadicProfileAdvice L w).length ≤
      w.length + 2 * (L.map (fun m => (natBits m).length)).sum +
        3 * L.length + 1 := by
  rw [dyadicProfileAdvice_length]
  have h : (natBits L.length).length ≤ L.length :=
    length_natBits_le L.length
  omega

private theorem dyadicProfileAdvice_length_log
    (B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (L : List ℕ) (w : BitString)
    (hL : ∀ m ∈ L, (m : ℝ) ≤ B * ((n : ℝ) + 2)) :
    ((dyadicProfileAdvice L w).length : ℝ) ≤
      (w.length : ℝ) + ((L.length : ℝ) + 1) *
        (2 * Real.logb 2 (B + 1) + 7) *
          Real.logb 2 ((n : ℝ) + 2) := by
  have hsum : ∀ K : List ℕ,
      (∀ m ∈ K, (m : ℝ) ≤ B * ((n : ℝ) + 2)) →
      ((K.map (fun m => (natBits m).length)).sum : ℝ) ≤
        (K.length : ℝ) *
          (Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) + 1) := by
    intro K
    induction K with
    | nil =>
        intro hK
        simp
    | cons m K ih =>
        intro hK
        have hm := dyadicNumeral_length_le B hB n m
          (hK m (by simp))
        have ht := ih (fun v hv => hK v (List.mem_cons_of_mem m hv))
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        nlinarith only [hm, ht]
  have hsumL := hsum L hL
  have hlength :
      ((dyadicProfileAdvice L w).length : ℝ) ≤
        (w.length : ℝ) +
          2 * ((L.map (fun m => (natBits m).length)).sum : ℝ) +
          3 * (L.length : ℝ) + 1 := by
    exact_mod_cast dyadicProfileAdvice_length_le L w
  have hlog := dyadicScaleLog_one_le n
  have hlogB : 0 ≤ Real.logb 2 (B + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hB])
  have habsorb :=
    mul_nonneg
      (show 0 ≤ (2 * Real.logb 2 (B + 1) + 5) * (L.length : ℝ) by
        positivity)
      (sub_nonneg.mpr hlog)
  have htail := mul_nonneg hlogB (le_trans zero_le_one hlog)
  nlinarith only [hlength, hsumL, habsorb, htail, hlog]

/-- All scale and threshold costs in a finite profile are charged in
one cardinality inequality, with one constant for every list.
Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicCell_cardinality_lower_profile
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (L : List ℕ) (w : BitString)
        (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n (dyadicProfileAdvice L w) P →
        Q ∈ P →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              2 * ((L.map (fun m => (natBits m).length)).sum : ℝ) -
              3 * (L.length : ℝ) - 1 -
              c * Real.logb 2 ((n : ℝ) + 2) - (w.length : ℝ)) ≤
          (P.card : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := dyadicCell_cardinality_lower A R hR
  refine ⟨c, hc0, ?_⟩
  intro n L w P Q hP hE hQ
  have hlength :
      ((dyadicProfileAdvice L w).length : ℝ) ≤
        (w.length : ℝ) +
          2 * ((L.map (fun m => (natBits m).length)).sum : ℝ) +
          3 * (L.length : ℝ) + 1 := by
    exact_mod_cast dyadicProfileAdvice_length_le L w
  apply le_trans ?_ (hc n (dyadicProfileAdvice L w) P Q hP hE hQ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hlength]

/-- Every linearly bounded profile has a logarithmic loss proportional
to its number of fields. The constant is chosen before the profile,
precision, advice, family, and member.
Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicCell_cardinality_lower_of_linear_profile
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (L : List ℕ) (w : BitString)
        (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        (∀ m ∈ L, (m : ℝ) ≤ B * ((n : ℝ) + 2)) →
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n (dyadicProfileAdvice L w) P →
        Q ∈ P →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              ((L.length : ℝ) + 1) * c *
                Real.logb 2 ((n : ℝ) + 2) - (w.length : ℝ)) ≤
          (P.card : ℝ) := by
  obtain ⟨a, ha0, ha⟩ := dyadicCell_cardinality_lower A R hR
  have hlogB : 0 ≤ Real.logb 2 (B + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hB])
  refine ⟨a + 2 * Real.logb 2 (B + 1) + 7, by positivity, ?_⟩
  intro n L w P Q hL hP hE hQ
  have hlength := dyadicProfileAdvice_length_log B hB n L w hL
  have hproduct : 0 ≤ (L.length : ℝ) * a :=
    mul_nonneg (Nat.cast_nonneg L.length) ha0
  have hcoeff : a ≤ ((L.length : ℝ) + 1) * a := by
    nlinarith only [hproduct]
  have hcost := mul_le_mul_of_nonneg_right hcoeff
    (le_trans zero_le_one (dyadicScaleLog_one_le n))
  apply le_trans ?_ (ha n (dyadicProfileAdvice L w) P Q hP hE hQ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [hlength, hcost]

/-- A bounded number of fields per selected scale gives the
inverse-epsilon logarithmic loss with a single coefficient. The
statement allows every positive epsilon; the coefficient accounts for
the ceiling without imposing an upper bound on epsilon.
Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicCell_cardinality_lower_of_sparse_profile
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R)
    (B : ℝ) (hB : 0 ≤ B) (J : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (L : List ℕ) (w : BitString)
        (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        L.length ≤ J * (⌈ε⁻¹⌉₊ + 1) →
        (∀ m ∈ L, (m : ℝ) ≤ B * ((n : ℝ) + 2)) →
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n (dyadicProfileAdvice L w) P →
        Q ∈ P →
        (2 : ℝ) ^
            ((oracleComplexity A (dyadicCellWord n Q) : ℝ) -
              (c / ε) * Real.logb 2 ((n : ℝ) + 2) -
              (w.length : ℝ)) ≤ (P.card : ℝ) := by
  obtain ⟨C, hC0, hC⟩ :=
    dyadicCell_cardinality_lower_of_linear_profile A R hR B hB
  refine ⟨((J : ℝ) + (2 * (J : ℝ) + 1) * ε) * C,
    by positivity, ?_⟩
  intro n L w P Q hcount hL hP hE hQ
  have hcountR :
      (L.length : ℝ) ≤ (J : ℝ) * ((⌈ε⁻¹⌉₊ : ℝ) + 1) := by
    exact_mod_cast hcount
  have hceil : (⌈ε⁻¹⌉₊ : ℝ) ≤ ε⁻¹ + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ ε⁻¹ by positivity)).le
  have hceilJ := mul_le_mul_of_nonneg_left hceil
    (Nat.cast_nonneg J : (0 : ℝ) ≤ (J : ℝ))
  have hlen : (L.length : ℝ) + 1 ≤
      (J : ℝ) * (ε⁻¹ + 2) + 1 := by
    nlinarith only [hcountR, hceilJ]
  have htimes := mul_le_mul_of_nonneg_right hlen hε.le
  have heq :
      ((J : ℝ) * (ε⁻¹ + 2) + 1) * ε =
        (J : ℝ) + (2 * (J : ℝ) + 1) * ε := by
    calc
      ((J : ℝ) * (ε⁻¹ + 2) + 1) * ε =
          (J : ℝ) * (ε⁻¹ * ε) + (2 * (J : ℝ) + 1) * ε := by
            ring
      _ = (J : ℝ) + (2 * (J : ℝ) + 1) * ε := by
        rw [inv_mul_cancel₀ (ne_of_gt hε), mul_one]
  rw [heq] at htimes
  have hcoeff : ((L.length : ℝ) + 1) * C ≤
      (((J : ℝ) + (2 * (J : ℝ) + 1) * ε) * C) / ε := by
    apply (le_div_iff₀ hε).mpr
    have hmul := mul_le_mul_of_nonneg_right htimes hC0
    nlinarith only [hmul]
  have hcost := mul_le_mul_of_nonneg_right hcoeff
    (le_trans zero_le_one (dyadicScaleLog_one_le n))
  apply le_trans ?_ (hC n L w P Q hL hP hE hQ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hcost]

/-- The tail complexity lower bound of a point gives both the
point-complexity and linear-exponent cardinality estimates for every
correctly enumerated selected family. One coefficient and one tail
threshold precede precision, profile, advice, and family.
Csörnyei–Stull, Proposition 3.4 and equation (11). -/
theorem dyadicPrecision_cardinality_lower_of_complexity_tail
    (A : Set ℕ) (z : PlanePoint)
    (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R)
    (B : ℝ) (hB : 0 ≤ B) (J : ℕ)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (hdim : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      t * (n : ℝ) ≤
        (oracleComplexity A
          (dyadicCellWord n (FrostmanDyadic.coord n z)) : ℝ)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ (L : List ℕ) (w : BitString)
        (P : Finset DyadicCellCode),
        L.length ≤ J * (⌈ε⁻¹⌉₊ + 1) →
        (∀ m ∈ L, (m : ℝ) ≤ B * ((n : ℝ) + 2)) →
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n (dyadicProfileAdvice L w) P →
        FrostmanDyadic.coord n z ∈ P →
        ((2 : ℝ) ^
            ((oracleComplexity A
                (dyadicCellWord n (FrostmanDyadic.coord n z)) : ℝ) -
              (c / ε) * Real.logb 2 ((n : ℝ) + 2) -
              (w.length : ℝ)) ≤ (P.card : ℝ)) ∧
        ((2 : ℝ) ^
            (t * (n : ℝ) -
              (c / ε) * Real.logb 2 ((n : ℝ) + 2) -
              (w.length : ℝ)) ≤ (P.card : ℝ)) := by
  obtain ⟨c, hc0, hc⟩ :=
    dyadicCell_cardinality_lower_of_sparse_profile A R hR B hB J ε hε
  obtain ⟨N, hN⟩ := hdim
  refine ⟨c, hc0, N, ?_⟩
  intro n hn L w P hcount hL hP hE hz
  have hcard :=
    hc n L w P (FrostmanDyadic.coord n z) hcount hL hP hE hz
  refine ⟨hcard, ?_⟩
  apply le_trans ?_ hcard
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hcomplexity := hN n hn
  linarith only [hcomplexity]

end Kolmogorov.PointToSet
