/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.PrecisionAddressCoding
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools
import KolmogorovMathlib.Foundation.PrimrecExtras
import KolmogorovMathlib.StoppingComplexity.RatComputableExtras
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card

/-!
# Finite precision-address enumeration

A rational witness for joint precision complexity determines a finite list
of nearby signed dyadic vectors.  The list is ordered by mixed-radix signed
numerators and filtered by an exact rational squared-distance comparison.
Every address-prefix dyadic point associated with a witness lies in this
list.  Its rank, encoded by the unary-delimited `pairCode (natBits e) []`,
therefore recovers both the signed integer-part word and the interleaved
fractional prefix with one additive prefix-complexity constant.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Lemma 4.4.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric
open scoped Computability ENNReal Topology BigOperators

noncomputable section

/-- The manuscript exponent `l`, chosen so that `sqrt n ≤ 2^l`.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressEnumerationShift (n : ℕ) : ℕ :=
  Nat.clog 2 n

/-- The numerator radius `2^l + 1` of the nearby signed-dyadic box.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressNumeratorRadius (n : ℕ) : ℕ :=
  2 ^ precisionAddressEnumerationShift n + 1

/-- The number `2^(l+1)+3` of possible signed numerators in one
coordinate.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressCoordinateCount (n : ℕ) : ℕ :=
  2 ^ (precisionAddressEnumerationShift n + 1) + 3

/-- The uniform bound `(2^(l+1)+3)^n` for the nearby dyadic set.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressCandidateCount (n : ℕ) : ℕ :=
  precisionAddressCoordinateCount n ^ n

/-- The one-coordinate count is twice the numerator radius plus one.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressCoordinateCount_eq
    (n : ℕ) :
    precisionAddressCoordinateCount n =
      2 * precisionAddressNumeratorRadius n + 1 := by
  unfold precisionAddressCoordinateCount precisionAddressNumeratorRadius
  rw [pow_succ]
  omega

private theorem precisionAddressCoordinateCount_pos (n : ℕ) :
    0 < precisionAddressCoordinateCount n := by
  unfold precisionAddressCoordinateCount
  positivity

/-- The chosen exponent dominates the Euclidean square-root factor.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddress_sqrt_le_shift (n : ℕ) :
    Real.sqrt n ≤ (2 : ℝ) ^ precisionAddressEnumerationShift n := by
  have hpow : (1 : ℝ) ≤
      (2 : ℝ) ^ precisionAddressEnumerationShift n :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hn : (n : ℝ) ≤
      (2 : ℝ) ^ precisionAddressEnumerationShift n := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n
  have hnonneg : 0 ≤
      (2 : ℝ) ^ precisionAddressEnumerationShift n := by positivity
  have hsq :
      (2 : ℝ) ^ precisionAddressEnumerationShift n ≤
        ((2 : ℝ) ^ precisionAddressEnumerationShift n) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hpow hnonneg
    nlinarith
  exact (Real.sqrt_le_iff).2 ⟨hnonneg, hn.trans hsq⟩

/-- The rational radius `(2^l+1)2^-r` used in the exact squared-distance
filter.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressNearbyRadius (n r : ℕ) : ℚ :=
  (precisionAddressNumeratorRadius n : ℚ) / (2 : ℚ) ^ r

/-- The rational nearby radius agrees with the manuscript real radius.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressNearbyRadius_cast (n r : ℕ) :
    (precisionAddressNearbyRadius n r : ℝ) =
      (precisionAddressNumeratorRadius n : ℝ) * dyadicRadius r := by
  unfold precisionAddressNearbyRadius dyadicRadius
  push_cast
  rw [div_eq_mul_inv, inv_pow]

private def rationalTruncation (q : ℚ) : ℤ :=
  if 0 ≤ q then (⌊q⌋₊ : ℤ) else -((⌊-q⌋₊ : ℕ) : ℤ)

private theorem rationalTruncation_bounds (q : ℚ) :
    ((rationalTruncation q : ℤ) : ℚ) - 1 < q ∧
      q < ((rationalTruncation q : ℤ) : ℚ) + 1 := by
  by_cases hq : 0 ≤ q
  · have hlo := Nat.floor_le hq
    have hhi := Nat.lt_floor_add_one q
    simp only [rationalTruncation, ite_eq_left hq]
    push_cast
    constructor <;> linarith
  · have hneg : 0 ≤ -q := by linarith
    have hlo := Nat.floor_le hneg
    have hhi := Nat.lt_floor_add_one (-q)
    simp only [rationalTruncation, ite_eq_right hq]
    push_cast
    constructor <;> linarith

/-- Signed integer-to-rational casting is computable.
Lutz--Mayordomo, Lemma 4.4. -/
theorem intCastRat_computable :
    Computable (fun z : ℤ => (z : ℚ)) := by
  refine computable_of_num_den
    (N := fun z : ℤ => z) (D := fun _ : ℤ => 1)
    Computable.id (Computable.const 1) (fun _ => by norm_num) ?_
  intro z
  simp

private theorem rationalTruncation_computable :
    Computable rationalTruncation := by
  have htest :=
    ComputableReals.primrec_ratLe.decide.to_comp.comp
      (Computable.const (0 : ℚ))
      (Computable.id : Computable (fun q : ℚ => q))
  have hfloor := primrec_rat_natFloor.to_comp
  have hpositive :=
    ComputableReals.primrec_natCastInt.to_comp.comp hfloor
  have hnegRat := computable₂_ratSub.comp
    (Computable.const (0 : ℚ))
    (Computable.id : Computable (fun q : ℚ => q))
  have hnegativeFloor := hfloor.comp hnegRat
  have hnegativeCast :=
    ComputableReals.primrec_natCastInt.to_comp.comp hnegativeFloor
  have hnegative := primrec_intNeg.to_comp.comp hnegativeCast
  have h := Computable.cond htest hpositive hnegative
  exact h.of_eq (fun q => by
    simp only [rationalTruncation, Bool.cond_decide, id_eq, zero_sub])

/-- The rational floor is the integral part of a signed truncation.
Lutz--Mayordomo, Lemma 4.4. -/
def rationalFloorInt (q : ℚ) : ℤ :=
  if q < (rationalTruncation q : ℚ) then
    rationalTruncation q - 1
  else
    rationalTruncation q

/-- This rational-floor algorithm agrees with the usual integer floor.
Lutz--Mayordomo, Lemma 4.4. -/
theorem rationalFloorInt_eq_floor (q : ℚ) :
    rationalFloorInt q = ⌊q⌋ := by
  obtain ⟨hlo, hhi⟩ := rationalTruncation_bounds q
  by_cases hq : q < (rationalTruncation q : ℚ)
  · unfold rationalFloorInt
    rw [ite_eq_left hq]
    symm
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa only [Int.cast_sub, Int.cast_one] using hlo.le
    · simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using hq
  · unfold rationalFloorInt
    rw [ite_eq_right hq]
    symm
    apply Int.floor_eq_iff.mpr
    exact ⟨not_lt.mp hq, hhi⟩

/-- The rational-floor algorithm is computable.
Lutz--Mayordomo, Lemma 4.4. -/
theorem rationalFloorInt_computable :
    Computable rationalFloorInt := by
  have htrunc := rationalTruncation_computable
  have hcast := intCastRat_computable.comp htrunc
  have htest :=
    ComputableReals.primrec_ratLt.decide.to_comp.comp
      (Computable.id : Computable (fun q : ℚ => q)) hcast
  have hminus := primrec_intSub.to_comp.comp htrunc
    (Computable.const (1 : ℤ))
  have h := Computable.cond htest hminus htrunc
  exact h.of_eq (fun q => by
    simp only [rationalFloorInt, Bool.cond_decide, id_eq])

/-- Decode a presentation index as its rational vector, substituting zero
for a malformed index.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressRationalVectorAtIndex
    (n i : ℕ) : Fin n → ℚ :=
  (@Encodable.decode (Fin n → ℚ)
    (@Primcodable.toEncodable _ _) i).getD 0

/-- Decoding presentation indices as rational vectors is computable.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressRationalVectorAtIndex_computable (n : ℕ) :
    Computable (precisionAddressRationalVectorAtIndex n) := by
  have h := Computable.option_getD Computable.decode
    (Computable.const (0 : Fin n → ℚ))
  exact h

/-- The decoded rational vector is exactly the center of the Euclidean
presentation at the same index.  Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressRationalVectorAtIndex_point
    (n i : ℕ) :
    rationalEuclideanPoint (precisionAddressRationalVectorAtIndex n i) =
      (euclideanPresentation n).ι i := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  funext j
  simp [precisionAddressRationalVectorAtIndex,
    rationalEuclideanPoint, euclideanPresentation]

/-- Squared rational Euclidean displacement used by the finite nearby
enumeration.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressSquaredDistance {n : ℕ}
    (q p : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (q j - p j) ^ 2

/-- Rational squared displacement is the square of the embedded Euclidean
distance.  Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressSquaredDistance_eq {n : ℕ}
    (q p : Fin n → ℚ) :
    (precisionAddressSquaredDistance q p : ℝ) =
      dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint p) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  have hsum : 0 ≤ ∑ j : Fin n,
      dist (rationalEuclideanPoint q j)
        (rationalEuclideanPoint p j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hsum]
  simp only [precisionAddressSquaredDistance,
    rationalEuclideanPoint_apply, Real.dist_eq, sq_abs]
  norm_cast

private theorem finiteRationalSum_computable
    {α : Type*} [Primcodable α] (n : ℕ)
    (f : Fin n → α → ℚ) (hf : ∀ j, Computable (f j)) :
    Computable (fun a : α => ∑ j : Fin n, f j a) := by
  have hlist (l : List (Fin n)) :
      Computable (fun a : α => (l.map (fun j => f j a)).sum) := by
    induction l with
    | nil =>
        simpa only [List.map_nil, List.sum_nil] using
          (Computable.const (0 : ℚ) :
            Computable (fun _ : α => (0 : ℚ)))
    | cons j l ih =>
        have h := computable₂_ratAdd.comp (hf j) ih
        simpa only [List.map_cons, List.sum_cons] using h
  have hsum := hlist (List.finRange n)
  exact hsum.of_eq
    (fun a => (Fin.sum_univ_def (fun j : Fin n => f j a)).symm)

private theorem precisionAddressSquaredDifference_computable
    (n : ℕ) (j : Fin n) :
    Computable (fun z : (Fin n → ℚ) × (Fin n → ℚ) =>
      (z.1 j - z.2 j) ^ 2) := by
  have hleft := Computable.fin_app.comp
    (Computable.fst :
      Computable (@Prod.fst (Fin n → ℚ) (Fin n → ℚ)))
    (Computable.const j)
  have hright := Computable.fin_app.comp
    (Computable.snd :
      Computable (@Prod.snd (Fin n → ℚ) (Fin n → ℚ)))
    (Computable.const j)
  have hsub := computable₂_ratSub.comp hleft hright
  have hmul := computable₂_ratMul.comp hsub hsub
  exact hmul.of_eq (fun _ => by
    simp only [id_eq]; ring)

private theorem precisionAddressSquaredDistance_computable (n : ℕ) :
    Computable (fun z : (Fin n → ℚ) × (Fin n → ℚ) =>
      precisionAddressSquaredDistance z.1 z.2) := by
  have hsum := finiteRationalSum_computable n
    (fun j (z : (Fin n → ℚ) × (Fin n → ℚ)) =>
      (z.1 j - z.2 j) ^ 2)
    (precisionAddressSquaredDifference_computable n)
  exact hsum.of_eq (fun z => by
    simp only [precisionAddressSquaredDistance])

private def precisionAddressRadix :
    (n B : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, B, v =>
      v 0 + B * precisionAddressRadix n B
        (fun j => v j.succ)

private theorem precisionAddressRadix_mod
    (B a t : ℕ) (ha : a < B) :
    (a + B * t) % B = a := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt ha]

private theorem precisionAddressRadix_div
    (B a t : ℕ) (hB : 0 < B) (ha : a < B) :
    (a + B * t) / B = t := by
  have hm := Nat.mod_add_div (a + B * t) B
  rw [precisionAddressRadix_mod B a t ha] at hm
  have hmul : B * ((a + B * t) / B) = B * t := by omega
  exact (mul_left_cancel₀ (ne_of_gt hB)) hmul

private theorem precisionAddressRadix_digit
    (n B : ℕ) (hB : 0 < B) :
    ∀ (v : Fin n → ℕ), (∀ j, v j < B) →
      ∀ j : Fin n,
        (precisionAddressRadix n B v / B ^ j.val) % B = v j := by
  induction n with
  | zero =>
      intro v hv j
      exact j.elim0
  | succ n ih =>
      intro v hv j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.val_zero, pow_zero, Nat.div_one]
        exact precisionAddressRadix_mod B _ _ (hv 0)
      · have htail : ∀ t : Fin n, v t.succ < B :=
          fun t => hv t.succ
        have hdiv := precisionAddressRadix_div B (v 0)
          (precisionAddressRadix n B (fun t => v t.succ)) hB (hv 0)
        have hdigit := ih (fun t => v t.succ) htail j
        change
          ((v 0 + B * precisionAddressRadix n B
            (fun t => v t.succ)) / B ^ (j.val + 1)) % B = v j.succ
        rw [pow_succ, mul_comm (B ^ j.val) B]
        rw [← Nat.div_div_eq_div_mul, hdiv]
        exact hdigit

private theorem precisionAddressRadix_lt_pow
    (n B : ℕ) :
    ∀ (v : Fin n → ℕ), (∀ j, v j < B) →
      precisionAddressRadix n B v < B ^ n := by
  induction n with
  | zero =>
      intro v hv
      simp [precisionAddressRadix]
  | succ n ih =>
      intro v hv
      have htail : ∀ t : Fin n, v t.succ < B :=
        fun t => hv t.succ
      have ht := ih (fun t => v t.succ) htail
      have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hm
      change
        v 0 + B * precisionAddressRadix n B
          (fun t => v t.succ) < B ^ (n + 1)
      rw [pow_succ]
      nlinarith only [hm, hv 0]

private def precisionAddressScaledCenter
    (r : ℕ) (q : ℚ) : ℤ :=
  rationalTruncation (q * ((2 ^ r : ℕ) : ℚ))

private def precisionAddressCandidateDigit
    (n m : ℕ) (j : Fin n) : ℕ :=
  (m / precisionAddressCoordinateCount n ^ j.val) %
    precisionAddressCoordinateCount n

private def precisionAddressCandidateNumerator
    (n r : ℕ) (q : Fin n → ℚ) (m : ℕ)
    (j : Fin n) : ℤ :=
  precisionAddressScaledCenter r (q j) -
      (precisionAddressNumeratorRadius n : ℤ) +
    (precisionAddressCandidateDigit n m j : ℤ)

/-- The signed dyadic vector at one mixed-radix position in the finite
nearby box.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressCandidateVector
    (n r : ℕ) (q : Fin n → ℚ) (m : ℕ) : Fin n → ℚ :=
  fun j =>
    (precisionAddressCandidateNumerator n r q m j : ℚ) /
      (2 : ℚ) ^ r

private theorem rationalTwoPow_computable :
    Computable (fun r : ℕ => (((2 ^ r : ℕ) : ℚ))) := by
  have h := computable_nat_to_rat.comp comp_pow
  exact h

/-- The mixed-radix signed-dyadic vector is computable uniformly in the
precision, rational center and mixed-radix position.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressCandidateVector_computable (n : ℕ) :
    Computable (fun z : (ℕ × (Fin n → ℚ)) × ℕ =>
      precisionAddressCandidateVector n z.1.1 z.1.2 z.2) := by
  have hr : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × ℕ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hq : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  have hm : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × ℕ => z.2) :=
    Computable.snd
  have hcoord (j : Fin n) : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × ℕ =>
        precisionAddressCandidateVector n z.1.1 z.1.2 z.2 j) := by
    have hqj := Computable.fin_app.comp hq (Computable.const j)
    have hpowRat := rationalTwoPow_computable.comp hr
    have hscaled := computable₂_ratMul.comp hqj hpowRat
    have hcenter := rationalTruncation_computable.comp hscaled
    have hminus := primrec_intSub.to_comp.comp hcenter
      (Computable.const (precisionAddressNumeratorRadius n : ℤ))
    have hdiv := Primrec.nat_div.to_comp.comp hm
      (Computable.const
        (precisionAddressCoordinateCount n ^ j.val))
    have hmod := Primrec.nat_mod.to_comp.comp hdiv
      (Computable.const (precisionAddressCoordinateCount n))
    have hdigit := ComputableReals.primrec_natCastInt.to_comp.comp hmod
    have hnum := primrec_intAdd.to_comp.comp hminus hdigit
    have hden := comp_pow.comp hr
    have h := computable_of_num_den
      (N := fun z : (ℕ × (Fin n → ℚ)) × ℕ =>
        precisionAddressCandidateNumerator n z.1.1 z.1.2 z.2 j)
      (D := fun z : (ℕ × (Fin n → ℚ)) × ℕ => 2 ^ z.1.1)
      hnum hden (fun _ => by positivity) (fun _ => by rfl)
    exact h.of_eq (fun z => by
      simp only [precisionAddressCandidateVector, Nat.cast_pow, Nat.cast_ofNat])
  have hv : Computable (fun z : (ℕ × (Fin n → ℚ)) × ℕ =>
      List.Vector.ofFn
        (precisionAddressCandidateVector n z.1.1 z.1.2 z.2)) :=
    Computable.vector_ofFn hcoord
  have h := (Primrec.vector_get'.to_comp).comp hv
  exact h.of_eq (fun z => by
    funext j
    simp only [List.Vector.get_ofFn])

/-- The deterministic mixed-radix list of all signed dyadic vectors in
the coordinate box.  Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressDyadicCandidates
    (n r : ℕ) (q : Fin n → ℚ) : List (Fin n → ℚ) :=
  (List.finRange (precisionAddressCandidateCount n)).map
    (fun m => precisionAddressCandidateVector n r q m.val)

/-- The unfiltered mixed-radix candidate list has exactly
`(2^(l+1)+3)^n` entries.  Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressDyadicCandidates_length
    (n r : ℕ) (q : Fin n → ℚ) :
    (precisionAddressDyadicCandidates n r q).length =
      precisionAddressCandidateCount n := by
  simp [precisionAddressDyadicCandidates]

/-- The mixed-radix candidate list is computable from the precision and
rational center.  Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressDyadicCandidates_computable (n : ℕ) :
    Computable (fun z : ℕ × (Fin n → ℚ) =>
      precisionAddressDyadicCandidates n z.1 z.2) := by
  have hsource : Computable
      (fun _ : ℕ × (Fin n → ℚ) =>
        List.finRange (precisionAddressCandidateCount n)) :=
    Computable.const _
  have hbody : Computable₂
      (fun (z : ℕ × (Fin n → ℚ))
        (m : Fin (precisionAddressCandidateCount n)) =>
          precisionAddressCandidateVector n z.1 z.2 m.val) := by
    have hfirst : Computable
        (fun z : (ℕ × (Fin n → ℚ)) ×
            Fin (precisionAddressCandidateCount n) => z.1) :=
      Computable.fst
    have hsecond : Computable
        (fun z : (ℕ × (Fin n → ℚ)) ×
            Fin (precisionAddressCandidateCount n) => z.2) :=
      Computable.snd
    have hval := Primrec.fin_val.to_comp.comp hsecond
    have harg := hfirst.pair hval
    have h := (precisionAddressCandidateVector_computable n).comp harg
    exact h.to₂
  have h := Computable.list_map hsource hbody
  exact h.of_eq (fun _ => rfl)

private theorem precisionAddressNearbyRadius_computable (n : ℕ) :
    Computable (precisionAddressNearbyRadius n) := by
  refine computable_of_num_den
    (N := fun _ : ℕ =>
      (precisionAddressNumeratorRadius n : ℤ))
    (D := fun r : ℕ => 2 ^ r)
    (Computable.const _)
    comp_pow (fun _ => by positivity) ?_
  intro r
  simp [precisionAddressNearbyRadius]

/-- The exact rational Boolean test defining the nearby dyadic set.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressNearbyTest {n : ℕ}
    (r : ℕ) (q p : Fin n → ℚ) : Bool :=
  decide (precisionAddressSquaredDistance q p ≤
    precisionAddressNearbyRadius n r ^ 2)

/-- The exact rational proximity predicate is computable.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressNearbyTest_computable (n : ℕ) :
    Computable₂
      (fun (z : ℕ × (Fin n → ℚ)) (p : Fin n → ℚ) =>
        precisionAddressNearbyTest z.1 z.2 p) := by
  have houter : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × (Fin n → ℚ) => z.1) :=
    Computable.fst
  have hqbase : Computable
      (fun z : ℕ × (Fin n → ℚ) => z.2) :=
    Computable.snd
  have hq := hqbase.comp houter
  have hp : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × (Fin n → ℚ) => z.2) :=
    Computable.snd
  have harg := hq.pair hp
  have hleft : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × (Fin n → ℚ) =>
        precisionAddressSquaredDistance z.1.2 z.2) := by
    have h := (precisionAddressSquaredDistance_computable n).comp harg
    exact h.of_eq (fun _ => rfl)
  have hrbase : Computable
      (fun z : ℕ × (Fin n → ℚ) => z.1) :=
    Computable.fst
  have hr := hrbase.comp houter
  have hradius := (precisionAddressNearbyRadius_computable n).comp hr
  have hright : Computable
      (fun z : (ℕ × (Fin n → ℚ)) × (Fin n → ℚ) =>
        precisionAddressNearbyRadius n z.1.1 ^ 2) := by
    have h := computable₂_ratMul.comp hradius hradius
    exact h.of_eq (fun _ => by ring)
  have h := ComputableReals.primrec_ratLe.decide.to_comp.comp
    hleft hright
  exact h.to₂.of_eq (fun _ => rfl)

/-- Canonical mixed-radix enumeration of the nearby `r`-dyadic points.
The order is independent of the point being approximated.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressNearbyDyadicList
    (n r : ℕ) (q : Fin n → ℚ) : List (Fin n → ℚ) :=
  (precisionAddressDyadicCandidates n r q).filter
    (precisionAddressNearbyTest r q)

/-- The canonical nearby-dyadic enumeration is computable from `(r,q)`.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressNearbyDyadicList_computable (n : ℕ) :
    Computable (fun z : ℕ × (Fin n → ℚ) =>
      precisionAddressNearbyDyadicList n z.1 z.2) := by
  have hlist := precisionAddressDyadicCandidates_computable n
  have htest := precisionAddressNearbyTest_computable n
  have h := computable_list_filter hlist htest
  exact h.of_eq (fun _ => rfl)

/-- The canonical nearby list has at most `(2^(l+1)+3)^n` entries.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressNearbyDyadicList_length_le
    (n r : ℕ) (q : Fin n → ℚ) :
    (precisionAddressNearbyDyadicList n r q).length ≤
      precisionAddressCandidateCount n := by
  calc
    (precisionAddressNearbyDyadicList n r q).length ≤
        (precisionAddressDyadicCandidates n r q).length :=
      List.length_filter_le _ _
    _ = precisionAddressCandidateCount n :=
      precisionAddressDyadicCandidates_length n r q

/-- The finite set represented by the canonical nearby list.
Lutz--Mayordomo, Lemma 4.4. -/
noncomputable def precisionAddressNearbyDyadicSet
    (n r : ℕ) (q : Fin n → ℚ) : Finset (Fin n → ℚ) :=
  (precisionAddressNearbyDyadicList n r q).toFinset

/-- The manuscript cardinality estimate
`|A_(r,q)| ≤ (2^(l+1)+3)^n`.
Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressNearbyDyadicSet_card_le
    (n r : ℕ) (q : Fin n → ℚ) :
    (precisionAddressNearbyDyadicSet n r q).card ≤
      precisionAddressCandidateCount n := by
  calc
    (precisionAddressNearbyDyadicSet n r q).card ≤
        (precisionAddressNearbyDyadicList n r q).length := by
      exact List.toFinset_card_le _
    _ ≤ precisionAddressCandidateCount n :=
      precisionAddressNearbyDyadicList_length_le n r q

/-- A signed numerator vector interpreted on the `r`-dyadic grid.
Lutz--Mayordomo, Lemma 4.4. -/
def precisionAddressDyadicVectorOfNumerators
    {n : ℕ} (r : ℕ) (a : Fin n → ℤ) : Fin n → ℚ :=
  fun j => (a j : ℚ) / (2 : ℚ) ^ r

private def precisionAddressNumeratorNear
    {n : ℕ} (r : ℕ) (q : Fin n → ℚ)
    (a : Fin n → ℤ) : Prop :=
  ∀ j : Fin n,
    |(a j : ℚ) - q j * (2 : ℚ) ^ r| ≤
      (precisionAddressNumeratorRadius n : ℚ)

private def precisionAddressOffset
    {n : ℕ} (r : ℕ) (q : Fin n → ℚ)
    (a : Fin n → ℤ) (j : Fin n) : ℕ :=
  (a j -
    (precisionAddressScaledCenter r (q j) -
      (precisionAddressNumeratorRadius n : ℤ))).toNat

private def precisionAddressOffsetIndex
    {n : ℕ} (r : ℕ) (q : Fin n → ℚ)
    (a : Fin n → ℤ) : ℕ :=
  precisionAddressRadix n (precisionAddressCoordinateCount n)
    (precisionAddressOffset r q a)

private theorem precisionAddressOffset_spec
    {n r : ℕ} (q : Fin n → ℚ) (a : Fin n → ℤ)
    (hnear : precisionAddressNumeratorNear r q a)
    (j : Fin n) :
    (precisionAddressOffset r q a j : ℤ) =
        a j -
          (precisionAddressScaledCenter r (q j) -
            (precisionAddressNumeratorRadius n : ℤ)) ∧
      precisionAddressOffset r q a j <
        precisionAddressCoordinateCount n := by
  have htrunc := rationalTruncation_bounds
    (q j * ((2 ^ r : ℕ) : ℚ))
  have hnearj := hnear j
  have habs := abs_le.mp hnearj
  have hlowRat :
      ((precisionAddressScaledCenter r (q j) -
        (precisionAddressNumeratorRadius n : ℤ) - 1 : ℤ) : ℚ) <
        (a j : ℚ) := by
    unfold precisionAddressScaledCenter
    push_cast at htrunc ⊢
    linarith
  have hhighRat :
      (a j : ℚ) <
        ((precisionAddressScaledCenter r (q j) +
          (precisionAddressNumeratorRadius n : ℤ) + 1 : ℤ) : ℚ) := by
    unfold precisionAddressScaledCenter
    push_cast at htrunc ⊢
    linarith
  have hlowInt :
      precisionAddressScaledCenter r (q j) -
          (precisionAddressNumeratorRadius n : ℤ) ≤ a j := by
    have h := (show
      precisionAddressScaledCenter r (q j) -
          (precisionAddressNumeratorRadius n : ℤ) - 1 < a j by
      exact_mod_cast hlowRat)
    omega
  have hhighInt :
      a j ≤ precisionAddressScaledCenter r (q j) +
          (precisionAddressNumeratorRadius n : ℤ) := by
    have h := (show
      a j < precisionAddressScaledCenter r (q j) +
          (precisionAddressNumeratorRadius n : ℤ) + 1 by
      exact_mod_cast hhighRat)
    omega
  have hnonneg :
      0 ≤ a j -
        (precisionAddressScaledCenter r (q j) -
          (precisionAddressNumeratorRadius n : ℤ)) := by
    omega
  have hcast := Int.toNat_of_nonneg hnonneg
  have hupperInt :
      a j -
          (precisionAddressScaledCenter r (q j) -
            (precisionAddressNumeratorRadius n : ℤ)) ≤
        2 * (precisionAddressNumeratorRadius n : ℤ) := by
    omega
  have hupperNat :
      precisionAddressOffset r q a j ≤
        2 * precisionAddressNumeratorRadius n := by
    dsimp only [precisionAddressOffset]
    omega
  constructor
  · exact hcast
  · rw [precisionAddressCoordinateCount_eq]
    omega

private theorem precisionAddressNumeratorNear_of_squaredDistance
    {n r : ℕ} (q : Fin n → ℚ) (a : Fin n → ℤ)
    (hnear :
      precisionAddressSquaredDistance q
          (precisionAddressDyadicVectorOfNumerators r a) ≤
        precisionAddressNearbyRadius n r ^ 2) :
    precisionAddressNumeratorNear r q a := by
  intro j
  have hterm :
      (q j - precisionAddressDyadicVectorOfNumerators r a j) ^ 2 ≤
        precisionAddressSquaredDistance q
          (precisionAddressDyadicVectorOfNumerators r a) := by
    unfold precisionAddressSquaredDistance
    exact Finset.single_le_sum
      (fun i _ => sq_nonneg
        (q i - precisionAddressDyadicVectorOfNumerators r a i))
      (Finset.mem_univ j)
  have hsquare := hterm.trans hnear
  have hradius : 0 ≤ precisionAddressNearbyRadius n r := by
    unfold precisionAddressNearbyRadius
    positivity
  have habs :
      |q j - precisionAddressDyadicVectorOfNumerators r a j| ≤
        precisionAddressNearbyRadius n r := by
    apply (sq_le_sq₀ (abs_nonneg _) hradius).mp
    simpa only [sq_abs] using hsquare
  have hpow : (0 : ℚ) < (2 : ℚ) ^ r := by positivity
  have hmul := mul_le_mul_of_nonneg_right habs hpow.le
  have hleft :
      |q j - precisionAddressDyadicVectorOfNumerators r a j| *
          (2 : ℚ) ^ r =
        |(a j : ℚ) - q j * (2 : ℚ) ^ r| := by
    have hpowne : (2 : ℚ) ^ r ≠ 0 := hpow.ne'
    calc
      |q j - precisionAddressDyadicVectorOfNumerators r a j| *
          (2 : ℚ) ^ r =
        |(q j - precisionAddressDyadicVectorOfNumerators r a j) *
          (2 : ℚ) ^ r| := by
          rw [abs_mul, abs_of_pos hpow]
      _ = |q j * (2 : ℚ) ^ r - (a j : ℚ)| := by
          congr 1
          simp only [precisionAddressDyadicVectorOfNumerators]
          field_simp [hpowne]
      _ = |(a j : ℚ) - q j * (2 : ℚ) ^ r| :=
        abs_sub_comm _ _
  have hright :
      precisionAddressNearbyRadius n r * (2 : ℚ) ^ r =
        (precisionAddressNumeratorRadius n : ℚ) := by
    unfold precisionAddressNearbyRadius
    field_simp
  rw [hleft, hright] at hmul
  exact hmul

private theorem precisionAddressNumerators_mem_candidates
    {n r : ℕ} (q : Fin n → ℚ) (a : Fin n → ℤ)
    (hnear : precisionAddressNumeratorNear r q a) :
    precisionAddressDyadicVectorOfNumerators r a ∈
      precisionAddressDyadicCandidates n r q := by
  have hoffset : ∀ j : Fin n,
      precisionAddressOffset r q a j <
        precisionAddressCoordinateCount n :=
    fun j => (precisionAddressOffset_spec q a hnear j).2
  have hindex :
      precisionAddressOffsetIndex r q a <
        precisionAddressCandidateCount n := by
    unfold precisionAddressOffsetIndex precisionAddressCandidateCount
    exact precisionAddressRadix_lt_pow n
      (precisionAddressCoordinateCount n)
      (precisionAddressOffset r q a) hoffset
  apply List.mem_map.mpr
  refine ⟨⟨precisionAddressOffsetIndex r q a, hindex⟩,
    by simp, ?_⟩
  apply funext
  intro j
  have hdigit :
      precisionAddressCandidateDigit n
          (precisionAddressOffsetIndex r q a) j =
        precisionAddressOffset r q a j := by
    simpa only [precisionAddressCandidateDigit,
      precisionAddressOffsetIndex] using
      (precisionAddressRadix_digit n
        (precisionAddressCoordinateCount n)
        (precisionAddressCoordinateCount_pos n)
        (precisionAddressOffset r q a) hoffset j)
  simp only [precisionAddressCandidateVector,
    precisionAddressCandidateNumerator]
  rw [hdigit, (precisionAddressOffset_spec q a hnear j).1]
  unfold precisionAddressDyadicVectorOfNumerators
  congr 1
  push_cast; ring

/-- A dyadic rational vector satisfying the squared-distance bound occurs in
its finite canonical neighborhood. Lutz--Mayordomo, Lemma 4.4. -/
theorem precisionAddressNumerators_mem_nearbyList
    {n r : ℕ} (q : Fin n → ℚ) (a : Fin n → ℤ)
    (hnear :
      precisionAddressSquaredDistance q
          (precisionAddressDyadicVectorOfNumerators r a) ≤
        precisionAddressNearbyRadius n r ^ 2) :
    precisionAddressDyadicVectorOfNumerators r a ∈
      precisionAddressNearbyDyadicList n r q := by
  have hnum :=
    precisionAddressNumeratorNear_of_squaredDistance q a hnear
  apply List.mem_filter.mpr
  refine ⟨precisionAddressNumerators_mem_candidates q a hnum, ?_⟩
  simpa only [precisionAddressNearbyTest, decide_eq_true_eq] using hnear

end

end Kolmogorov.PointToSet
