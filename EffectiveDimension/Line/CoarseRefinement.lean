/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Line.AdvisedChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic refinement with finite conditional advice

A rational approximation at the coarse scale and a fixed finite
coordinate-offset vector determine the finer signed dyadic grid
from a binary word of length at most the dimension times the number
of extra precision bits. All programs run with one fixed oracle;
a finite string is supplied as an ordinary machine condition.

Reference: N. Lutz and D. M. Stull, "Bounding the dimension of
points on a line", Information and Computation 275 (2020),
Lemma 3.1, refinement step; J. H. Lutz and N. Lutz (2018),
Theorem 3, dyadic coding.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private def lineRefinementNat : (d B : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _, _ => 0
  | d + 1, B, v =>
      v 0 + B * lineRefinementNat d B (fun j => v j.succ)

private theorem lineRefinementNat_mod
    (B a t : ℕ) (ha : a < B) :
    (a + B * t) % B = a := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt ha]

private theorem lineRefinementNat_div
    (B a t : ℕ) (hB : 0 < B) (ha : a < B) :
    (a + B * t) / B = t := by
  have hm := Nat.mod_add_div (a + B * t) B
  rw [lineRefinementNat_mod B a t ha] at hm
  have hmul : B * ((a + B * t) / B) = B * t := by omega
  exact (mul_left_cancel₀ (ne_of_gt hB)) hmul

private theorem lineRefinementNat_digit
    (d B : ℕ) (hB : 0 < B) :
    ∀ (v : Fin d → ℕ), (∀ j, v j < B) →
      ∀ j : Fin d,
        (lineRefinementNat d B v / B ^ j.val) % B = v j := by
  induction d with
  | zero =>
      intro v hv j
      exact j.elim0
  | succ d ih =>
      intro v hv j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.val_zero, pow_zero, Nat.div_one]
        exact lineRefinementNat_mod B _ _ (hv 0)
      · have htail : ∀ t : Fin d, v t.succ < B :=
          fun t => hv t.succ
        have hdiv := lineRefinementNat_div B (v 0)
          (lineRefinementNat d B (fun t => v t.succ)) hB (hv 0)
        have hdigit := ih (fun t => v t.succ) htail j
        change
          ((v 0 + B * lineRefinementNat d B (fun t => v t.succ)) /
              B ^ (j.val + 1)) % B = v j.succ
        rw [pow_succ, mul_comm (B ^ j.val) B]
        rw [← Nat.div_div_eq_div_mul, hdiv]
        exact hdigit

private theorem lineRefinementNat_lt_pow
    (d B : ℕ) :
    ∀ (v : Fin d → ℕ), (∀ j, v j < B) →
      lineRefinementNat d B v < B ^ d := by
  induction d with
  | zero =>
      intro v hv
      simp [lineRefinementNat]
  | succ d ih =>
      intro v hv
      have htail : ∀ t : Fin d, v t.succ < B :=
        fun t => hv t.succ
      have ht := ih (fun t => v t.succ) htail
      have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hm
      change
        v 0 + B * lineRefinementNat d B
          (fun t => v t.succ) < B ^ (d + 1)
      rw [pow_succ]
      nlinarith only [hm, hv 0]

private def lineRefinementBits
    (d k : ℕ) (v : Fin d → ℕ) : BitString :=
  natBits (lineRefinementNat d (2 ^ k) v)

private theorem lineRefinementBits_length
    (d k : ℕ) (v : Fin d → ℕ)
    (hv : ∀ j, v j < 2 ^ k) :
    (lineRefinementBits d k v).length ≤ d * k := by
  have h := lineRefinementNat_lt_pow d (2 ^ k) v hv
  have hpow :
      (2 ^ k) ^ d = 2 ^ (d * k) := by
    rw [← pow_mul, mul_comm]
  rw [hpow] at h
  have hs : Nat.size (lineRefinementNat d (2 ^ k) v) ≤
      d * k := Nat.size_le.mpr h
  simpa only [lineRefinementBits, natBits,
    Nat.size_eq_bits_len] using hs

private theorem lineRefinementBits_digit
    (d k : ℕ) (v : Fin d → ℕ)
    (hv : ∀ j, v j < 2 ^ k) (j : Fin d) :
    (decodeBits (lineRefinementBits d k v) /
        2 ^ (k * j.val)) % 2 ^ k = v j := by
  have h := lineRefinementNat_digit d (2 ^ k)
    (by positivity) v hv j
  have hpow :
      (2 ^ k) ^ j.val = 2 ^ (k * j.val) := by
    rw [← pow_mul]
  rw [hpow] at h
  simpa only [lineRefinementBits, natBits,
    decodeBits_natBits] using h

private theorem lineRefinementFloor_offset
    (z : ℝ) (q : ℚ) (M : ℝ) (s N : ℕ)
    (hN : M + 2 ≤ (N : ℝ))
    (hnear : dist (q : ℝ) z ≤ M * dyadicRadius s) :
    ∃ e : ℤ, -(N : ℤ) ≤ e ∧ e ≤ (N : ℤ) ∧
      ⌊z * (2 : ℝ) ^ s⌋ =
        ⌊(q : ℝ) * (2 : ℝ) ^ s⌋ + e := by
  let P : ℝ := (2 : ℝ) ^ s
  have hP : 0 < P := by dsimp [P]; positivity
  have hrad : dyadicRadius s * P = 1 := by
    dsimp [dyadicRadius, P]
    simp [inv_pow]
  have hscaled :
      |(q : ℝ) * P - z * P| ≤ M := by
    have hnear' : |(q : ℝ) - z| ≤
        M * dyadicRadius s := by
      simpa only [Real.dist_eq] using hnear
    have hmult := mul_le_mul_of_nonneg_right hnear' hP.le
    have habs :
        |(q : ℝ) * P - z * P| =
          |(q : ℝ) - z| * P := by
      rw [← sub_mul, abs_mul, abs_of_pos hP]
    calc
      |(q : ℝ) * P - z * P| = |(q : ℝ) - z| * P := habs
      _ ≤ (M * dyadicRadius s) * P := hmult
      _ = M := by rw [mul_assoc, hrad, mul_one]
  let a : ℤ := ⌊z * P⌋
  let b : ℤ := ⌊(q : ℝ) * P⌋
  have ha0 : (a : ℝ) ≤ z * P := by
    dsimp [a]; exact Int.floor_le _
  have ha1 : z * P < (a : ℝ) + 1 := by
    dsimp [a]; exact Int.lt_floor_add_one _
  have hb0 : (b : ℝ) ≤ (q : ℝ) * P := by
    dsimp [b]; exact Int.floor_le _
  have hb1 : (q : ℝ) * P < (b : ℝ) + 1 := by
    dsimp [b]; exact Int.lt_floor_add_one _
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hscaled
  have hUpperReal : (a : ℝ) - (b : ℝ) < (N : ℝ) := by
    linarith only [hN, hlow, ha0, hb1]
  have hLowerReal : -(N : ℝ) < (a : ℝ) - (b : ℝ) := by
    linarith only [hN, hhigh, ha1, hb0]
  have hUpperInt : a - b ≤ (N : ℤ) := by
    have h : a - b < (N : ℤ) := by exact_mod_cast hUpperReal
    omega
  have hLowerInt : -(N : ℤ) ≤ a - b := by
    have h : -(N : ℤ) < a - b := by exact_mod_cast hLowerReal
    omega
  refine ⟨a - b, hLowerInt, hUpperInt, ?_⟩
  change a = b + (a - b)
  omega

private noncomputable def lineCoarseRefinementCode
    (d N : ℕ) (e : Fin d → Fin (2 * N + 1))
    (w : BitString) : BitString :=
  let params := decodeFirst w
  let payload := decodeSecond w
  let qcode := decodeFirst (decodeFirst params)
  let s := decodeBits (decodeSecond (decodeFirst params))
  let k := decodeBits (decodeSecond params)
  let base := rationalEuclideanVectorDecode d
    (rationalCoarseGridCode d qcode s)
  rationalEuclideanVectorCode d (fun j =>
    base j +
      (((e j).val : ℚ) - (N : ℚ)) *
        ((2 : ℚ) ^ s)⁻¹ +
      (((decodeBits payload / (2 : ℕ) ^ (k * j.val)) %
          (2 : ℕ) ^ k : ℕ) : ℚ) *
        ((2 : ℚ) ^ (s + k))⁻¹)

private theorem lineCoarseRefinementCode_computable
    (d N : ℕ) (e : Fin d → Fin (2 * N + 1)) :
    Computable (lineCoarseRefinementCode d N e) := by
  have hq : Computable
      (fun w : BitString =>
        decodeFirst (decodeFirst (decodeFirst w))) := by
    have h := decodeFirst_computable.comp
      (decodeFirst_computable.comp decodeFirst_computable)
    exact h
  have hs : Computable
      (fun w : BitString =>
        decodeBits (decodeSecond (decodeFirst (decodeFirst w)))) := by
    have h := decodeBits_computable.comp
      (decodeSecond_computable.comp
        (decodeFirst_computable.comp decodeFirst_computable))
    exact h
  have hk : Computable
      (fun w : BitString =>
        decodeBits (decodeSecond (decodeFirst w))) := by
    have h := decodeBits_computable.comp
      (decodeSecond_computable.comp decodeFirst_computable)
    exact h
  have hword : Computable
      (fun w : BitString => decodeBits (decodeSecond w)) := by
    have h := decodeBits_computable.comp decodeSecond_computable
    exact h
  have hbaseCode : Computable
      (fun w : BitString =>
        rationalCoarseGridCode d
          (decodeFirst (decodeFirst (decodeFirst w)))
          (decodeBits (decodeSecond (decodeFirst (decodeFirst w))))) := by
    have h := (rationalCoarseGridCode_computable d).comp (hq.pair hs)
    exact h
  have hbase : Computable
      (fun w : BitString =>
        rationalEuclideanVectorDecode d
          (rationalCoarseGridCode d
            (decodeFirst (decodeFirst (decodeFirst w)))
            (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))) := by
    have h := (rationalEuclideanVectorDecode_computable d).comp hbaseCode
    exact h
  have hbaseS : Computable
      (fun w : BitString => ((2 : ℚ) ^
        (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hs
    exact h
  have hsk : Computable
      (fun w : BitString =>
        decodeBits (decodeSecond (decodeFirst (decodeFirst w))) +
        decodeBits (decodeSecond (decodeFirst w))) := by
    have h := Computable₂.comp Primrec.nat_add.to_comp hs hk
    exact h
  have hbaseR : Computable
      (fun w : BitString => ((2 : ℚ) ^
        (decodeBits (decodeSecond (decodeFirst (decodeFirst w))) +
          decodeBits (decodeSecond (decodeFirst w))))⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hsk
    exact h
  have hpowK : Computable
      (fun w : BitString =>
        (2 : ℕ) ^ decodeBits (decodeSecond (decodeFirst w))) := by
    have h := comp_pow.comp hk
    exact h
  have hcoord (j : Fin d) :
      Computable (fun w : BitString =>
        (rationalEuclideanVectorDecode d
          (rationalCoarseGridCode d
            (decodeFirst (decodeFirst (decodeFirst w)))
            (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))) j +
          (((e j).val : ℚ) - (N : ℚ)) *
            ((2 : ℚ) ^
              decodeBits (decodeSecond (decodeFirst (decodeFirst w))))⁻¹ +
          (((decodeBits (decodeSecond w) /
            (2 : ℕ) ^ (decodeBits (decodeSecond (decodeFirst w)) * j.val)) %
              (2 : ℕ) ^ decodeBits (decodeSecond (decodeFirst w)) : ℕ) : ℚ) *
                ((2 : ℚ) ^
                  (decodeBits (decodeSecond (decodeFirst (decodeFirst w))) +
                    decodeBits (decodeSecond (decodeFirst w))))⁻¹) := by
    have hentry : Computable
        (fun w : BitString =>
          (rationalEuclideanVectorDecode d
            (rationalCoarseGridCode d
              (decodeFirst (decodeFirst (decodeFirst w)))
              (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))) j) := by
      have h := Computable.fin_app.comp hbase (Computable.const j)
      exact h
    have hindex : Computable
        (fun w : BitString =>
          decodeBits (decodeSecond (decodeFirst w)) * j.val) := by
      have h := Computable₂.comp Primrec.nat_mul.to_comp
        hk (Computable.const j.val)
      exact h
    have hpowJ : Computable
        (fun w : BitString =>
          (2 : ℕ) ^ (decodeBits (decodeSecond (decodeFirst w)) * j.val)) := by
      have h := comp_pow.comp hindex
      exact h
    have hdiv : Computable
        (fun w : BitString =>
          decodeBits (decodeSecond w) /
            (2 : ℕ) ^ (decodeBits (decodeSecond (decodeFirst w)) * j.val)) := by
      have h := Computable₂.comp Primrec.nat_div.to_comp hword hpowJ
      exact h
    have hmod : Computable
        (fun w : BitString =>
          (decodeBits (decodeSecond w) /
            (2 : ℕ) ^ (decodeBits (decodeSecond (decodeFirst w)) * j.val)) %
              (2 : ℕ) ^ decodeBits (decodeSecond (decodeFirst w))) := by
      have h := Computable₂.comp Primrec.nat_mod.to_comp hdiv hpowK
      exact h
    have hcast := computable_nat_to_rat.comp hmod
    have hshift := computable₂_ratMul.comp
      (Computable.const (((e j).val : ℚ) - (N : ℚ))) hbaseS
    have hdigit := computable₂_ratMul.comp hcast hbaseR
    have hleft := computable₂_ratAdd.comp hentry hshift
    have h := computable₂_ratAdd.comp hleft hdigit
    exact h
  have hvector : Computable
      (fun w : BitString => fun j : Fin d =>
        (rationalEuclideanVectorDecode d
          (rationalCoarseGridCode d
            (decodeFirst (decodeFirst (decodeFirst w)))
            (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))) j +
          (((e j).val : ℚ) - (N : ℚ)) *
            ((2 : ℚ) ^
              decodeBits (decodeSecond (decodeFirst (decodeFirst w))))⁻¹ +
          (((decodeBits (decodeSecond w) /
            (2 : ℕ) ^ (decodeBits (decodeSecond (decodeFirst w)) * j.val)) %
              (2 : ℕ) ^ decodeBits (decodeSecond (decodeFirst w)) : ℕ) : ℚ) *
                ((2 : ℚ) ^
                  (decodeBits (decodeSecond (decodeFirst (decodeFirst w))) +
                    decodeBits (decodeSecond (decodeFirst w))))⁻¹) :=
    computable_rational_coordinates _ hcoord
  have h := (rationalEuclideanVectorCode_computable d).comp hvector
  exact h

private theorem lineCoarseRefinementCode_exists
    (d N : ℕ) (M : ℝ) (hN : M + 2 ≤ (N : ℝ))
    (z : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℚ) (s k : ℕ)
    (hnear : dist (rationalEuclideanPoint q) z ≤
      M * dyadicRadius s) :
    ∃ e : Fin d → Fin (2 * N + 1),
      ∃ w : BitString, w.length ≤ d * k ∧
        lineCoarseRefinementCode d N e
          (pairCode
            (pairCode
              (pairCode (rationalEuclideanVectorCode d q) (natBits s))
              (natBits k))
            w) =
          rationalEuclideanVectorCode d (realDyadicGrid z (s + k)) := by
  classical
  have hcoord (j : Fin d) :
      dist (q j : ℝ) (z j) ≤ M * dyadicRadius s := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) z j
    simpa only [rationalEuclideanPoint_apply] using h.trans hnear
  have hex (j : Fin d) :
      ∃ e : ℤ, -(N : ℤ) ≤ e ∧ e ≤ (N : ℤ) ∧
        ⌊(z j) * (2 : ℝ) ^ s⌋ =
          ⌊(q j : ℝ) * (2 : ℝ) ^ s⌋ + e :=
    lineRefinementFloor_offset (z j) (q j) M s N hN (hcoord j)
  choose e₀ hlo hhi heq using hex
  let e : Fin d → Fin (2 * N + 1) := fun j =>
    ⟨(e₀ j + (N : ℤ)).toNat, by
      have hnonneg : 0 ≤ e₀ j + (N : ℤ) := by
        have := hlo j
        omega
      have hcast : (((e₀ j + (N : ℤ)).toNat : ℤ)) =
          e₀ j + (N : ℤ) := Int.toNat_of_nonneg hnonneg
      have hbound : e₀ j + (N : ℤ) <
          ((2 * N + 1 : ℕ) : ℤ) := by
        have := hhi j
        omega
      omega⟩
  obtain ⟨δ, hδ, hfloor⟩ :=
    realDyadicGrid_precision_refinement z s k
  let v : Fin d → ℕ := fun j => (δ j).toNat
  have hvcast (j : Fin d) : ((v j : ℕ) : ℤ) = δ j :=
    Int.toNat_of_nonneg (hδ j).1
  have hv (j : Fin d) : v j < 2 ^ k := by
    have ht : ((v j : ℕ) : ℤ) < (((2 : ℕ) ^ k : ℕ) : ℤ) := by
      rw [hvcast]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hδ j).2
    exact_mod_cast ht
  let w := lineRefinementBits d k v
  have hw : w.length ≤ d * k :=
    lineRefinementBits_length d k v hv
  have he (j : Fin d) :
      (((e j).val : ℤ) - (N : ℤ)) = e₀ j := by
    have ht : (((e j).val : ℤ)) = e₀ j + (N : ℤ) := by
      change (((e₀ j + (N : ℤ)).toNat : ℤ)) =
        e₀ j + (N : ℤ)
      exact Int.toNat_of_nonneg (by
        have := hlo j
        omega)
    omega
  have hcode :
      lineCoarseRefinementCode d N e
        (pairCode
          (pairCode
            (pairCode (rationalEuclideanVectorCode d q) (natBits s))
            (natBits k))
          w) =
        rationalEuclideanVectorCode d (realDyadicGrid z (s + k)) := by
    unfold lineCoarseRefinementCode
    simp only [decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits,
      rationalCoarseGridCode_vector,
      rationalEuclideanVectorDecode_code]
    congr 1
    funext j
    have hdigit :
        (decodeBits w / (2 : ℕ) ^ (k * j.val)) %
          (2 : ℕ) ^ k = v j :=
      lineRefinementBits_digit d k v hv j
    rw [hdigit]
    have hqfloor :
        ⌊(q j : ℝ) * (2 : ℝ) ^ s⌋ =
          ⌊q j * (2 : ℚ) ^ s⌋ := by norm_cast
    have hnumerator :
        ⌊(z j) * (2 : ℝ) ^ (s + k)⌋ =
          (⌊q j * (2 : ℚ) ^ s⌋ +
              (((e j).val : ℤ) - (N : ℤ))) * (2 : ℤ) ^ k +
              ((v j : ℕ) : ℤ) := by
      rw [hfloor j, heq j, hqfloor, he j, hvcast j]
    have hnumRat :
        ((⌊(z j) * (2 : ℝ) ^ (s + k)⌋ : ℤ) : ℚ) =
          (⌊q j * (2 : ℚ) ^ s⌋ : ℚ) * (2 : ℚ) ^ k +
            (((e j).val : ℚ) - (N : ℚ)) * (2 : ℚ) ^ k +
            (v j : ℚ) := by
      rw [hnumerator]
      push_cast
      ring
    change
      rationalDyadicGrid q s j +
          (((e j).val : ℚ) - (N : ℚ)) *
            ((2 : ℚ) ^ s)⁻¹ +
          (v j : ℚ) * ((2 : ℚ) ^ (s + k))⁻¹ =
        realDyadicGrid z (s + k) j
    simp only [rationalDyadicGrid, rationalDyadicFloor,
      realDyadicGrid, realDyadicFloor]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, hnumRat, pow_add]
    have hsne : (2 : ℚ) ^ s ≠ 0 := by positivity
    have hkne : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [hsne, hkne]
  exact ⟨e, w, hw, hcode⟩

private theorem lineFiniteOutputMap
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set ℕ) (F : ι → BitString → BitString)
    (hF : ∀ i, Computable (F i)) :
    ∃ c : ℕ, ∀ (i : ι) (u σ : BitString),
      oraclePrefixComplexityNat A (F i u) σ ≤
        oraclePrefixComplexityNat A u σ + c := by
  classical
  let C : ι → ℕ := fun i =>
    Classical.choose (oracle_output_map_le A (F i) (hF i))
  let c := (Finset.univ : Finset ι).sup C
  refine ⟨c, ?_⟩
  intro i u σ
  have hc := (Classical.choose_spec
    (oracle_output_map_le A (F i) (hF i))) u σ
  have hsup : C i ≤ c :=
    Finset.le_sup (f := C) (Finset.mem_univ i)
  exact hc.trans (Nat.add_le_add_left hsup _)

/-- Appending a literal refinement word to a conditional description
costs its bit length plus one self-delimiting length header, uniformly
in the oracle, context, and word.
See Lutz–Stull (2020), Lemma 3.1, refinement step, and
Lutz–Lutz (2018), Section 4, prefix coding. -/
theorem oracle_literal_refinement_pair_bound (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ u w : BitString),
      (oraclePrefixComplexityNat A (pairCode u w) σ : ℝ) ≤
        (oraclePrefixComplexityNat A u σ : ℝ) +
          (w.length : ℝ) +
          2 * Real.logb 2 ((w.length : ℝ) + 1) + c := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cLiteral, hLiteral⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨cChain + cLiteral, ?_⟩
  intro σ u w
  have h₁ := (hChain σ u w).1
  have h₂ := hLiteral w (pairCode σ u)
  linarith only [h₁, h₂]

private theorem linePairPrecisionCode_computable :
    Computable (fun z : BitString × ℕ =>
      pairCode z.1 (natBits z.2)) := by
  have h := pairCode_computable.comp
    (Computable.fst.pair (natBits_computable.comp Computable.snd))
  exact h

private theorem lineRefinementLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by have h : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith)

private theorem lineRefinementLog_le (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have h : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

private theorem lineRefinementBits_log
    (d r k : ℕ) (hk : k ≤ r)
    (w : BitString) (hw : w.length ≤ d * k) :
    Real.logb 2 ((w.length : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((d : ℝ) + 1) := by
  have hcastw : (w.length : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    exact_mod_cast hw
  have hcastk : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hbound :
      (w.length : ℝ) + 1 ≤
        ((r : ℝ) + 2) * ((d : ℝ) + 1) := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hcastk)]
  have hh := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity) hbound
  rw [Real.logb_mul (by positivity) (by positivity)] at hh
  exact hh

/-- Refining a rational parameter code from dyadic precision s to
precision r uses at most d(r-s) additional bits and a logarithmic
coding overhead, uniformly in arbitrary finite advice.
This is the coarse-to-fine coding estimate in the proof of
Lutz–Stull (2020), Lemma 3.1; compare Lutz–Lutz (2018),
Theorem 3.
-/
theorem advisedPrecisionComplexityNat_le_coarse_rationalCode
    (d : ℕ) (hd : 0 < d) (A : Set ℕ)
    (M : ℝ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin d))
      (q : Fin d → ℚ) (r s : ℕ), s ≤ r →
      dist (rationalEuclideanPoint q) z ≤ M * dyadicRadius s →
      (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode d q) σ : ℝ) +
          (d : ℝ) * ((r : ℝ) - s) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨N, hN'⟩ := exists_nat_gt (M + 2)
  have hN : M + 2 ≤ (N : ℝ) := hN'.le
  let : Nonempty (Fin d → Fin (2 * N + 1)) :=
    ⟨fun _ => ⟨0, by omega⟩⟩
  obtain ⟨cMap, hMap⟩ := lineFiniteOutputMap A
    (fun e : Fin d → Fin (2 * N + 1) =>
      lineCoarseRefinementCode d N e)
    (fun e => lineCoarseRefinementCode_computable d N e)
  obtain ⟨cParameter, hParameter⟩ :=
    oracle_precision_parameter_conditional_cost A
      (fun z : BitString × ℕ => pairCode z.1 (natBits z.2))
      linePairPrecisionCode_computable
  obtain ⟨cLiteral, hLiteral⟩ :=
    oracle_literal_refinement_pair_bound A
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv d hd A
  have hdlog : 0 ≤ Real.logb 2 ((d : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith)
  let c : ℝ := |cGrid| + 2 * |cParameter| +
    |cLiteral| + (cMap : ℝ) +
    2 * Real.logb 2 ((d : ℝ) + 1) + 10
  refine ⟨c, ?_⟩
  intro σ z q r s hsr hnear
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsr
  subst r
  obtain ⟨e, w, hw, hcode⟩ :=
    lineCoarseRefinementCode_exists d N M hN z q s k hnear
  let Q := rationalEuclideanVectorCode d q
  let V := pairCode (pairCode Q (natBits s)) (natBits k)
  let G := rationalEuclideanVectorCode d (realDyadicGrid z (s + k))
  let L := Real.logb 2 (((s + k : ℕ) : ℝ) + 2)
  have hF : lineCoarseRefinementCode d N e (pairCode V w) = G := by
    simpa only [V, Q, G] using hcode
  have hmapNat :=
    hMap e (pairCode V w) σ
  rw [hF] at hmapNat
  have hmapReal :
      (oraclePrefixComplexityNat A G σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode V w) σ : ℝ) +
          (cMap : ℝ) := by
    exact_mod_cast hmapNat
  have hLiteral' := hLiteral σ V w
  have hs := hParameter Q σ s
  have hkP := hParameter (pairCode Q (natBits s)) σ k
  have hsV :
      (oraclePrefixComplexityNat A V σ : ℝ) ≤
        (oraclePrefixComplexityNat A Q σ : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) +
          2 * Real.logb 2 ((k : ℝ) + 1) +
          2 * cParameter := by
    dsimp only [V]
    linarith only [hs, hkP]
  have hprec := (hGrid σ z (s + k)).1
  have hprecG :
      (advisedPrecisionComplexityNat d A z (s + k) σ : ℝ) ≤
        (oraclePrefixComplexityNat A G σ : ℝ) +
          cGrid * L + cGrid := by
    simpa only [G, L] using hprec
  have hsLog :
      Real.logb 2 ((s : ℝ) + 1) ≤ L := by
    dsimp only [L]
    exact lineRefinementLog_le s (s + k) (by omega)
  have hkLog :
      Real.logb 2 ((k : ℝ) + 1) ≤ L := by
    dsimp only [L]
    exact lineRefinementLog_le k (s + k) (by omega)
  have hwLog :
      Real.logb 2 ((w.length : ℝ) + 1) ≤
        L + Real.logb 2 ((d : ℝ) + 1) := by
    dsimp only [L]
    exact lineRefinementBits_log d (s + k) k (by omega) w hw
  have hL : 0 ≤ L :=
    lineRefinementLog_nonneg (s + k)
  have hcost :
      (advisedPrecisionComplexityNat d A z (s + k) σ : ℝ) ≤
        (oraclePrefixComplexityNat A Q σ : ℝ) +
          (w.length : ℝ) +
          (cGrid + 6) * L +
          (cGrid + 2 * cParameter + cLiteral +
            (cMap : ℝ) + 2 * Real.logb 2 ((d : ℝ) + 1)) := by
    linarith only [hmapReal, hLiteral', hsV, hprecG,
      hsLog, hkLog, hwLog]
  have hwReal : (w.length : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    exact_mod_cast hw
  have hCoefficient : cGrid + 6 ≤ c := by
    dsimp only [c]
    linarith [le_abs_self cGrid, abs_nonneg cParameter,
      abs_nonneg cLiteral, Nat.cast_nonneg (α := ℝ) cMap, hdlog]
  have hConstant :
      cGrid + 2 * cParameter + cLiteral + (cMap : ℝ) +
        2 * Real.logb 2 ((d : ℝ) + 1) ≤ c := by
    dsimp only [c]
    linarith [le_abs_self cGrid, le_abs_self cParameter,
      le_abs_self cLiteral, abs_nonneg cParameter]
  have hCoeffL :
      (cGrid + 6) * L ≤ c * L :=
    mul_le_mul_of_nonneg_right hCoefficient hL
  have hRefinedBound :
      (advisedPrecisionComplexityNat d A z (s + k) σ : ℝ) ≤
        (oraclePrefixComplexityNat A Q σ : ℝ) +
          (d : ℝ) * (k : ℝ) + c * L + c := by
    linarith only [hcost, hwReal, hCoeffL, hConstant]
  have hdiff :
      (((s + k : ℕ) : ℝ) - (s : ℝ)) = (k : ℝ) := by
    push_cast
    ring
  simpa only [Q, L, hdiff] using hRefinedBound

end Kolmogorov.PointToSet
