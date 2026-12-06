/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionInsertionRates
import EffectiveDimension.Spectrum.DiscreteIntermediateValue
import EffectiveDimension.Spectrum.ReciprocalCostVariation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic zero continuation and discrete stage crossing

The zero continuation admits a two-coordinate rational description:
a literal abscissa prefix, the output precision, and one signed
dyadic ordinate numerator. A finite intermediate-value argument
then selects a continuation with a common lower block bound and
one upper witness.

Reference: D. M. Stull, *The Dimension Spectrum Conjecture for
Planar Lines*, ICALP 2022, Lemmas 15 and 20.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem indexedReciprocalZero_nat_lt_two_pow (n : ℕ) :
    n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

private theorem indexedReciprocalZero_bitsNum_lt_pow (w : BitString) :
    Kolmogorov.bitsNum w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
      norm_num [Kolmogorov.bitsNum]
  | append_singleton w b ih =>
      rw [Kolmogorov.bitsNum_append_singleton,
        List.length_append, List.length_singleton]
      simp only [Nat.add_one]
      rw [pow_succ]
      cases b <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        omega

private theorem indexedReciprocalZero_bitsValue_bounds (w : BitString) :
    0 ≤ ((Kolmogorov.bitsValue w : ℚ) : ℝ) ∧
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) < 1 := by
  have hp : 0 < (2 : ℝ) ^ w.length := by positivity
  have hnum :
      (Kolmogorov.bitsNum w : ℝ) < (2 : ℝ) ^ w.length := by
    exact_mod_cast indexedReciprocalZero_bitsNum_lt_pow w
  have hvalue :
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) =
        (Kolmogorov.bitsNum w : ℝ) / (2 : ℝ) ^ w.length := by
    rw [Kolmogorov.bitsValue]
    push_cast
    ring
  rw [hvalue]
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hp.le
  · exact (div_lt_iff₀ hp).mpr
      (by simpa only [one_mul] using hnum)

private theorem indexedReciprocalZero_log_linear (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hn : r + 2 ≤ 2 ^ (r + 2) :=
    (indexedReciprocalZero_nat_lt_two_pow (r + 2)).le
  have hr : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hn
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (r : ℝ) + 2) hr
  have hpow :
      Real.logb 2 ((2 : ℝ) ^ (r + 2)) = (r : ℝ) + 2 := by
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    push_cast
    ring
  rw [hpow] at hlog
  exact hlog

private def indexedReciprocalZeroGridCode
    (K R : ℕ) (xs : List BitString) : BitString :=
  rationalEuclideanVectorCode 2 (fun j : Fin 2 =>
    if j = 0 then
      Kolmogorov.bitsValue (xs.getD 0 []) +
        (K : ℚ) * ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹
    else
      (decodeBits (xs.getD 2 []) : ℚ) *
        ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹ - (R : ℚ))

private theorem indexedReciprocalZeroGridCode_computable (K R : ℕ) :
    Computable (indexedReciprocalZeroGridCode K R) := by
  have hfield (i : ℕ) :
      Computable (fun xs : List BitString =>
        xs.getD i ([] : BitString)) :=
    ((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const i)).to_comp
  have hword :
      Computable (fun xs : List BitString =>
        Kolmogorov.bitsValue (xs.getD 0 [])) :=
    Kolmogorov.computable_bitsValue.comp (hfield 0)
  have hprecision :
      Computable (fun xs : List BitString =>
        decodeBits (xs.getD 1 [])) :=
    decodeBits_computable.comp (hfield 1)
  have hnumerator :
      Computable (fun xs : List BitString =>
        (decodeBits (xs.getD 2 []) : ℚ)) :=
    computable_nat_to_rat.comp
      (decodeBits_computable.comp (hfield 2))
  have hunit :
      Computable (fun xs : List BitString =>
        ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹) :=
    computable_rational_dyadic_unit.comp hprecision
  have habscissa :
      Computable (fun xs : List BitString =>
        Kolmogorov.bitsValue (xs.getD 0 []) +
          (K : ℚ) *
            ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹) :=
    computable₂_ratAdd.comp hword
      (computable₂_ratMul.comp (Computable.const (K : ℚ)) hunit)
  have hordinate :
      Computable (fun xs : List BitString =>
        (decodeBits (xs.getD 2 []) : ℚ) *
          ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹ - (R : ℚ)) :=
    computable₂_ratSub.comp
      (computable₂_ratMul.comp hnumerator hunit)
      (Computable.const (R : ℚ))
  have hcoord (j : Fin 2) :
      Computable (fun xs : List BitString =>
        if j = 0 then
          Kolmogorov.bitsValue (xs.getD 0 []) +
            (K : ℚ) *
              ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹
        else
          (decodeBits (xs.getD 2 []) : ℚ) *
            ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹ - (R : ℚ)) := by
    fin_cases j
    · simpa using habscissa
    · simpa using hordinate
  have hvector :=
    computable_rational_coordinates
      (fun xs : List BitString => fun j : Fin 2 =>
        if j = 0 then
          Kolmogorov.bitsValue (xs.getD 0 []) +
            (K : ℚ) *
              ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹
        else
          (decodeBits (xs.getD 2 []) : ℚ) *
            ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹ - (R : ℚ))
      hcoord
  exact (rationalEuclideanVectorCode_computable 2).comp hvector

/-- An arbitrary S-bit prefix followed by zero continuation
costs at most S literal bits, one H-bit ordinate, and logarithmic
self-delimiting overhead. Stull (2022), Lemma 15,
first crossing endpoint. -/
theorem indexedReciprocal_zero_continuation_upper
    (a b β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (pref : BitString) (S H : ℕ),
        0 < S → S ≤ H → pref.length = S →
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b
            (reciprocalContinuationAbscissa β pref H 0))
          (dyadicRadius H) : ℝ) ≤
            (H : ℝ) + (S : ℝ) +
              C * Real.logb 2 ((H : ℝ) + 2) + C := by
  classical
  let K : ℕ := Nat.floor β
  obtain ⟨R, hR⟩ :=
    exists_nat_gt (|a| * (1 + (K : ℝ)) + |b|)
  let k : ℕ := 2 * R + 3
  obtain ⟨cFrame, hFrame⟩ :=
    oracleComplexity_framed_le_length_add_log ∅ 3
      (indexedReciprocalZeroGridCode K R)
      (indexedReciprocalZeroGridCode_computable K R)
  let C : ℝ := 100 + 8 * (k : ℝ) + |cFrame|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCseven : (7 : ℝ) ≤ C := by
    dsimp [C]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hk, abs_nonneg cFrame]
  have hCconst :
      7 * (k : ℝ) + 50 + cFrame ≤ C := by
    dsimp [C]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hk, le_abs_self cFrame]
  refine ⟨C, hC, ?_⟩
  intro pref S H hS hSH hpref
  let x : ℝ := reciprocalContinuationAbscissa β pref H 0
  let y : ℝ := a * x + b
  let e : ℕ :=
    (⌊y * (2 : ℝ) ^ H⌋ + (R : ℤ) * (2 : ℤ) ^ H).toNat
  let xs : List BitString := [pref, natBits H, natBits e]
  let q : Fin 2 → ℚ := fun j =>
    if j = 0 then
      Kolmogorov.bitsValue pref +
        (K : ℚ) * ((2 : ℚ) ^ H)⁻¹
    else
      realDyadicFloor y H
  have hxEq :
      x = ((Kolmogorov.bitsValue pref : ℚ) : ℝ) +
        (K : ℝ) * dyadicRadius H := by
    simp [x, K, reciprocalContinuationAbscissa]
  have hbits := indexedReciprocalZero_bitsValue_bounds pref
  have hradius : dyadicRadius H ≤ 1 := by
    have hh := dyadicRadius_antitone (Nat.zero_le H)
    simpa [dyadicRadius] using hh
  have hxNonneg : 0 ≤ x := by
    rw [hxEq]
    exact add_nonneg hbits.1
      (mul_nonneg (Nat.cast_nonneg K) (dyadicRadius_pos H).le)
  have hxUpper : x ≤ 1 + (K : ℝ) := by
    rw [hxEq]
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hm := mul_le_mul_of_nonneg_left hradius hK
    nlinarith only [hbits.2, hm]
  have hxAbs : |x| ≤ 1 + (K : ℝ) := by
    rw [abs_of_nonneg hxNonneg]
    exact hxUpper
  have hyBound : |y| ≤ (R : ℝ) := by
    change |a * x + b| ≤ (R : ℝ)
    calc
      |a * x + b| ≤ |a * x| + |b| := abs_add_le _ _
      _ = |a| * |x| + |b| := by rw [abs_mul]
      _ ≤ |a| * (1 + (K : ℝ)) + |b| := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hxAbs (abs_nonneg a)) le_rfl
      _ ≤ (R : ℝ) := hR.le
  have hyInterval : -(R : ℝ) ≤ y ∧ y ≤ (R : ℝ) :=
    abs_le.mp hyBound
  have hpowNonneg : (0 : ℝ) ≤ (2 : ℝ) ^ H := by positivity
  have hLoReal :=
    mul_le_mul_of_nonneg_right hyInterval.1 hpowNonneg
  have hHiReal :=
    mul_le_mul_of_nonneg_right hyInterval.2 hpowNonneg
  have hFloorLo :
      -((R : ℤ) * (2 : ℤ) ^ H) ≤ ⌊y * (2 : ℝ) ^ H⌋ := by
    apply Int.le_floor.mpr
    have hcast :
        ((-((R : ℤ) * (2 : ℤ) ^ H) : ℤ) : ℝ) =
          -(R : ℝ) * (2 : ℝ) ^ H := by
      push_cast
      ring
    rw [hcast]
    exact hLoReal
  have hFloorHi :
      ⌊y * (2 : ℝ) ^ H⌋ ≤ (R : ℤ) * (2 : ℤ) ^ H := by
    have hcast :
        ((((R : ℤ) * (2 : ℤ) ^ H + 1 : ℤ) : ℝ)) =
          (R : ℝ) * (2 : ℝ) ^ H + 1 := by
      push_cast
      ring
    have hh :
        ⌊y * (2 : ℝ) ^ H⌋ <
          (R : ℤ) * (2 : ℤ) ^ H + 1 :=
      (Int.floor_lt).mpr (by rw [hcast]; linarith only [hHiReal])
    omega
  have heNonneg :
      0 ≤ ⌊y * (2 : ℝ) ^ H⌋ + (R : ℤ) * (2 : ℤ) ^ H := by
    omega
  have heEq :
      ((e : ℕ) : ℤ) =
        ⌊y * (2 : ℝ) ^ H⌋ + (R : ℤ) * (2 : ℤ) ^ H :=
    Int.toNat_of_nonneg heNonneg
  have heIntUpper :
      ⌊y * (2 : ℝ) ^ H⌋ + (R : ℤ) * (2 : ℤ) ^ H ≤
        (((2 * R) * 2 ^ H : ℕ) : ℤ) := by
    calc
      _ ≤ (R : ℤ) * (2 : ℤ) ^ H +
          (R : ℤ) * (2 : ℤ) ^ H :=
        add_le_add hFloorHi le_rfl
      _ = (((2 * R) * 2 ^ H : ℕ) : ℤ) := by
        push_cast
        ring
  have heUpper : e ≤ (2 * R) * 2 ^ H := by
    have hh :
        ((e : ℕ) : ℤ) ≤ (((2 * R) * 2 ^ H : ℕ) : ℤ) := by
      rw [heEq]
      exact heIntUpper
    exact_mod_cast hh
  have heRat :
      (e : ℚ) = (⌊y * (2 : ℝ) ^ H⌋ : ℚ) +
        (R : ℚ) * (2 : ℚ) ^ H := by
    exact_mod_cast heEq
  have hordinate :
      (e : ℚ) * ((2 : ℚ) ^ H)⁻¹ - (R : ℚ) =
        realDyadicFloor y H := by
    rw [heRat]
    unfold realDyadicFloor
    have hne : (2 : ℚ) ^ H ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hCoeff : 2 * R ≤ 2 ^ k := by
    have hnat := indexedReciprocalZero_nat_lt_two_pow (2 * R)
    change 2 * R ≤ 2 ^ (2 * R + 3)
    rw [pow_add]
    norm_num
    omega
  have hePower : e < 2 ^ (H + k + 1) := by
    have heMiddle : e ≤ 2 ^ (H + k) := by
      calc
        e ≤ (2 * R) * 2 ^ H := heUpper
        _ ≤ 2 ^ k * 2 ^ H := Nat.mul_le_mul_right _ hCoeff
        _ = 2 ^ (H + k) := by rw [pow_add]; ring
    calc
      e ≤ 2 ^ (H + k) := heMiddle
      _ < 2 ^ (H + k + 1) := by
        rw [show H + k + 1 = (H + k) + 1 by omega, pow_succ]
        have hp : 0 < 2 ^ (H + k) := by positivity
        omega
  have heBits :
      (Nat.bits e).length ≤ H + k + 1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hePower
  have hxs : xs.length = 3 := by simp [xs]
  have hread0 : xs.getD 0 [] = pref := by simp [xs]
  have hread1 : decodeBits (xs.getD 1 []) = H := by
    simp [xs, natBits, decodeBits_natBits]
  have hread2 : decodeBits (xs.getD 2 []) = e := by
    simp [xs, natBits, decodeBits_natBits]
  have hdecoder :
      indexedReciprocalZeroGridCode K R xs =
        rationalEuclideanVectorCode 2 q := by
    unfold indexedReciprocalZeroGridCode
    apply congrArg (rationalEuclideanVectorCode 2)
    funext j
    fin_cases j
    · change
        Kolmogorov.bitsValue (xs.getD 0 []) +
          (K : ℚ) *
            ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹ =
        Kolmogorov.bitsValue pref +
          (K : ℚ) * ((2 : ℚ) ^ H)⁻¹
      rw [hread0, hread1]
    · change
        (decodeBits (xs.getD 2 []) : ℚ) *
          ((2 : ℚ) ^ decodeBits (xs.getD 1 []))⁻¹ -
            (R : ℚ) = realDyadicFloor y H
      rw [hread1, hread2]
      exact hordinate
  have hqzero : ((q 0 : ℚ) : ℝ) = x := by
    change
      ((Kolmogorov.bitsValue pref +
        (K : ℚ) * ((2 : ℚ) ^ H)⁻¹ : ℚ) : ℝ) = x
    rw [hxEq]
    simp [dyadicRadius, inv_pow]
  have hqone : ((q 1 : ℚ) : ℝ) = (realDyadicFloor y H : ℝ) := by
    simp [q]
  have hdistSq :
      dist (rationalEuclideanPoint q) (linePoint a b x) ^ 2 =
        dist (realDyadicFloor y H : ℝ) y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [rationalEuclideanPoint_apply,
      linePoint_zero, linePoint_one]
    change
      dist (q 0 : ℝ) x ^ 2 +
        dist (q 1 : ℝ) y ^ 2 =
          dist (realDyadicFloor y H : ℝ) y ^ 2
    rw [hqzero, hqone, dist_self]
    ring
  have hdist :
      dist (rationalEuclideanPoint q) (linePoint a b x) =
        dist (realDyadicFloor y H : ℝ) y := by
    calc
      _ = Real.sqrt
          (dist (rationalEuclideanPoint q) (linePoint a b x) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
      _ = Real.sqrt (dist (realDyadicFloor y H : ℝ) y ^ 2) := by
        rw [hdistSq]
      _ = dist (realDyadicFloor y H : ℝ) y :=
        Real.sqrt_sq dist_nonneg
  have hnear :
      dist (rationalEuclideanPoint q) (linePoint a b x) <
        dyadicRadius H := by
    rw [hdist, Real.dist_eq, abs_sub_comm]
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error y H
    rw [abs_of_nonneg hlo]
    exact hhi
  have hprecision :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius H) : ℝ) ≤
        (oracleComplexity ∅ (rationalEuclideanVectorCode 2 q) : ℝ) := by
    exact_mod_cast
      (euclideanPrecisionComplexity_le_rationalVectorCode
        ∅ 2 (linePoint a b x) H q hnear)
  have hframe :
      (oracleComplexity ∅ (rationalEuclideanVectorCode 2 q) : ℝ) ≤
        ((xs.map List.length).sum : ℝ) +
          6 * Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) +
            cFrame := by
    have hRaw := hFrame xs hxs
    rw [hdecoder] at hRaw
    have hSix : (2 : ℝ) * 3 = 6 := by norm_num
    simpa only [Nat.cast_ofNat, hSix] using hRaw
  let L : ℝ := Real.logb 2 ((H : ℝ) + 2)
  have hLnonneg : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith only [hh]
  have hLlinear : L ≤ (H : ℝ) + 2 :=
    indexedReciprocalZero_log_linear H
  have hBitsH :
      ((Nat.bits H).length : ℝ) ≤ L + 1 := by
    have hh := length_bits_le_logb_add_one H
    have hmono :
        Real.logb 2 ((H : ℝ) + 1) ≤ L := by
      dsimp only [L]
      exact Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity)
        (by linarith)
    linarith only [hh, hmono]
  have hBitsE :
      ((Nat.bits e).length : ℝ) ≤ (H : ℝ) + (k : ℝ) + 1 := by
    exact_mod_cast heBits
  have hlen :
      ((xs.map List.length).sum : ℝ) =
        (S : ℝ) +
          ((Nat.bits H).length : ℝ) +
          ((Nat.bits e).length : ℝ) := by
    simp [xs, natBits, hpref, add_assoc, add_comm]
  have hlength :
      ((xs.map List.length).sum : ℝ) ≤
        (S : ℝ) + (H : ℝ) + L + (k : ℝ) + 2 := by
    linarith only [hlen, hBitsH, hBitsE]
  have hSHreal : (S : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast hSH
  have hlengthLinear :
      ((xs.map List.length).sum : ℝ) + 2 ≤
        3 * (H : ℝ) + (k : ℝ) + 6 := by
    linarith only [hlength, hSHreal, hLlinear]
  have hcoeffNat : k + 10 ≤ 2 ^ (k + 6) := by
    have hh := indexedReciprocalZero_nat_lt_two_pow (k + 5)
    rw [show k + 6 = (k + 5) + 1 by omega, pow_succ]
    omega
  have hcoeffReal :
      (k : ℝ) + 10 ≤ (2 : ℝ) ^ (k + 6) := by
    exact_mod_cast hcoeffNat
  have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hkNonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlengthProduct :
      ((xs.map List.length).sum : ℝ) + 2 ≤
        (2 : ℝ) ^ (k + 6) * ((H : ℝ) + 2) := by
    have hsmall :
        3 * (H : ℝ) + (k : ℝ) + 6 ≤
          ((k : ℝ) + 10) * ((H : ℝ) + 2) := by
      nlinarith only [hHnonneg, hkNonneg,
        mul_nonneg hkNonneg hHnonneg]
    have hlarge :=
      mul_le_mul_of_nonneg_right hcoeffReal
        (by linarith only [hHnonneg] :
          (0 : ℝ) ≤ (H : ℝ) + 2)
    exact hlengthLinear.trans (hsmall.trans hlarge)
  have hlogPower :
      Real.logb 2 ((2 : ℝ) ^ (k + 6)) = (k : ℝ) + 6 := by
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    push_cast
    ring
  have hlogProduct :
      Real.logb 2
          ((2 : ℝ) ^ (k + 6) * ((H : ℝ) + 2)) =
        (k : ℝ) + 6 + L := by
    rw [Real.logb_mul
      (by positivity : (2 : ℝ) ^ (k + 6) ≠ 0)
      (by positivity : ((H : ℝ) + 2) ≠ 0), hlogPower]
  have hlogLength :
      Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) ≤
        L + (k : ℝ) + 6 := by
    have hh :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) <
          ((xs.map List.length).sum : ℝ) + 2)
        hlengthProduct
    rw [hlogProduct] at hh
    linarith only [hh]
  have htotal :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius H) : ℝ) ≤
          (H : ℝ) + (S : ℝ) + 7 * L +
            7 * (k : ℝ) + 50 + cFrame := by
    linarith only [hprecision, hframe, hlength, hlogLength]
  have hClog : 7 * L ≤ C * L :=
    mul_le_mul_of_nonneg_right hCseven hLnonneg
  change
    (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius H) : ℝ) ≤
        (H : ℝ) + (S : ℝ) + C * L + C
  linarith only [htotal, hClog, hCconst]

/-- A finite normalized-cost crossing selects one continuation
with a lower estimate throughout the copy-precision block and
an upper witness at a precision in that block.
Stull (2022), Lemmas 15 and 20(2). -/
theorem indexedReciprocal_crossing_at_stage
    (P : ℕ → PlanePoint) (m S H : ℕ)
    (target delta : ℝ)
    (hS : 0 < S) (hSH : S ≤ H) (hdelta : 0 < delta)
    (hStart : finitePrecisionMinimum P 0 S H ≤ target + delta)
    (hEnd : target - delta ≤ finitePrecisionMinimum P m S H)
    (hStep : ∀ n, n < m →
      |finitePrecisionMinimum P (n + 1) S H -
        finitePrecisionMinimum P n S H| < delta) :
    ∃ n, n ≤ m ∧
      (∀ r, S ≤ r → r ≤ H →
        (target - delta) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P n) (dyadicRadius r) : ℝ)) ∧
      ∃ r, S ≤ r ∧ r ≤ H ∧
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P n) (dyadicRadius r) : ℝ) ≤
            (target + delta) * (r : ℝ) := by
  exact finitePrecisionMinimum_selects_block P m S H hS hSH
    target delta hdelta hStart hEnd hStep


/-- A zero-continuation upper bound at the right endpoint and a
full-continuation lower bound throughout the block imply rate
bounds for their finite normalized minima. The positive precision
witness for each minimum is essential.
Stull (2022), Lemmas 15 and 20, endpoint estimates. -/
theorem indexedReciprocal_endpoint_rates
    (P : ℕ → PlanePoint) (m S H j : ℕ)
    (target : ℝ) (tau : ℕ → ℚ)
    (hS : 0 < S) (hSH : S ≤ H)
    (htau : 0 ≤ (tau j : ℝ))
    (hUpperZero :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (P 0) (dyadicRadius H) : ℝ) ≤
          (target + (tau j : ℝ) / 4) * (H : ℝ))
    (hLower : ∀ r, S ≤ r → r ≤ H →
      (target - (tau j : ℝ) / 4) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P m) (dyadicRadius r) : ℝ)) :
    finitePrecisionMinimum P 0 S H ≤ target + (tau j : ℝ) / 2 ∧
      target - (tau j : ℝ) / 2 ≤
        finitePrecisionMinimum P m S H := by
  obtain ⟨_, _, _, _, hAll0⟩ :=
    finitePrecisionMinimum_attained P 0 S H hSH
  obtain ⟨r1, hr1S, hr1H, hEq1, _⟩ :=
    finitePrecisionMinimum_attained P m S H hSH
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hS hSH)
  have hr1pos : (0 : ℝ) < (r1 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hS hr1S)
  have hZero :
      finitePrecisionMinimum P 0 S H ≤
        target + (tau j : ℝ) / 4 := by
    have hAt := hAll0 H hSH le_rfl
    have hRatio :
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P 0) (dyadicRadius H) : ℝ) / (H : ℝ) ≤
            target + (tau j : ℝ) / 4 :=
      (div_le_iff₀ hHpos).mpr hUpperZero
    exact hAt.trans hRatio
  have hComplete :
      target - (tau j : ℝ) / 4 ≤
        finitePrecisionMinimum P m S H := by
    rw [hEq1]
    exact (le_div_iff₀ hr1pos).mpr (hLower r1 hr1S hr1H)
  have htauQuarter : 0 ≤ (tau j : ℝ) / 4 :=
    div_nonneg htau (by norm_num)
  constructor
  · linarith only [hZero, htauQuarter]
  · linarith only [hComplete, htauQuarter]

end Kolmogorov.PointToSet
