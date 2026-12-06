/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRandomness
import EffectiveDimension.Spectrum.SlopeInsertion
import EffectiveDimension.Euclidean.ReconstructionCoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite reciprocal continuations on planar lines

A signed dyadic normalization places the reciprocal of any nonzero
slope in the first eighth of the unit interval. Finite continuations
consist of zeros followed by canonical fractional reciprocal digits.
The exact finite-word identities use terminating dyadic representations,
rather than the untruncated infinite reciprocal shift.

Reference: D. M. Stull, The Dimension Spectrum Conjecture for
Planar Lines, ICALP 2022, Section 5 and Lemma 20.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

private theorem reciprocal_nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

/-- Any nonzero slope admits a signed dyadic multiple of its
reciprocal strictly in the first binary octant.
Stull (2022), Section 5 and Lemma 20, normalization. -/
theorem exists_reciprocal_dyadic_normalization
    (a : ℝ) (ha : a ≠ 0) :
    ∃ (k : ℕ) (sign : ℤ),
      (sign = 1 ∨ sign = -1) ∧
      0 < ((sign : ℝ) * ((2 : ℝ) ^ k)⁻¹) / a ∧
      ((sign : ℝ) * ((2 : ℝ) ^ k)⁻¹) / a < 1 / 8 := by
  have habs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / |a|)
  have hpow : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast reciprocal_nat_lt_two_pow k
  have hlarge : (8 : ℝ) / |a| < (2 : ℝ) ^ k :=
    hk.trans hpow
  have hden : 0 < |a| * (2 : ℝ) ^ k :=
    mul_pos habs (by positivity)
  have height : (8 : ℝ) < |a| * (2 : ℝ) ^ k := by
    have hh := (div_lt_iff₀ habs).mp hlarge
    nlinarith only [hh]
  have hunit :
      0 < (1 : ℝ) / (|a| * (2 : ℝ) ^ k) ∧
      (1 : ℝ) / (|a| * (2 : ℝ) ^ k) < 1 / 8 := by
    constructor
    · exact div_pos (by norm_num) hden
    · exact (div_lt_div_iff₀ hden
        (by norm_num : (0 : ℝ) < 8)).mpr (by
          nlinarith only [height])
  by_cases hapos : 0 < a
  · have hform :
        ((1 : ℝ) * ((2 : ℝ) ^ k)⁻¹) / a =
          (1 : ℝ) / (|a| * (2 : ℝ) ^ k) := by
      rw [abs_of_pos hapos]
      field_simp [ha]
    refine ⟨k, 1, Or.inl rfl, ?_, ?_⟩
    · rw [Int.cast_one]
      rw [hform]
      exact hunit.1
    · rw [Int.cast_one]
      rw [hform]
      exact hunit.2
  · have haneg : a < 0 :=
      lt_of_le_of_ne (le_of_not_gt hapos) ha
    have hform :
        ((-1 : ℝ) * ((2 : ℝ) ^ k)⁻¹) / a =
          (1 : ℝ) / (|a| * (2 : ℝ) ^ k) := by
      rw [abs_of_neg haneg]
      field_simp [ha]
    refine ⟨k, -1, Or.inr rfl, ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_one]
      rw [hform]
      exact hunit.1
    · rw [Int.cast_neg, Int.cast_one]
      rw [hform]
      exact hunit.2

/-- A copied segment has m-n zero bits followed by the first n
canonical reciprocal digits. Stull (2022), Lemma 20. -/
noncomputable def reciprocalContinuationWord
    (β : ℝ) (m n : ℕ) : BitString :=
  List.replicate (m - n) false ++
    binaryPrefix (signedBinaryBit β) n

/-- A continuation of n digits within a width m has length m.
Stull (2022), Lemma 20, finite word length. -/
theorem reciprocalContinuationWord_length
    (β : ℝ) (m n : ℕ) (hnm : n ≤ m) :
    (reciprocalContinuationWord β m n).length = m := by
  simp only [reciprocalContinuationWord, List.length_append,
    List.length_replicate, binaryPrefix_length]
  exact Nat.sub_add_cancel hnm

/-- Taking the initial m-n positions returns only zeros.
Stull (2022), Lemma 20, half-open indices. -/
theorem reciprocalContinuationWord_take_zeros
    (β : ℝ) (m n : ℕ) :
    (reciprocalContinuationWord β m n).take (m - n) =
      List.replicate (m - n) false := by
  unfold reciprocalContinuationWord
  exact List.take_left' (by simp)

/-- Dropping m-n positions returns exactly the first n
canonical digits of the reciprocal.
Stull (2022), Lemma 20, half-open indices. -/
theorem reciprocalContinuationWord_drop_zeros
    (β : ℝ) (m n : ℕ) :
    (reciprocalContinuationWord β m n).drop (m - n) =
      binaryPrefix (signedBinaryBit β) n := by
  unfold reciprocalContinuationWord
  exact List.drop_left' (by simp)

/-- At n=0 the entire continuation is zero.
Stull (2022), Lemma 20. -/
theorem reciprocalContinuationWord_zero
    (β : ℝ) (m : ℕ) :
    reciprocalContinuationWord β m 0 =
      List.replicate m false := by
  simp [reciprocalContinuationWord, binaryPrefix]

/-- At n=m the continuation is exactly the reciprocal prefix.
Stull (2022), Lemma 20. -/
theorem reciprocalContinuationWord_full
    (β : ℝ) (m : ℕ) :
    reciprocalContinuationWord β m m =
      binaryPrefix (signedBinaryBit β) m := by
  simp [reciprocalContinuationWord]

private theorem reciprocal_bitsNum_cons_false (v : BitString) :
    Kolmogorov.bitsNum (false :: v) = Kolmogorov.bitsNum v := by
  simp [Kolmogorov.bitsNum]

private theorem reciprocal_bitsNum_false_prefix
    (k : ℕ) (v : BitString) :
    Kolmogorov.bitsNum (List.replicate k false ++ v) =
      Kolmogorov.bitsNum v := by
  induction k with
  | zero => simp
  | succ k ih =>
      change Kolmogorov.bitsNum
        (false :: (List.replicate k false ++ v)) =
          Kolmogorov.bitsNum v
      rw [reciprocal_bitsNum_cons_false, ih]

private theorem reciprocal_bitsNum_append (u v : BitString) :
    Kolmogorov.bitsNum (u ++ v) =
      2 ^ v.length * Kolmogorov.bitsNum u +
        Kolmogorov.bitsNum v := by
  induction v using List.reverseRecOn with
  | nil =>
      simp [Kolmogorov.bitsNum]
  | append_singleton v b ih =>
      calc
        Kolmogorov.bitsNum (u ++ (v ++ [b])) =
            2 * Kolmogorov.bitsNum (u ++ v) +
              (if b then 1 else 0) := by
                rw [← List.append_assoc,
                  Kolmogorov.bitsNum_append_singleton]
        _ = 2 ^ (v ++ [b]).length * Kolmogorov.bitsNum u +
              Kolmogorov.bitsNum (v ++ [b]) := by
                rw [ih, Kolmogorov.bitsNum_append_singleton]
                simp only [List.length_append, List.length_singleton,
                  Nat.add_one]
                rw [pow_succ]
                ring

private theorem reciprocal_bitsNum_lt_pow (v : BitString) :
    Kolmogorov.bitsNum v < 2 ^ v.length := by
  induction v using List.reverseRecOn with
  | nil =>
      norm_num [Kolmogorov.bitsNum]
  | append_singleton v b ih =>
      rw [Kolmogorov.bitsNum_append_singleton,
        List.length_append, List.length_singleton]
      simp only [Nat.add_one]
      rw [pow_succ]
      cases b <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        omega

theorem reciprocal_bitsValue_append (u v : BitString) :
    Kolmogorov.bitsValue (u ++ v) =
      Kolmogorov.bitsValue u +
        Kolmogorov.bitsValue v * ((2 : ℚ) ^ u.length)⁻¹ := by
  have hu : (2 : ℚ) ^ u.length ≠ 0 := by positivity
  have hv : (2 : ℚ) ^ v.length ≠ 0 := by positivity
  simp only [Kolmogorov.bitsValue, reciprocal_bitsNum_append,
    List.length_append]
  push_cast
  rw [pow_add]
  field_simp [hu, hv]

/-- The first n canonical binary digits of a real in the
unit interval encode its scaled natural floor.
Stull (2022), Lemma 20, dyadic truncation. -/
theorem reciprocal_signed_prefix_floor
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (n : ℕ) :
    Nat.floor ((2 : ℝ) ^ n * β) =
      Kolmogorov.bitsNum (binaryPrefix (signedBinaryBit β) n) := by
  have hzero : ⌊β⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa only [Int.cast_zero] using hβ0
    · simpa only [Int.cast_zero, zero_add] using hβ1
  have hInt := signedBinaryPrefix_floor_num β n
  rw [hzero] at hInt
  simp only [mul_zero, zero_add] at hInt
  have hnonneg : 0 ≤ (2 : ℝ) ^ n * β :=
    mul_nonneg (by positivity) hβ0
  rw [Nat.floor_eq_iff hnonneg]
  have hlo :
      ((Kolmogorov.bitsNum
        (binaryPrefix (signedBinaryBit β) n) : ℤ) : ℝ) ≤
          (2 : ℝ) ^ n * β := by
    rw [← hInt]
    exact Int.floor_le _
  have hhi :
      (2 : ℝ) ^ n * β <
        ((Kolmogorov.bitsNum
          (binaryPrefix (signedBinaryBit β) n) : ℤ) : ℝ) + 1 := by
    rw [← hInt]
    exact Int.lt_floor_add_one _
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

/-- The finite continuation is the natural scaled floor divided
by the width- m denominator. Stull (2022), Lemma 20,
exact finite-prefix equivalence. -/
theorem reciprocalContinuationWord_value
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n : ℕ) (hnm : n ≤ m) :
    Kolmogorov.bitsValue (reciprocalContinuationWord β m n) =
      (Nat.floor ((2 : ℝ) ^ n * β) : ℚ) / (2 : ℚ) ^ m := by
  have hn : Nat.floor ((2 : ℝ) ^ n * β) =
      Kolmogorov.bitsNum
        (binaryPrefix (signedBinaryBit β) n) :=
    reciprocal_signed_prefix_floor β hβ.1.le
      (lt_trans hβ.2 (by norm_num)) n
  unfold Kolmogorov.bitsValue
  rw [reciprocalContinuationWord_length β m n hnm]
  change
    (Kolmogorov.bitsNum
        (List.replicate (m - n) false ++
          binaryPrefix (signedBinaryBit β) n) : ℚ) /
      (2 : ℚ) ^ m = _
  rw [reciprocal_bitsNum_false_prefix, ← hn]

/-- The finite numerator is smaller than 2 to the power n,
so the continuation does not carry into its preceding word.
Stull (2022), Lemma 20, no-carry estimate. -/
theorem reciprocalContinuation_numerator_lt_pow
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (n : ℕ) :
    Nat.floor ((2 : ℝ) ^ n * β) < 2 ^ n := by
  have hβone : β < 1 := lt_trans hβ.2 (by norm_num)
  have hnonneg : 0 ≤ (2 : ℝ) ^ n * β :=
    mul_nonneg (by positivity) hβ.1.le
  apply (Nat.floor_lt hnonneg).mpr
  have h := mul_lt_mul_of_pos_left hβone
    (show 0 < (2 : ℝ) ^ n by positivity)
  exact_mod_cast (by simpa only [mul_one] using h : (2 : ℝ) ^ n * β < (2 : ℝ) ^ n)

private theorem reciprocal_bitsValue_unit (v : BitString) :
    0 ≤ ((Kolmogorov.bitsValue v : ℚ) : ℝ) ∧
      ((Kolmogorov.bitsValue v : ℚ) : ℝ) < 1 := by
  have hp : 0 < (2 : ℝ) ^ v.length := by positivity
  have hnum : (Kolmogorov.bitsNum v : ℝ) <
      (2 : ℝ) ^ v.length := by
    exact_mod_cast reciprocal_bitsNum_lt_pow v
  have hvalue :
      ((Kolmogorov.bitsValue v : ℚ) : ℝ) =
        (Kolmogorov.bitsNum v : ℝ) / (2 : ℝ) ^ v.length := by
    rw [Kolmogorov.bitsValue]
    push_cast
    ring
  rw [hvalue]
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hp.le
  · exact (div_lt_iff₀ hp).mpr
      (by simpa only [one_mul] using hnum)

/-- The exact dyadic abscissa determined by a finite reciprocal
word relative to the already selected prefix.
Stull (2022), Lemma 20. -/
noncomputable def reciprocalContinuationAbscissa
    (β : ℝ) (w : BitString) (H n : ℕ) : ℝ :=
  ((Kolmogorov.bitsValue w : ℚ) : ℝ) +
    (Nat.floor ((2 : ℝ)^n * β) : ℝ) * dyadicRadius H

/-- The continued word has the required length and its
ideal reciprocal offset differs from the dyadic truncation
by less than one H-grid cell. Stull (2022), Lemma 20. -/
theorem reciprocalContinuation_precision
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n H : ℕ) (hnm : n ≤ m) (_hmH : m ≤ H)
    (w : BitString) (_hw : w.length = H - m) :
    (reciprocalContinuationWord β m n).length = m ∧
    0 ≤ ((Kolmogorov.bitsValue w : ℚ) : ℝ) +
        β * (2 : ℝ)^n * dyadicRadius H -
          reciprocalContinuationAbscissa β w H n ∧
    ((Kolmogorov.bitsValue w : ℚ) : ℝ) +
        β * (2 : ℝ)^n * dyadicRadius H -
          reciprocalContinuationAbscissa β w H n <
            dyadicRadius H := by
  have hword := reciprocalContinuationWord_length β m n hnm
  have hnonneg : 0 ≤ (2 : ℝ) ^ n * β :=
    mul_nonneg (by positivity) hβ.1.le
  have hfloorLow : (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) ≤
      (2 : ℝ) ^ n * β := Nat.floor_le hnonneg
  have hfloorHigh : (2 : ℝ) ^ n * β <
      (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff :
      0 ≤ β * (2 : ℝ) ^ n -
          (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) ∧
      β * (2 : ℝ) ^ n -
          (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) < 1 := by
    constructor <;> nlinarith only [hfloorLow, hfloorHigh]
  have heq :
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) +
        β * (2 : ℝ) ^ n * dyadicRadius H -
          reciprocalContinuationAbscissa β w H n =
      (β * (2 : ℝ) ^ n -
        (Nat.floor ((2 : ℝ) ^ n * β) : ℝ)) *
          dyadicRadius H := by
    dsimp only [reciprocalContinuationAbscissa]
    ring
  have hrad : 0 < dyadicRadius H := dyadicRadius_pos H
  refine ⟨hword, ?_, ?_⟩
  · rw [heq]
    exact mul_nonneg hdiff.1 hrad.le
  · rw [heq]
    have hh := mul_lt_mul_of_pos_right hdiff.2 hrad
    simpa only [one_mul] using hh

/-- Appending the length-m reciprocal continuation to the
already selected length-(H-m) prefix reproduces exactly the
rational value of the dyadic abscissa, without carry.
Stull (2022), Lemma 20, finite-prefix equivalence. -/
theorem reciprocalContinuationAbscissa_word_value
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n H : ℕ) (hnm : n ≤ m) (hmH : m ≤ H)
    (w : BitString) (hw : w.length = H - m) :
    reciprocalContinuationAbscissa β w H n =
      ((Kolmogorov.bitsValue
        (w ++ reciprocalContinuationWord β m n) : ℚ) : ℝ) := by
  have hpow :
      (2 : ℚ) ^ m * (2 : ℚ) ^ (H - m) =
        (2 : ℚ) ^ H := by
    rw [← pow_add, Nat.add_sub_of_le hmH]
  have hratio :
      Kolmogorov.bitsValue
        (w ++ reciprocalContinuationWord β m n) =
      Kolmogorov.bitsValue w +
        (Nat.floor ((2 : ℝ) ^ n * β) : ℚ) / (2 : ℚ) ^ H := by
    calc
      _ = Kolmogorov.bitsValue w +
            Kolmogorov.bitsValue
              (reciprocalContinuationWord β m n) *
              ((2 : ℚ) ^ w.length)⁻¹ :=
        reciprocal_bitsValue_append w _
      _ = Kolmogorov.bitsValue w +
            ((Nat.floor ((2 : ℝ) ^ n * β) : ℚ) /
              (2 : ℚ) ^ m) *
              ((2 : ℚ) ^ (H - m))⁻¹ := by
        rw [reciprocalContinuationWord_value β hβ m n hnm, hw]
      _ = Kolmogorov.bitsValue w +
            (Nat.floor ((2 : ℝ) ^ n * β) : ℚ) /
              (2 : ℚ) ^ H := by
        rw [← hpow]
        field_simp
  have hcast :
      (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) * dyadicRadius H =
        (((Nat.floor ((2 : ℝ) ^ n * β) : ℚ) /
          (2 : ℚ) ^ H : ℚ) : ℝ) := by
    simp only [dyadicRadius, inv_pow]
    push_cast
    ring
  dsimp only [reciprocalContinuationAbscissa]
  rw [hcast]
  exact_mod_cast hratio.symm

/-- The constructed dyadic abscissa lies in the half-open unit
interval, for every compatible preceding prefix and width.
Stull (2022), Lemma 20, no-carry range. -/
theorem reciprocalContinuationAbscissa_bounds
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n H : ℕ) (hnm : n ≤ m) (hmH : m ≤ H)
    (w : BitString) (hw : w.length = H - m) :
    0 ≤ reciprocalContinuationAbscissa β w H n ∧
      reciprocalContinuationAbscissa β w H n < 1 := by
  rw [reciprocalContinuationAbscissa_word_value
    β hβ m n H hnm hmH w hw]
  exact reciprocal_bitsValue_unit _

/-- The H-precision dyadic grid is exactly the rational
value of the corresponding H-bit continuation word.
Stull (2022), Lemma 20, exact dyadic floor. -/
theorem reciprocalContinuationAbscissa_grid
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n H : ℕ) (hnm : n ≤ m) (hmH : m ≤ H)
    (w : BitString) (hw : w.length = H - m) :
    realDyadicFloor (reciprocalContinuationAbscissa β w H n) H =
      Kolmogorov.bitsValue
        (w ++ reciprocalContinuationWord β m n) := by
  let u : BitString := w ++ reciprocalContinuationWord β m n
  have hu : u.length = H := by
    dsimp only [u]
    rw [List.length_append, hw,
      reciprocalContinuationWord_length β m n hnm]
    omega
  have hx :
      reciprocalContinuationAbscissa β w H n =
        ((Kolmogorov.bitsValue u : ℚ) : ℝ) :=
    reciprocalContinuationAbscissa_word_value β hβ m n H
      hnm hmH w hw
  have hrat :
      ((Kolmogorov.bitsValue u : ℚ) : ℝ) =
        (Kolmogorov.bitsNum u : ℝ) / (2 : ℝ) ^ H := by
    rw [Kolmogorov.bitsValue, hu]
    push_cast
    ring
  have hP : (2 : ℝ) ^ H ≠ 0 := by positivity
  have hscale :
      reciprocalContinuationAbscissa β w H n * (2 : ℝ) ^ H =
        (Kolmogorov.bitsNum u : ℝ) := by
    rw [hx, hrat]
    field_simp [hP]
  have hfloor :
      ⌊reciprocalContinuationAbscissa β w H n * (2 : ℝ) ^ H⌋ =
        (Kolmogorov.bitsNum u : ℤ) := by
    rw [hscale]
    apply Int.floor_eq_iff.mpr
    constructor
    · norm_cast
    · norm_cast
      exact Nat.lt_succ_self _
  unfold realDyadicFloor
  rw [hfloor]
  rw [Kolmogorov.bitsValue, hu]
  simp only [Int.cast_natCast]
  rfl

/-- The length-H continuation is the exact canonical H-bit
prefix of its dyadic abscissa, including n=0 and n=m.
Stull (2022), Lemma 20, finite-prefix identity. -/
theorem reciprocalContinuationAbscissa_signed_prefix
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (m n H : ℕ) (hnm : n ≤ m) (hmH : m ≤ H)
    (w : BitString) (hw : w.length = H - m) :
    binaryPrefix (signedBinaryBit
      (reciprocalContinuationAbscissa β w H n)) H =
        w ++ reciprocalContinuationWord β m n := by
  let x : ℝ := reciprocalContinuationAbscissa β w H n
  let u : BitString := w ++ reciprocalContinuationWord β m n
  have hlen : u.length = H := by
    dsimp only [u]
    rw [List.length_append, hw,
      reciprocalContinuationWord_length β m n hnm]
    omega
  have hbounds := reciprocalContinuationAbscissa_bounds
    β hβ m n H hnm hmH w hw
  have hreal : binaryReal (signedBinaryBit x) = x :=
    binaryReal_signedBinaryBit x hbounds.1 hbounds.2
  have hfloor : realDyadicFloor x H = Kolmogorov.bitsValue u :=
    reciprocalContinuationAbscissa_grid
      β hβ m n H hnm hmH w hw
  have hgrid :
      binaryPrefixToGridCode u =
        rationalEuclideanVectorCode 1
          (realDyadicGrid (euclideanOne x) H) := by
    unfold binaryPrefixToGridCode
    congr 1
    funext j
    change Kolmogorov.bitsValue u = realDyadicFloor x H
    exact hfloor.symm
  have hdecode := binaryGridCodeToPrefix_eq_prefix
    (signedBinaryBit x) (signedBinaryBit_canonical x) H
  rw [hreal] at hdecode
  rw [← hgrid] at hdecode
  have hfixed := binaryGridCodeToPrefix_value u
  rw [hlen] at hfixed
  rw [hfixed] at hdecode
  exact hdecode.symm

/-- A finite dyadic abscissa uses the canonical binary choice
with trailing zero digits.
Stull (2022), Lemma 20, canonical expansion. -/
theorem reciprocalContinuationAbscissa_canonical
    (β : ℝ) (w : BitString) (H n : ℕ) :
    HasCanonicalBinaryExpansion
      (signedBinaryBit (reciprocalContinuationAbscissa β w H n)) :=
  signedBinaryBit_canonical _

/-- Replacing the ideal reciprocal shift by its finite
dyadic truncation changes the line ordinate by less than
the magnitude of the slope times one H-grid cell.
Stull (2022), Lemma 20, planar error. -/
theorem reciprocalContinuation_ordinate_error
    (a β lam : ℝ) (ha : a ≠ 0)
    (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (w : BitString) (H n : ℕ) :
    |a * (reciprocalContinuationAbscissa β w H n -
        ((Kolmogorov.bitsValue w : ℚ) : ℝ)) -
        lam * (2 : ℝ) ^ n * dyadicRadius H| <
      |a| * dyadicRadius H := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ n * β :=
    mul_nonneg (by positivity) hβ.1.le
  have hlo : (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) ≤
      (2 : ℝ) ^ n * β := Nat.floor_le hnonneg
  have hhi : (2 : ℝ) ^ n * β <
      (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff :
      0 ≤ β * (2 : ℝ) ^ n -
          (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) ∧
      β * (2 : ℝ) ^ n -
          (Nat.floor ((2 : ℝ) ^ n * β) : ℝ) < 1 := by
    constructor <;> nlinarith only [hlo, hhi]
  have hrad : 0 < dyadicRadius H := dyadicRadius_pos H
  have heq :
      a * (reciprocalContinuationAbscissa β w H n -
          ((Kolmogorov.bitsValue w : ℚ) : ℝ)) -
          lam * (2 : ℝ) ^ n * dyadicRadius H =
        -a * (β * (2 : ℝ) ^ n -
          (Nat.floor ((2 : ℝ) ^ n * β) : ℝ)) *
          dyadicRadius H := by
    rw [← hlam]
    dsimp only [reciprocalContinuationAbscissa]
    ring
  rw [heq, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hdiff.1]
  have hbound := mul_lt_mul_of_pos_right hdiff.2 hrad
  have hapos : 0 < |a| := abs_pos.mpr ha
  have hscaled := mul_lt_mul_of_pos_left hbound hapos
  rw [abs_of_pos hrad]
  nlinarith only [hscaled]

end Kolmogorov.PointToSet
