/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.RationalTranslation
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Line.PointsOnLines
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import KolmogorovMathlib.PointToSet.ComputableMetric.StaticDimensions
import EffectiveDimension.Euclidean.AlmostEveryRealFullDimension

/-!
# Effective dimension spectrum of planar affine lines

The line coordinates are (slope, intercept) and the points on it
are (abscissa, ordinate). Reference: Stull (2022), ICALP,
Section 4, Theorem 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- The spectrum of lower effective dimensions of points on one
planar line. Stull (2022), Section 1 and Theorem 9. -/
noncomputable def lineDimensionSpectrum (a b : ℝ) : Set ℝ≥0∞ :=
  {q | ∃ x : ℝ,
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 = q}

/-- The lower effective dimension of a planar parameter point, relative
to a fixed oracle. Stull (2022), Section 4. -/
noncomputable def lineParameterLowerDimension
    (A : Set ℕ) (a b : ℝ) : ℝ≥0∞ :=
  (staticPointDimensions (euclideanPresentation 2) A
    (lineParameters a b)).1

/-- A real dimension parameter describes the lower oracle dimension
of the slope/intercept vector. Stull (2022), Theorem 9. -/
def HasLineParameterDimension
    (A : Set ℕ) (a b d : ℝ) : Prop :=
  0 ≤ d ∧
    lineParameterLowerDimension A a b = ENNReal.ofReal d

/-- Every point on the line contributes its lower dimension to
the line's spectrum. Stull (2022), Section 1. -/
theorem linePoint_dimension_mem_spectrum (a b x : ℝ) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 ∈ lineDimensionSpectrum a b :=
  ⟨x, rfl⟩

/-- The parameter-vector dimension is nonnegative for every
oracle and every planar line. Stull (2022), Section 4. -/
theorem lineParameterLowerDimension_nonneg (A : Set ℕ)
    (a b : ℝ) :
    (0 : ℝ≥0∞) ≤ lineParameterLowerDimension A a b :=
  bot_le

/-- The plane point on a line has abscissa x and ordinate ax+b.
Stull (2022), Section 4, coordinate convention. -/
theorem linePoint_coordinate_pair (a b x : ℝ) :
    linePoint a b x (0 : Fin 2) = x ∧
      linePoint a b x (1 : Fin 2) = a * x + b :=
  ⟨linePoint_zero a b x, linePoint_one a b x⟩


private theorem spectrumNat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hpow : 0 < 2 ^ n := by positivity
    omega

private theorem spectrumLogb_two_pow (n : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private theorem spectrumLogb_bounded_binary (r k : ℕ)
    (hk : k ≤ 2 ^ (r + 1)) :
    Real.logb 2 ((k : ℝ) + 1) ≤ (r : ℝ) + 2 := by
  have hpow : 0 < 2 ^ (r + 1) := by positivity
  have hbound : k + 1 ≤ 2 ^ (r + 2) := by
    calc
      k + 1 ≤ 2 ^ (r + 1) + 1 := Nat.add_le_add_right hk 1
      _ ≤ 2 ^ (r + 2) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
        omega
  have hboundReal : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hbound
  calc
    Real.logb 2 ((k : ℝ) + 1) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hboundReal
    _ = (r : ℝ) + 2 := by
      rw [spectrumLogb_two_pow]
      push_cast
      ring

private theorem spectrumSignedNumerator_bounds
    (t : ℝ) (r : ℕ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ⌊t * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r ∧
    ⌊t * (2 : ℝ) ^ r⌋ + (2 : ℤ) ^ r ≤ (2 : ℤ) ^ (r + 1) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hlo : -(2 : ℝ) ^ r ≤ t * (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_right ht.1 hp.le
    nlinarith
  have hhi : t * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_right ht.2 hp.le
    nlinarith
  have hcast : (((2 : ℤ) ^ r : ℤ) : ℝ) = (2 : ℝ) ^ r := by
    norm_cast
  have hfloorLo : -((2 : ℤ) ^ r) ≤ ⌊t * (2 : ℝ) ^ r⌋ := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg, hcast] using hlo
  have hfloorHi : ⌊t * (2 : ℝ) ^ r⌋ ≤ (2 : ℤ) ^ r := by
    have hlt : ⌊t * (2 : ℝ) ^ r⌋ < (2 : ℤ) ^ r + 1 :=
      (Int.floor_lt).mpr (by push_cast; linarith)
    omega
  have hpow : (2 : ℤ) ^ (r + 1) =
      (2 : ℤ) ^ r + (2 : ℤ) ^ r := by
    rw [pow_succ]
    ring
  constructor
  · omega
  · rw [hpow]
    omega

private def spectrumGridWordDecoder
    (d : ℕ) (xs : List BitString) : BitString :=
  let r := decodeBits (xs.getD 0 [])
  rationalEuclideanVectorCode d
    (fun j =>
      ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
        (((2 : ℕ) ^ r : ℕ) : ℚ)) * ((2 : ℚ) ^ r)⁻¹)

private theorem spectrumGridWordDecoder_computable (d : ℕ) :
    Computable (spectrumGridWordDecoder d) := by
  have hread (k : ℕ) :
      Computable (fun xs : List BitString =>
        decodeBits (xs.getD k [])) :=
    decodeBits_computable.comp
      ((Primrec.list_getD ([] : BitString)).comp
        Primrec.id (Primrec.const k)).to_comp
  have hpow :
      Computable (fun xs : List BitString =>
        (2 : ℕ) ^ decodeBits (xs.getD 0 [])) :=
    comp_pow.comp (hread 0)
  have hpowRat :
      Computable (fun xs : List BitString =>
        (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp hpow
  have hinv :
      Computable (fun xs : List BitString =>
        ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) :=
    computable_rational_dyadic_unit.comp (hread 0)
  have hcoord (j : Fin d) :
      Computable (fun xs : List BitString =>
        ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
          (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
          ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) := by
    have hnum := computable_nat_to_rat.comp (hread (j.val + 1))
    have hsub := computable₂_ratSub.comp hnum hpowRat
    have h := computable₂_ratMul.comp hsub hinv
    exact h
  have hvec :
      Computable (fun xs : List BitString =>
        fun j : Fin d =>
          ((decodeBits (xs.getD (j.val + 1) []) : ℚ) -
            (((2 : ℕ) ^ decodeBits (xs.getD 0 []) : ℕ) : ℚ)) *
            ((2 : ℚ) ^ decodeBits (xs.getD 0 []))⁻¹) := by
    have h := computable_rational_coordinates _ hcoord
    exact h
  have h := (rationalEuclideanVectorCode_computable d).comp hvec
  exact h

private theorem spectrumLogb_shift (t : ℕ) :
    Real.logb 2 ((t : ℝ) + 2) ≤ (t : ℝ) + 2 := by
  have hn : t + 2 ≤ 2 ^ (t + 2) :=
    (spectrumNat_lt_two_pow (t + 2)).le
  have hr : (t : ℝ) + 2 ≤ (2 : ℝ) ^ (t + 2) := by
    exact_mod_cast hn
  have hh := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (t : ℝ) + 2) hr
  rw [spectrumLogb_two_pow] at hh
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hh

private theorem spectrumGridComplexity_two_coordinates (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (y : PlanePoint),
        (∀ j : Fin 2, y j ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ r : ℕ,
          (precisionComplexityNat (euclideanPresentation 2) A y
            (dyadicRadius r) : ℝ) ≤
            2 * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  obtain ⟨cFrame, hFrame⟩ :=
    oracleComplexity_framed_le_length_add_log A 3
      (spectrumGridWordDecoder 2)
      (spectrumGridWordDecoder_computable 2)
  let C : ℝ := 100 + |cFrame|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro y hy r
  let t : ℕ := r + dyadicGridShift 2
  let e : Fin 2 → ℕ := fun j =>
    (⌊y j * (2 : ℝ) ^ t⌋ + (2 : ℤ) ^ t).toNat
  have heq (j : Fin 2) :
      ((e j : ℕ) : ℤ) =
        ⌊y j * (2 : ℝ) ^ t⌋ + (2 : ℤ) ^ t :=
    Int.toNat_of_nonneg (spectrumSignedNumerator_bounds
      (y j) t (hy j)).1
  have heBound (j : Fin 2) : e j ≤ 2 ^ (t + 1) := by
    have hh := (spectrumSignedNumerator_bounds (y j) t (hy j)).2
    rw [← heq j] at hh
    exact_mod_cast hh
  let xs : List BitString :=
    natBits t :: List.ofFn (fun j : Fin 2 => natBits (e j))
  have hread0 : decodeBits (xs.getD 0 []) = t := by
    simp [xs, natBits, decodeBits_natBits]
  have hread (j : Fin 2) :
      decodeBits (xs.getD (j.val + 1) []) = e j := by
    dsimp only [xs]
    rw [List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [j.isLt, natBits, decodeBits_natBits]
  have hdecoder :
      spectrumGridWordDecoder 2 xs =
        rationalEuclideanVectorCode 2 (realDyadicGrid y t) := by
    unfold spectrumGridWordDecoder
    dsimp only
    congr 1
    funext j
    rw [hread0, hread j]
    have hcast :
        (e j : ℚ) =
          (⌊y j * (2 : ℝ) ^ t⌋ : ℚ) + (2 : ℚ) ^ t := by
      exact_mod_cast heq j
    change
      ((e j : ℚ) - (((2 : ℕ) ^ t : ℕ) : ℚ)) *
        ((2 : ℚ) ^ t)⁻¹ =
        (⌊y j * (2 : ℝ) ^ t⌋ : ℚ) / (2 : ℚ) ^ t
    rw [hcast]
    push_cast
    ring
  have hlen : xs.length = 3 := by simp [xs]
  have hframe :
      (oracleComplexity A
        (rationalEuclideanVectorCode 2 (realDyadicGrid y t)) : ℝ) ≤
        ((xs.map List.length).sum : ℝ) +
          6 * Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) +
            cFrame := by
    have hh := hFrame xs hlen
    rw [hdecoder] at hh
    simp only [Nat.cast_ofNat] at hh
    linarith only [hh]
  have hlog : 0 ≤ Real.logb 2 ((t : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have ht := Nat.cast_nonneg (α := ℝ) t
    linarith
  have hbits (j : Fin 2) :
      ((Nat.bits (e j)).length : ℝ) ≤ (t : ℝ) + 3 := by
    have hlen := length_bits_le_logb_add_one (e j)
    have hlogBound := spectrumLogb_bounded_binary t (e j) (heBound j)
    linarith
  have hbitsT :
      ((Nat.bits t).length : ℝ) ≤
        Real.logb 2 ((t : ℝ) + 2) + 1 := by
    have hh := length_bits_le_logb_add_one t
    have hle := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      (show (t : ℝ) + 1 ≤ (t : ℝ) + 2 by linarith)
    linarith
  have hsumLen :
      ((xs.map List.length).sum : ℝ) =
        ((Nat.bits t).length : ℝ) +
          ∑ j : Fin 2, ((Nat.bits (e j)).length : ℝ) := by
    simp [xs, natBits]
  have hsumBits :
      (∑ j : Fin 2, ((Nat.bits (e j)).length : ℝ)) ≤
        2 * ((t : ℝ) + 3) := by
    have hh := add_le_add (hbits 0) (hbits 1)
    simp only [Fin.sum_univ_two]
    linarith only [hh]
  have hsum :
      ((xs.map List.length).sum : ℝ) ≤
        2 * (t : ℝ) + Real.logb 2 ((t : ℝ) + 2) + 7 := by
    linarith only [hsumLen, hsumBits, hbitsT]
  have hlogLinear := spectrumLogb_shift t
  have hlenLinear :
      ((xs.map List.length).sum : ℝ) + 2 ≤
        8 * ((t : ℝ) + 2) := by
    have htNonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith only [hsum, hlogLinear, htNonneg]
  have hlogSum :
      Real.logb 2 (((xs.map List.length).sum : ℝ) + 2) ≤
        Real.logb 2 ((t : ℝ) + 2) + 3 := by
    have hh := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) <
        ((xs.map List.length).sum : ℝ) + 2)
      hlenLinear
    have hrewrite :
        Real.logb 2 (8 * ((t : ℝ) + 2)) =
          Real.logb 2 ((t : ℝ) + 2) + 3 := by
      rw [Real.logb_mul (by norm_num : (8 : ℝ) ≠ 0)
        (by positivity : (t : ℝ) + 2 ≠ 0)]
      have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8, spectrumLogb_two_pow]
      ring
    linarith only [hh, hrewrite]
  have hgrid :
      (oracleComplexity A
        (rationalEuclideanVectorCode 2 (realDyadicGrid y t)) : ℝ) ≤
          2 * (t : ℝ) + 7 * Real.logb 2 ((t : ℝ) + 2) +
            25 + cFrame := by
    linarith only [hframe, hsum, hlogSum]
  have hprecision :
      (precisionComplexityNat (euclideanPresentation 2) A y
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode 2 (realDyadicGrid y t)) : ℝ) := by
    have hh := euclideanPrecisionComplexity_le_fineGridCode A y r
    simpa only [t] using (show
      (precisionComplexityNat (euclideanPresentation 2) A y
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode 2
          (realDyadicGrid y (r + dyadicGridShift 2))) : ℝ) by
        exact_mod_cast hh)
  have hshift : dyadicGridShift 2 = 3 := by decide
  have htreal : (t : ℝ) = (r : ℝ) + 3 := by
    dsimp [t]
    rw [hshift]
    push_cast
    ring
  have hlogShift :
      Real.logb 2 ((t : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) + 2 := by
    have hbound : (t : ℝ) + 2 ≤
        4 * ((r : ℝ) + 2) := by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [htreal, hr]
    have hlogB := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (t : ℝ) + 2)
      hbound
    have hlogFour :
        Real.logb 2 (4 * ((r : ℝ) + 2)) =
          Real.logb 2 ((r : ℝ) + 2) + 2 := by
      rw [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0)
        (by positivity : (r : ℝ) + 2 ≠ 0)]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, spectrumLogb_two_pow]
      ring
    linarith only [hlogB, hlogFour]
  have hLnonneg : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have hr := Nat.cast_nonneg (α := ℝ) r
      linarith)
  change
    (precisionComplexityNat (euclideanPresentation 2) A y
      (dyadicRadius r) : ℝ) ≤
      2 * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C
  dsimp only [C]
  linarith only [hprecision, hgrid, htreal, hlogShift,
    le_abs_self cFrame, hLnonneg,
    mul_nonneg (abs_nonneg cFrame) hLnonneg]

private theorem spectrumLogOverPrecision_zero :
    Tendsto
      (fun r : ℕ =>
        Real.logb 2 ((r : ℝ) + 2) / (r : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  have H := (Real.tendsto_pow_logb_div_mul_add_atTop
    (b := 2) 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right Filter.atTop 2
        tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, pow_one, one_mul,
    add_neg_cancel_right] using H

private theorem spectrumPlane_dimension_le_two_of_cost
    (A : Set ℕ) (z : PlanePoint) (C : ℝ)
    (hCost : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius r) : ℝ) ≤
          2 * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation 2) A z).1 ≤
      (2 : ℝ≥0∞) := by
  let f : ℕ → ℝ≥0∞ := fun r =>
    (precisionComplexityNat (euclideanPresentation 2) A z
      (dyadicRadius (r + 1)) : ℝ≥0∞) /
      ((r + 1 : ℕ) : ℝ≥0∞)
  let g : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal
      ((2 * ((r + 1 : ℕ) : ℝ) +
        C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
        ((r + 1 : ℕ) : ℝ))
  have hf (r : ℕ) : f r ≤ g r := by
    have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hh := hCost (r + 1)
    have hdiv :
      (precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius (r + 1)) : ℝ) /
          ((r + 1 : ℕ) : ℝ) ≤
      (2 * ((r + 1 : ℕ) : ℝ) +
        C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
          ((r + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hh hrpos.le
    have hENN := ENNReal.ofReal_le_ofReal hdiv
    simpa only [f, g, ENNReal.ofReal_div_of_pos hrpos,
      ENNReal.ofReal_natCast] using hENN
  have hsucc : Tendsto (fun r : ℕ => r + 1)
      atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  have hLog :
      Tendsto
        (fun r : ℕ =>
          Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) /
            ((r + 1 : ℕ) : ℝ))
        atTop (nhds (0 : ℝ)) :=
    spectrumLogOverPrecision_zero.comp hsucc
  have hConst :
      Tendsto (fun r : ℕ =>
        C / ((r + 1 : ℕ) : ℝ))
        atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def] using
      (Tendsto.const_div_atTop tendsto_natCast_atTop_atTop C).comp hsucc
  have hReal :
      Tendsto
        (fun r : ℕ =>
          (2 * ((r + 1 : ℕ) : ℝ) +
            C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 2) + C) /
              ((r + 1 : ℕ) : ℝ))
        atTop (nhds (2 : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).add
      (hLog.const_mul C)).add hConst
    simp only [mul_zero, add_zero] at h
    refine h.congr (fun r => ?_)
    have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr]
  have hG : Tendsto g atTop (nhds (2 : ℝ≥0∞)) := by
    simpa only [g, ENNReal.ofReal_ofNat] using
      ENNReal.tendsto_ofReal hReal
  calc
    (staticPointDimensions (euclideanPresentation 2) A z).1 =
        liminf f atTop :=
      staticPointDimension_dyadic_succ_liminf 2 A z
    _ ≤ liminf g atTop :=
      liminf_le_liminf (Eventually.of_forall hf)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = (2 : ℝ≥0∞) := hG.liminf_eq

/-- Every planar point has lower effective dimension at most two
relative to a fixed oracle. Stull (2022), Section 4, Theorem 9,
ambient dimension bound. -/
theorem spectrum_plane_lowerDimension_le_two
    (A : Set ℕ) (z : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 2) A z).1 ≤
      (2 : ℝ≥0∞) := by
  let q : Fin 2 → ℚ := fun j => (⌊z j⌋ : ℚ)
  let y : PlanePoint := z - rationalTranslationVector q
  have hcoord (j : Fin 2) : y j = z j - (⌊z j⌋ : ℝ) := by
    simp [y, q, rationalTranslationVector]
  have hy : ∀ j : Fin 2, y j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    rw [Set.mem_Icc, hcoord]
    constructor
    · linarith [Int.floor_le (z j)]
    · linarith [Int.lt_floor_add_one (z j)]
  obtain ⟨C, -, hcost⟩ := spectrumGridComplexity_two_coordinates A
  have hsmall := spectrumPlane_dimension_le_two_of_cost A y C
    (hcost y hy)
  have htranslate : y + rationalTranslationVector q = z := by
    dsimp only [y]
    exact sub_add_cancel _ _
  have hdim := staticPointDimensions_rationalTranslation 2 A q y
  rw [htranslate] at hdim
  rw [hdim]
  exact hsmall

/-- Every line's slope/intercept vector has finite lower effective
dimension between zero and two, relative to the fixed oracle.
Stull (2022), Theorem 9, parameter-dimension range. -/
theorem lineParameterDimension_finite (A : Set ℕ) (a b : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2 ∧
      lineParameterLowerDimension A a b = ENNReal.ofReal d := by
  let D : ℝ≥0∞ := lineParameterLowerDimension A a b
  have hle : D ≤ (2 : ℝ≥0∞) :=
    spectrum_plane_lowerDimension_le_two A (lineParameters a b)
  have hDfinite : D ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt hle (by norm_num : (2 : ℝ≥0∞) < ⊤))
  refine ⟨D.toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · have h := ENNReal.toReal_mono
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hle
    simpa only [ENNReal.toReal_ofNat] using h
  · exact (ENNReal.ofReal_toReal hDfinite).symm

end Kolmogorov.PointToSet
