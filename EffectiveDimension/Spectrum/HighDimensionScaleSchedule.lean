/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeInsertion
import EffectiveDimension.Spectrum.SparseScales
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.RationalTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Sparse precision scales above the one-dimensional parameter threshold

The scale selection has an independently prescribed lower threshold at
each stage. The linear incidence inclusion sends a one-coordinate
description to the zero-slope parameter point.

Stull (2022), Section 5.1; Lutz–Lutz (2018), Theorem 3.
-/

namespace Kolmogorov.PointToSet

open Filter Kolmogorov
open scoped Topology ENNReal Computability BigOperators

private def highDimension_zeroSlopeVector
    (q : Fin 1 → ℚ) : Fin 2 → ℚ :=
  Fin.append (fun _ : Fin 1 => (0 : ℚ)) q

private theorem highDimension_zeroSlopeVector_computable :
    Computable highDimension_zeroSlopeVector := by
  have hzero :
      Computable (fun _ : Fin 1 → ℚ => (0 : ℚ)) :=
    Computable.const 0
  have hcoord :
      Computable (fun q : Fin 1 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 1))
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · exact hzero.of_eq fun q => by
      rfl
  · exact hcoord.of_eq fun q => by
      rfl

private def highDimension_zeroSlopeCode
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode 2
    (highDimension_zeroSlopeVector
      (rationalEuclideanVectorDecode 1 z.1.1.1))

private theorem highDimension_zeroSlopeCode_computable :
    Computable highDimension_zeroSlopeCode := by
  have hfirst :
      Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hsecond :
      Computable (@Prod.fst (BitString × BitString) ℕ) :=
    Computable.fst
  have hthird :
      Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hcode :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.1.1.1) :=
    hthird.comp (hsecond.comp hfirst)
  have hdecode :=
    (rationalEuclideanVectorDecode_computable 1).comp hcode
  have hvector := highDimension_zeroSlopeVector_computable.comp hdecode
  have h := (rationalEuclideanVectorCode_computable 2).comp hvector
  exact h

private theorem highDimension_canonicalOne_center (i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 1
          (natBits (euclideanCanonicalIndex 1 i))) =
      (euclideanPresentation 1).ι i := by
  calc
    _ = (euclideanPresentation 1).ι (euclideanCanonicalIndex 1 i) := by
      rw [euclideanPresentation_center_rationalVector]
      have hm :
          decodeBits (natBits (euclideanCanonicalIndex 1 i)) =
            euclideanCanonicalIndex 1 i := decodeBits_natBits _
      simp only [rationalEuclideanVectorDecode, hm]
      rfl
    _ = (euclideanPresentation 1).ι i :=
      euclideanCanonicalIndex_center 1 i

private theorem highDimension_zeroSlope_dist
    (q : Fin 1 → ℚ) (b : ℝ) :
    dist (rationalEuclideanPoint (highDimension_zeroSlopeVector q))
      (lineParameters 0 b) =
    dist (rationalEuclideanPoint q) (euclideanOne b) := by
  have hzero :
      rationalEuclideanPoint (fun _ : Fin 1 => (0 : ℚ)) =
        euclideanOne 0 := by
    simp only [rationalEuclideanPoint, euclideanOne, Rat.cast_zero]
  have hvector :
      rationalEuclideanPoint (highDimension_zeroSlopeVector q) =
        euclideanAppend (euclideanOne 0) (rationalEuclideanPoint q) := by
    calc
      _ = rationalEuclideanPoint
            (Fin.append (fun _ : Fin 1 => (0 : ℚ)) q) := rfl
      _ = euclideanAppend
            (rationalEuclideanPoint (fun _ : Fin 1 => (0 : ℚ)))
            (rationalEuclideanPoint q) :=
        (euclideanAppend_rationalEuclideanPoint _ _).symm
      _ = euclideanAppend (euclideanOne 0)
            (rationalEuclideanPoint q) := by rw [hzero]
  rw [hvector]
  change
    dist (euclideanAppend (euclideanOne 0) (rationalEuclideanPoint q))
        (euclideanAppend (euclideanOne 0) (euclideanOne b)) =
      dist (rationalEuclideanPoint q) (euclideanOne b)
  have hsq :
      dist (euclideanAppend (euclideanOne 0) (rationalEuclideanPoint q))
          (euclideanAppend (euclideanOne 0) (euclideanOne b)) ^ 2 =
        dist (rationalEuclideanPoint q) (euclideanOne b) ^ 2 := by
    rw [euclideanAppend_dist_sq, dist_self]
    ring
  have hl :
      0 ≤ dist (euclideanAppend (euclideanOne 0) (rationalEuclideanPoint q))
        (euclideanAppend (euclideanOne 0) (euclideanOne b)) := dist_nonneg
  have hr : 0 ≤ dist (rationalEuclideanPoint q) (euclideanOne b) :=
    dist_nonneg
  calc
    dist (euclideanAppend (euclideanOne 0) (rationalEuclideanPoint q))
        (euclideanAppend (euclideanOne 0) (euclideanOne b)) =
      Real.sqrt
        (dist (euclideanAppend (euclideanOne 0) (rationalEuclideanPoint q))
          (euclideanAppend (euclideanOne 0) (euclideanOne b)) ^ 2) :=
      (Real.sqrt_sq hl).symm
    _ = Real.sqrt (dist (rationalEuclideanPoint q) (euclideanOne b) ^ 2) := by
      rw [hsq]
    _ = dist (rationalEuclideanPoint q) (euclideanOne b) :=
      Real.sqrt_sq hr

private theorem highDimension_zeroSlope_precision :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters 0 b) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne b) (dyadicRadius r) : ℝ) + C := by
  obtain ⟨Crec, hCrec, hReconstruct⟩ :=
    precisionComplexityNat_le_of_reconstruction
      ∅ 1 2 highDimension_zeroSlopeCode
      highDimension_zeroSlopeCode_computable 1
  let C : ℝ := 3 * Crec
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b r
  have hReconstructInput :
      ∀ i : ℕ,
        dist ((euclideanPresentation 1).ι i) (euclideanOne b) <
          dyadicRadius r →
        ∃ e < 1, ∃ q : Fin 2 → ℚ,
          highDimension_zeroSlopeCode
            (((natBits (euclideanCanonicalIndex 1 i), []), 0), e) =
              rationalEuclideanVectorCode 2 q ∧
          dist (rationalEuclideanPoint q)
            (lineParameters 0 b) < dyadicRadius r := by
    intro i hi
    let q : Fin 1 → ℚ :=
      rationalEuclideanVectorDecode 1
        (natBits (euclideanCanonicalIndex 1 i))
    refine ⟨0, by decide, highDimension_zeroSlopeVector q, rfl, ?_⟩
    have hcenter : rationalEuclideanPoint q =
        (euclideanPresentation 1).ι i :=
      highDimension_canonicalOne_center i
    rw [highDimension_zeroSlope_dist]
    rw [hcenter]
    exact hi
  have hh := hReconstruct (euclideanOne b) (lineParameters 0 b)
    ([] : BitString) 0 r r hReconstructInput
  have hlog : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hraw :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters 0 b) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne b) (dyadicRadius r) : ℝ) +
          Crec + Crec + Crec := by
    simpa [hlog] using hh
  dsimp only [C]
  linarith only [hraw]

private theorem highDimension_dimension_le_of_constant
    (m n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (C : ℝ)
    (hCost : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation m) A p
        (dyadicRadius r) : ℝ) + C) :
    (staticPointDimensions (euclideanPresentation n) A z).1 ≤
      (staticPointDimensions (euclideanPresentation m) A p).1 := by
  have hbound (r : ℕ) :
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) ≤
      (precisionComplexityNat (euclideanPresentation m) A p
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (C / ((r + 1 : ℕ) : ℝ)) := by
    have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hh := hCost (r + 1)
    have hdiv :
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (r + 1)) : ℝ) /
            ((r + 1 : ℕ) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius (r + 1)) : ℝ) /
            ((r + 1 : ℕ) : ℝ) + C / ((r + 1 : ℕ) : ℝ) := by
      have hquot := div_le_div_of_nonneg_right hh hr.le
      calc
        _ ≤ ((precisionComplexityNat (euclideanPresentation m) A p
              (dyadicRadius (r + 1)) : ℝ) + C) /
              ((r + 1 : ℕ) : ℝ) := hquot
        _ = _ := by ring
    have hleft :
        ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (r + 1)) : ℝ) /
              ((r + 1 : ℕ) : ℝ)) =
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hr]
      simp only [ENNReal.ofReal_natCast]
    have hright :
        ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation m) A p
            (dyadicRadius (r + 1)) : ℝ) /
              ((r + 1 : ℕ) : ℝ)) =
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hr]
      simp only [ENNReal.ofReal_natCast]
    calc
      _ = ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (r + 1)) : ℝ) /
              ((r + 1 : ℕ) : ℝ)) := hleft.symm
      _ ≤ ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation m) A p
            (dyadicRadius (r + 1)) : ℝ) /
              ((r + 1 : ℕ) : ℝ) + C / ((r + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdiv
      _ ≤ ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation m) A p
            (dyadicRadius (r + 1)) : ℝ) /
              ((r + 1 : ℕ) : ℝ)) +
          ENNReal.ofReal (C / ((r + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_add_le
      _ = _ := by rw [hright]
  have hsucc : Tendsto (fun r : ℕ => r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  have hreal :
      Tendsto (fun r : ℕ => C / ((r + 1 : ℕ) : ℝ))
        atTop (nhds (0 : ℝ)) :=
    (Tendsto.const_div_atTop tendsto_natCast_atTop_atTop C).comp hsucc
  have hzero :
      Tendsto (fun r : ℕ => ENNReal.ofReal
        (C / ((r + 1 : ℕ) : ℝ))) atTop (nhds (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hreal
  calc
    (staticPointDimensions (euclideanPresentation n) A z).1 =
        liminf (fun r : ℕ =>
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius (r + 1)) : ℝ≥0∞) /
              ((r + 1 : ℕ) : ℝ≥0∞)) atTop :=
      staticPointDimension_dyadic_succ_liminf n A z
    _ ≤ liminf (fun r : ℕ =>
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (C / ((r + 1 : ℕ) : ℝ))) atTop :=
      liminf_le_liminf (Eventually.of_forall hbound)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun r : ℕ =>
        (precisionComplexityNat (euclideanPresentation m) A p
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞)) atTop :=
      ENNReal.liminf_add_of_right_tendsto_zero hzero _
    _ = (staticPointDimensions (euclideanPresentation m) A p).1 :=
      (staticPointDimension_dyadic_succ_liminf m A p).symm

private theorem highDimension_oneCoordinate_le_one (b : ℝ) :
    (staticPointDimensions (euclideanPresentation 1) ∅
      (euclideanOne b)).1 ≤ (1 : ℝ≥0∞) := by
  let n : ℤ := ⌊b⌋
  let x : ℝ := b - (n : ℝ)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.mem_Icc]
    constructor
    · have hn : (n : ℝ) ≤ b := Int.floor_le b
      dsimp only [x]
      linarith only [hn]
    · have hn : b < (n : ℝ) + 1 := Int.lt_floor_add_one b
      dsimp only [x]
      linarith only [hn]
  let q : Fin 1 → ℚ := fun _ => (n : ℚ)
  have heq : euclideanOne x + rationalTranslationVector q =
      euclideanOne b := by
    apply PiLp.ext
    intro i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    simp only [PiLp.add_apply]
    change x + (n : ℝ) = b
    dsimp only [x]
    ring
  have hsmall :
      (staticPointDimensions (euclideanPresentation 1) ∅
        (euclideanOne x)).1 ≤ (1 : ℝ≥0∞) := by
    rw [staticPointDimensions_real_euclideanOne]
    exact (real_point_dimension_lower_le_upper ∅ x).trans
      (real_point_dimension_upper_le_one ∅ x hx)
  have htranslate :=
    staticPointDimensions_rationalTranslation 1 ∅ q (euclideanOne x)
  rw [heq] at htranslate
  rw [htranslate]
  exact hsmall

/-- A parameter point whose effective dimension exceeds one
has nonzero slope and therefore admits a reciprocal normalization.
Stull (2022), Theorem 14, beginning of Section 5.1. -/
theorem highDimension_slope_ne_zero
    (a b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    a ≠ 0 := by
  intro ha
  obtain ⟨C, hC, hcost⟩ := highDimension_zeroSlope_precision
  have hbound :
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters 0 b)).1 ≤
      (staticPointDimensions (euclideanPresentation 1) ∅
        (euclideanOne b)).1 :=
    highDimension_dimension_le_of_constant 1 2 ∅
      (euclideanOne b) (lineParameters 0 b) C (hcost b)
  have hsmall :
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters 0 b)).1 ≤ (1 : ℝ≥0∞) :=
    hbound.trans (highDimension_oneCoordinate_le_one b)
  have hpoint : lineParameters a b = lineParameters 0 b := by
    rw [ha]
  rw [hpoint] at hDim
  have hle : ENNReal.ofReal d ≤ (1 : ℝ≥0∞) := by
    rw [← hDim]
    exact hsmall
  have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal d := by
    have hone : (0 : ℝ) ≤ 1 := by norm_num
    have hh : (1 : ℝ) < d := hd
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hone).2 hh
  exact (not_lt_of_ge hle) hgt

/-- High-dimensional sparse precisions with prescribed lower thresholds
and separated copied-bit regions. Stull (2022), Section 5.1. -/
def IsHighDimensionScaleSchedule
    (a b d s : ℝ) (threshold h : ℕ → ℕ) : Prop :=
  2 ≤ h 0 ∧ StrictMono h ∧
  (∀ j, 2 ^ (h j) ≤ h (j + 1)) ∧
  (∀ j, threshold j ≤ h j) ∧
  (∀ j,
    (precisionComplexityNat (euclideanPresentation 2) ∅
      (lineParameters a b) (dyadicRadius (h j)) : ℝ) ≤
        (d + ((2 : ℝ) ^ j)⁻¹) * (h j : ℝ)) ∧
  (∀ j, 0 < slopeCopyCut s h j ∧
    slopeCopyCut s h j < h j ∧
    h j < slopeCopyCut s h (j + 1))

private theorem highDimension_precision_cofinal
    (a b d : ℝ) (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius n) : ℝ) ≤
          (d + ε) * (n : ℝ) := by
  let f : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation 2) ∅
      (lineParameters a b) (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  have hlim : liminf f atTop = ENNReal.ofReal d := by
    simpa only [f] using
      (staticPointDimension_dyadic_succ_liminf 2 ∅
        (lineParameters a b)).symm.trans hDim
  have hmargin : d < d + ε := by linarith only [hε]
  have hmarginENN :
      ENNReal.ofReal d < ENNReal.ofReal (d + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).2 hmargin
  have hfreq : ∃ᶠ k : ℕ in atTop,
      f k < ENNReal.ofReal (d + ε) := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [hlim]
    exact hmarginENN
  obtain ⟨k, hk, hkN⟩ :=
    (hfreq.and_eventually (eventually_ge_atTop N)).exists
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have heq :
      f k = ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius (k + 1)) : ℝ) /
          ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [f]
    rw [ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_natCast]
  rw [heq] at hk
  have hquotNonneg :
      0 ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpos.le
  have hcostRatio :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) < d + ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hquotNonneg).1 hk
  have hcost :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius (k + 1)) : ℝ) ≤
          (d + ε) * ((k + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hpos).1 hcostRatio.le
  exact ⟨k + 1, by omega, hcost⟩

private theorem highDimension_two_mul_le_pow
    (n : ℕ) (hn : 2 ≤ n) :
    2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      omega

/-- Every lower-dimensional liminf witness supplies arbitrarily
sparse good scales above any prescribed thresholds.
Stull (2022), Section 5.1, first-hitting schedule argument. -/
theorem exists_highDimensionScaleSchedule
    (a b d s : ℝ) (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions
      (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < 1)
    (threshold : ℕ → ℕ) :
    ∃ h : ℕ → ℕ,
      IsHighDimensionScaleSchedule a b d s threshold h := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
  have hNs : 2 < s * (N : ℝ) := by
    have hh := (div_lt_iff₀ hs.1).mp hN
    nlinarith only [hh]
  let bound (j previous : ℕ) : ℕ :=
    max (threshold j)
      (max 2 (max (2 ^ previous) (N * (previous + 1))))
  let select (j previous : ℕ) : ℕ :=
    Nat.find (highDimension_precision_cofinal a b d (zero_le_one.trans hd.1.le)
      hDim (((2 : ℝ) ^ j)⁻¹) (by positivity) (bound j previous))
  have hselect (j previous : ℕ) :
      bound j previous ≤ select j previous ∧
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius (select j previous)) : ℝ) ≤
        (d + ((2 : ℝ) ^ j)⁻¹) * (select j previous : ℝ) := by
    dsimp only [select]
    exact Nat.find_spec (highDimension_precision_cofinal a b d (zero_le_one.trans hd.1.le)
      hDim (((2 : ℝ) ^ j)⁻¹) (by positivity) (bound j previous))
  obtain ⟨h, hzero, hstep⟩ :
      ∃ h : ℕ → ℕ, h 0 = select 0 0 ∧
        ∀ j, h (j + 1) = select (j + 1) (h j) :=
    ⟨Nat.rec (motive := fun _ => ℕ) (select 0 0)
      (fun j previous => select (j + 1) previous), rfl, fun _ => rfl⟩
  have htwo (j previous : ℕ) : 2 ≤ select j previous := by
    have hbound : 2 ≤ bound j previous := by
      dsimp only [bound]
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact hbound.trans (hselect j previous).1
  have hthreshold (j previous : ℕ) :
      threshold j ≤ select j previous := by
    have hbound : threshold j ≤ bound j previous := by
      dsimp only [bound]
      exact le_max_left _ _
    exact hbound.trans (hselect j previous).1
  have hpower (j previous : ℕ) :
      2 ^ previous ≤ select j previous := by
    have hbound : 2 ^ previous ≤ bound j previous := by
      dsimp only [bound]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    exact hbound.trans (hselect j previous).1
  have hmultiple (j previous : ℕ) :
      N * (previous + 1) ≤ select j previous := by
    have hbound : N * (previous + 1) ≤ bound j previous := by
      dsimp only [bound]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    exact hbound.trans (hselect j previous).1
  have htwoAll (j : ℕ) : 2 ≤ h j := by
    cases j with
    | zero =>
        rw [hzero]
        exact htwo 0 0
    | succ j =>
        rw [hstep j]
        exact htwo (j + 1) (h j)
  have hNAll (j : ℕ) : N ≤ h j := by
    cases j with
    | zero =>
        rw [hzero]
        have hn : N ≤ N * (0 + 1) := by simp
        exact hn.trans (hmultiple 0 0)
    | succ j =>
        rw [hstep j]
        have hn : N ≤ N * (h j + 1) := by
          calc
            N = N * 1 := (Nat.mul_one N).symm
            _ ≤ N * (h j + 1) :=
              Nat.mul_le_mul_left N (by omega)
        exact hn.trans (hmultiple (j + 1) (h j))
  have hgrowth (j : ℕ) : 2 ^ (h j) ≤ h (j + 1) := by
    rw [hstep j]
    exact hpower (j + 1) (h j)
  have hstrict : StrictMono h := by
    apply strictMono_nat_of_lt_succ
    intro j
    have hpow := highDimension_two_mul_le_pow (h j) (htwoAll j)
    have h2 := htwoAll j
    exact (show h j < 2 ^ (h j) by omega).trans_le (hgrowth j)
  have hThresholdAll (j : ℕ) : threshold j ≤ h j := by
    cases j with
    | zero =>
        rw [hzero]
        exact hthreshold 0 0
    | succ j =>
        rw [hstep j]
        exact hthreshold (j + 1) (h j)
  have hCostAll (j : ℕ) :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius (h j)) : ℝ) ≤
        (d + ((2 : ℝ) ^ j)⁻¹) * (h j : ℝ) := by
    cases j with
    | zero =>
        rw [hzero]
        exact (hselect 0 0).2
    | succ j =>
        rw [hstep j]
        exact (hselect (j + 1) (h j)).2
  have hnext (j : ℕ) : N * (h j + 1) ≤ h (j + 1) := by
    rw [hstep j]
    exact hmultiple (j + 1) (h j)
  have hcopy (j : ℕ) :
      0 < slopeCopyCut s h j ∧
      slopeCopyCut s h j < h j ∧
      h j < slopeCopyCut s h (j + 1) := by
    have hStagePos : (0 : ℝ) < (h j : ℝ) := by
      have h2 := htwoAll j
      exact_mod_cast (show 0 < h j by omega)
    have hNreal : (N : ℝ) ≤ (h j : ℝ) := by
      exact_mod_cast hNAll j
    have hNscaled :=
      mul_le_mul_of_nonneg_left hNreal hs.1.le
    have hcurrent : (1 : ℝ) ≤ s * (h j : ℝ) := by
      linarith only [hNs, hNscaled]
    have hfloorPositive : 0 < slopeCopyCut s h j := by
      have hf : 1 ≤ ⌊s * (h j : ℝ)⌋₊ := by
        apply Nat.le_floor
        exact_mod_cast hcurrent
      change 0 < ⌊s * (h j : ℝ)⌋₊
      omega
    have hfloorUpper :
        (slopeCopyCut s h j : ℝ) ≤ s * (h j : ℝ) := by
      change (⌊s * (h j : ℝ)⌋₊ : ℝ) ≤ s * (h j : ℝ)
      exact Nat.floor_le (mul_nonneg hs.1.le hStagePos.le)
    have hstrictReal : s * (h j : ℝ) < (h j : ℝ) := by
      have hm := mul_lt_mul_of_pos_right hs.2 hStagePos
      simpa only [one_mul] using hm
    have hfloorBelow : slopeCopyCut s h j < h j := by
      have hh : (slopeCopyCut s h j : ℝ) < (h j : ℝ) :=
        hfloorUpper.trans_lt hstrictReal
      exact_mod_cast hh
    have hnreal :
        (N : ℝ) * ((h j : ℝ) + 1) ≤ (h (j + 1) : ℝ) := by
      have hh : ((N * (h j + 1) : ℕ) : ℝ) ≤
          (h (j + 1) : ℝ) := by
        exact_mod_cast hnext j
      push_cast at hh
      exact hh
    have hNfactor : (1 : ℝ) ≤ s * (N : ℝ) := by
      linarith only [hNs]
    have hfactorNonneg : (0 : ℝ) ≤ (h j : ℝ) + 1 := by
      positivity
    have hlower :
        (h j : ℝ) + 1 ≤
          (s * (N : ℝ)) * ((h j : ℝ) + 1) := by
      have hh := mul_le_mul_of_nonneg_right hNfactor hfactorNonneg
      nlinarith only [hh]
    have hupper :=
      mul_le_mul_of_nonneg_left hnreal hs.1.le
    have hnextReal :
        (h j : ℝ) + 1 ≤ s * (h (j + 1) : ℝ) := by
      nlinarith only [hlower, hupper]
    have hfloorNext : h j + 1 ≤ slopeCopyCut s h (j + 1) := by
      change h j + 1 ≤ ⌊s * (h (j + 1) : ℝ)⌋₊
      apply Nat.le_floor
      simpa only [Nat.cast_add, Nat.cast_one] using hnextReal
    exact ⟨hfloorPositive, hfloorBelow, Nat.lt_of_succ_le hfloorNext⟩
  exact ⟨h, htwoAll 0, hstrict, hgrowth, hThresholdAll, hCostAll, hcopy⟩

/-- Earlier block lengths and stage descriptions have logarithmic
total cost relative to the next exponential scale.
Stull (2022), Section 5.1, sparse-block bookkeeping. -/
theorem highDimension_previous_scales_logarithmic
    (h : ℕ → ℕ)
    (h0 : 2 ≤ h 0)
    (hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      (∑ i ∈ Finset.range j, (h i : ℝ)) +
        (∑ i ∈ Finset.range j,
          Real.logb 2 ((h i : ℝ) + 2)) ≤
        C * Real.logb 2 ((h j : ℝ) + 2) + C := by
  have hmono : StrictMono h := by
    have htwo (j : ℕ) : 2 ≤ h j := by
      induction j with
      | zero => exact h0
      | succ j ih =>
          have hp := highDimension_two_mul_le_pow (h j) ih
          have hg := hgrowth j
          omega
    apply strictMono_nat_of_lt_succ
    intro j
    have hpow := highDimension_two_mul_le_pow (h j) (htwo j)
    have h2 := htwo j
    exact (show h j < 2 ^ (h j) by omega).trans_le (hgrowth j)
  have htwo (j : ℕ) : 2 ≤ h j :=
    h0.trans (hmono.monotone (Nat.zero_le j))
  have hdouble (j : ℕ) : 2 * h j ≤ h (j + 1) :=
    (highDimension_two_mul_le_pow (h j) (htwo j)).trans (hgrowth j)
  have hsum (j : ℕ) :
      (∑ i ∈ Finset.range j, h i) ≤ h j := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ]
        have hh := hdouble j
        omega
  have hlog (j : ℕ) :
      Real.logb 2 ((h j : ℝ) + 2) ≤ (h j : ℝ) := by
    have hpow : h j + 2 ≤ 2 ^ (h j) := by
      have hh := highDimension_two_mul_le_pow (h j) (htwo j)
      have h2 := htwo j
      omega
    have hpowR :
        (h j : ℝ) + 2 ≤ (2 : ℝ) ^ (h j) := by
      exact_mod_cast hpow
    have hbound := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (h j : ℝ) + 2)
      hpowR
    have heq :
        Real.logb 2 ((2 : ℝ) ^ (h j)) = (h j : ℝ) := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      simp
    linarith only [hbound, heq]
  have hlogsum (j : ℕ) :
      (∑ i ∈ Finset.range j,
        Real.logb 2 ((h i : ℝ) + 2)) ≤
      (∑ i ∈ Finset.range j, (h i : ℝ)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact hlog i
  refine ⟨4, by norm_num, ?_⟩
  intro j
  cases j with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have hh : (0 : ℝ) ≤ Real.logb 2 ((h 0 : ℝ) + 2) := by
        apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        have ht : (0 : ℝ) ≤ (h 0 : ℝ) := Nat.cast_nonneg _
        linarith only [ht]
      linarith only [hh]
  | succ j =>
      have hsumPrev : (∑ i ∈ Finset.range j, (h i : ℝ)) ≤
          (h j : ℝ) := by
        exact_mod_cast hsum j
      have hsumNext :
          (∑ i ∈ Finset.range (j + 1), (h i : ℝ)) ≤
            2 * (h j : ℝ) := by
        rw [Finset.sum_range_succ]
        linarith only [hsumPrev]
      have hlogNext := hlogsum (j + 1)
      have hbefore :=
        sparse_dimension_scales_log_previous h hgrowth j
      have hlogMono :
          Real.logb 2 (h (j + 1) : ℝ) ≤
            Real.logb 2 ((h (j + 1) : ℝ) + 2) := by
        have hpositive : (0 : ℝ) < (h (j + 1) : ℝ) := by
          have hn : 0 < h (j + 1) := by
            have hh := htwo (j + 1)
            omega
          exact_mod_cast hn
        apply Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hpositive
        have ht : (0 : ℝ) ≤ (h (j + 1) : ℝ) :=
          Nat.cast_nonneg _
        linarith only [ht]
      linarith only [hsumNext, hlogNext, hbefore, hlogMono]

end Kolmogorov.PointToSet
