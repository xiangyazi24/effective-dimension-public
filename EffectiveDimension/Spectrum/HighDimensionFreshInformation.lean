/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import EffectiveDimension.Spectrum.HighDimensionStreamInformation
import EffectiveDimension.Spectrum.HighDimensionCrossing
import EffectiveDimension.Spectrum.HighDimensionCopyEndpoint
import EffectiveDimension.Spectrum.LowDimensionRandomRegion
import EffectiveDimension.Spectrum.BoundedAbscissaEnumeration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Previous-stage midpoint information and rational fresh-region rates

At a completed indexed copy stage, the previous copy fraction
cancels in the point-chain estimate. Above parameter dimension one,
the remaining parameter information is (d-1) times the preceding
scale. A rationalized stage rate and the localized enumeration
statement preserve the required order of quantifiers.

References: D. M. Stull, ICALP 2022, Lemma 19 and Proposition 16;
JLMS 2025, Sections 5.2–5.3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- A binary-real abscissa belongs to the closed unit interval,
so the uniform localized line-enumeration estimate applies.
Stull (2022), Lemma 10, binary-prefix enclosure. -/
theorem indexedReciprocal_fresh_abscissa_bounds
    (w : ℕ → Bool) :
    0 ≤ binaryReal w ∧ binaryReal w ≤ 1 := by
  have hb := slopeRecovery_binary_prefix_bounds w 0
  simpa [binaryPrefix, Kolmogorov.bitsValue,
    Kolmogorov.bitsNum, dyadicRadius] using hb

/-- The logarithmic precision weight log₂(r+2) is nonnegative.
Stull (2022), Section 2, logarithmic overhead. -/
theorem indexedReciprocal_fresh_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private def indexedReciprocal_jointRationalVector
    (q : Fin 3 → ℚ) : Fin 4 → ℚ :=
  fun j =>
    if j.val = 0 then q 1
    else if j.val = 1 then q 2
    else if j.val = 2 then q 0
    else q 1 * q 0 + q 2

private theorem indexedReciprocal_jointRationalVector_computable :
    Computable indexedReciprocal_jointRationalVector := by
  have h0 : Computable (fun q : Fin 3 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 3))
  have h1 : Computable (fun q : Fin 3 → ℚ => q 1) :=
    Computable.fin_app.comp Computable.id (Computable.const (1 : Fin 3))
  have h2 : Computable (fun q : Fin 3 → ℚ => q 2) :=
    Computable.fin_app.comp Computable.id (Computable.const (2 : Fin 3))
  have hproduct :
      Computable (fun q : Fin 3 → ℚ => q 1 * q 0 + q 2) := by
    have hmul := computable₂_ratMul.comp h1 h0
    have hadd := computable₂_ratAdd.comp hmul h2
    exact hadd
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · simpa [indexedReciprocal_jointRationalVector] using h1
  · simpa [indexedReciprocal_jointRationalVector] using h2
  · simpa [indexedReciprocal_jointRationalVector] using h0
  · simpa [indexedReciprocal_jointRationalVector] using hproduct

private def indexedReciprocal_jointRationalCode
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode 4
    (indexedReciprocal_jointRationalVector
      (rationalEuclideanVectorDecode 3 z.1.1.1))

private theorem indexedReciprocal_jointRationalCode_computable :
    Computable indexedReciprocal_jointRationalCode := by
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
  have hdecode := (rationalEuclideanVectorDecode_computable 3).comp hcode
  have hvector := indexedReciprocal_jointRationalVector_computable.comp hdecode
  have h := (rationalEuclideanVectorCode_computable 4).comp hvector
  exact h

private theorem indexedReciprocal_canonicalTriple_center
    (i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 3
          (natBits (euclideanCanonicalIndex 3 i))) =
      (euclideanPresentation 3).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 3
          (natBits (euclideanCanonicalIndex 3 i))) =
        (euclideanPresentation 3).ι (euclideanCanonicalIndex 3 i) := by
          rw [euclideanPresentation_center_rationalVector]
          have hm :
              decodeBits (natBits (euclideanCanonicalIndex 3 i)) =
                euclideanCanonicalIndex 3 i :=
            decodeBits_natBits _
          simp only [rationalEuclideanVectorDecode, hm]
          rfl
    _ = (euclideanPresentation 3).ι i :=
      euclideanCanonicalIndex_center 3 i

private theorem indexedReciprocal_jointRational_geometry
    (a b x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (q : Fin 3 → ℚ) (r : ℕ)
    (hq : dist (rationalEuclideanPoint q)
      (lineTriplePoint a b x) < dyadicRadius r) :
    dist
      (rationalEuclideanPoint (indexedReciprocal_jointRationalVector q))
      (euclideanAppend (lineParameters a b) (linePoint a b x)) ≤
      2 * (|a| + 4) * dyadicRadius r := by
  let ρ : ℝ := dyadicRadius r
  let ε : ℝ := (|a| + 4) * ρ
  have hρ : 0 ≤ ρ := (dyadicRadius_pos r).le
  have hρone : ρ ≤ 1 := by
    have hh := dyadicRadius_antitone (Nat.zero_le r)
    simpa [ρ, dyadicRadius] using hh
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have h0 :
      |(q 0 : ℝ) - x| ≤ ρ := by
    have hd := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) (lineTriplePoint a b x)
      (0 : Fin 3)
    have hc := hd.trans hq.le
    simpa only [ρ, rationalEuclideanPoint_apply,
      lineTriplePoint_zero, Real.dist_eq] using hc
  have h1 :
      |(q 1 : ℝ) - a| ≤ ρ := by
    have hd := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) (lineTriplePoint a b x)
      (1 : Fin 3)
    have hc := hd.trans hq.le
    simpa only [ρ, rationalEuclideanPoint_apply,
      lineTriplePoint_one, Real.dist_eq] using hc
  have h2 :
      |(q 2 : ℝ) - b| ≤ ρ := by
    have hd := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) (lineTriplePoint a b x)
      (2 : Fin 3)
    have hc := hd.trans hq.le
    simpa only [ρ, rationalEuclideanPoint_apply,
      lineTriplePoint_two, Real.dist_eq] using hc
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hq1abs : |(q 1 : ℝ)| ≤ |a| + 1 := by
    have htriangle :
        |(q 1 : ℝ)| ≤ |(q 1 : ℝ) - a| + |a| := by
      calc
        |(q 1 : ℝ)| = |((q 1 : ℝ) - a) + a| := by
          congr 1
          ring
        _ ≤ |(q 1 : ℝ) - a| + |a| := abs_add_le _ _
    linarith only [htriangle, h1, hρone]
  have hfirst :
      |((q 1 : ℝ) - a) * x| ≤ ρ := by
    rw [abs_mul]
    have hmul :=
      mul_le_mul_of_nonneg_left hxabs (abs_nonneg ((q 1 : ℝ) - a))
    have hprod :=
      mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hmul, hprod]
  have hsecond :
      |(q 1 : ℝ) * ((q 0 : ℝ) - x)| ≤ (|a| + 1) * ρ := by
    rw [abs_mul]
    have hleft := mul_le_mul_of_nonneg_left h0 (abs_nonneg (q 1 : ℝ))
    have hright :=
      mul_le_mul_of_nonneg_right hq1abs hρ
    nlinarith only [hleft, hright]
  have hordinate :
      |(q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) - (a * x + b)| ≤
        (|a| + 3) * ρ := by
    have heq :
        (q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) - (a * x + b) =
          ((q 1 : ℝ) - a) * x +
          (q 1 : ℝ) * ((q 0 : ℝ) - x) +
          ((q 2 : ℝ) - b) := by ring
    rw [heq]
    have htri :=
      abs_add_le
        (((q 1 : ℝ) - a) * x +
          (q 1 : ℝ) * ((q 0 : ℝ) - x))
        ((q 2 : ℝ) - b)
    have htri' :=
      abs_add_le (((q 1 : ℝ) - a) * x)
        ((q 1 : ℝ) * ((q 0 : ℝ) - x))
    nlinarith only [htri, htri', hfirst, hsecond, h2]
  have hparamsZero :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (0 : Fin 4) = a := by
    have hproj :=
      euclideanAppend_castAdd
        (lineParameters a b) (linePoint a b x) (0 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (0 : Fin 4) = lineParameters a b (0 : Fin 2) at hproj
    exact hproj.trans (lineParameters_zero a b)
  have hparamsOne :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (1 : Fin 4) = b := by
    have hproj :=
      euclideanAppend_castAdd
        (lineParameters a b) (linePoint a b x) (1 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (1 : Fin 4) = lineParameters a b (1 : Fin 2) at hproj
    exact hproj.trans (lineParameters_one a b)
  have hpointZero :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (2 : Fin 4) = x := by
    have hproj :=
      euclideanAppend_natAdd
        (lineParameters a b) (linePoint a b x) (0 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (2 : Fin 4) = linePoint a b x (0 : Fin 2) at hproj
    exact hproj.trans (linePoint_zero a b x)
  have hpointOne :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (3 : Fin 4) = a * x + b := by
    have hproj :=
      euclideanAppend_natAdd
        (lineParameters a b) (linePoint a b x) (1 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (3 : Fin 4) = linePoint a b x (1 : Fin 2) at hproj
    exact hproj.trans (linePoint_one a b x)
  have hcoord (i : Fin 4) :
      dist
        ((indexedReciprocal_jointRationalVector q i : ℚ) : ℝ)
        ((euclideanAppend (lineParameters a b) (linePoint a b x)) i) ≤
      ε := by
    fin_cases i
    · have hsmall : ρ ≤ ε := by
        dsimp only [ε]
        have hco : 1 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        have hh := mul_le_mul_of_nonneg_right hco hρ
        simpa only [one_mul] using hh
      have hresult : |(q 1 : ℝ) - a| ≤ ε := h1.trans hsmall
      change
        dist (q 1 : ℝ)
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (0 : Fin 4)) ≤ ε
      rw [hparamsZero, Real.dist_eq]
      exact hresult
    · have hsmall : ρ ≤ ε := by
        dsimp only [ε]
        have hco : 1 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        have hh := mul_le_mul_of_nonneg_right hco hρ
        simpa only [one_mul] using hh
      have hresult : |(q 2 : ℝ) - b| ≤ ε := h2.trans hsmall
      change
        dist (q 2 : ℝ)
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (1 : Fin 4)) ≤ ε
      rw [hparamsOne, Real.dist_eq]
      exact hresult
    · have hsmall : ρ ≤ ε := by
        dsimp only [ε]
        have hco : 1 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        have hh := mul_le_mul_of_nonneg_right hco hρ
        simpa only [one_mul] using hh
      have hresult : |(q 0 : ℝ) - x| ≤ ε := h0.trans hsmall
      change
        dist (q 0 : ℝ)
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (2 : Fin 4)) ≤ ε
      rw [hpointZero, Real.dist_eq]
      exact hresult
    · have hsmall : (|a| + 3) * ρ ≤ ε := by
        dsimp only [ε]
        have hco : |a| + 3 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        exact mul_le_mul_of_nonneg_right hco hρ
      have hresult :
          |(q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) -
            (a * x + b)| ≤ ε :=
        hordinate.trans hsmall
      have hcast :
          (((q 1 * q 0 + q 2 : ℚ) : ℝ)) =
            (q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) := by
        push_cast
        ring
      change
        dist (((q 1 * q 0 + q 2 : ℚ) : ℝ))
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (3 : Fin 4)) ≤ ε
      rw [hpointOne, Real.dist_eq, hcast]
      exact hresult
  rw [EuclideanSpace.dist_eq]
  simp only [rationalEuclideanPoint_apply]
  calc
    Real.sqrt
      (∑ i : Fin 4, dist
        ((indexedReciprocal_jointRationalVector q i : ℚ) : ℝ)
        ((euclideanAppend (lineParameters a b) (linePoint a b x)) i) ^ 2)
        ≤ Real.sqrt (∑ _i : Fin 4, ε ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          nlinarith only [hcoord i, hε,
            (show 0 ≤ dist
              ((indexedReciprocal_jointRationalVector q i : ℚ) : ℝ)
              ((euclideanAppend
                (lineParameters a b) (linePoint a b x)) i)
              from dist_nonneg)]
    _ = Real.sqrt ((4 : ℝ) * ε ^ 2) := by simp
    _ = (2 : ℝ) * ε := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_sq hε]
      norm_num
    _ = 2 * (|a| + 4) * dyadicRadius r := by
      dsimp only [ε, ρ]
      ring

/-- A finite-precision description of the line triple gives a
description of the joint parameter and line-point coordinates with
only logarithmic precision overhead. Lutz–Lutz (2018), Theorem 3,
and Stull (2022), Lemma 13, the incidence map used in (B5). -/
theorem indexedReciprocal_parameterLinePoint_le_triple
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend (lineParameters a b) (linePoint a b x))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius r) : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ :=
    exists_dyadicRadius_lt
      (show 0 < (1 : ℝ) / (2 * (|a| + 4)) by positivity)
  have hfactor :
      2 * (|a| + 4) * dyadicRadius c < 1 := by
    have hpos : 0 < 2 * (|a| + 4) := by positivity
    have hh := (lt_div_iff₀ hpos).mp hc
    simpa only [mul_comm] using hh
  obtain ⟨Crec, hCrec, hReconstruct⟩ :=
    precisionComplexityNat_le_of_reconstruction
      ∅ 3 4 indexedReciprocal_jointRationalCode
      indexedReciprocal_jointRationalCode_computable 1
  obtain ⟨Cref, hCref, hRefine⟩ :=
    precisionComplexityNat_refine_const ∅ 3 c
  let C : ℝ := 10 + 4 * Crec + Cref
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx0 hx1 r
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨hx0, hx1⟩
  have hReconstructInput :
      ∀ i : ℕ,
        dist ((euclideanPresentation 3).ι i) (lineTriplePoint a b x) <
          dyadicRadius (r + c) →
        ∃ e < 1, ∃ q : Fin 4 → ℚ,
          indexedReciprocal_jointRationalCode
            (((natBits (euclideanCanonicalIndex 3 i), []), 0), e) =
              rationalEuclideanVectorCode 4 q ∧
          dist (rationalEuclideanPoint q)
            (euclideanAppend (lineParameters a b) (linePoint a b x)) <
              dyadicRadius r := by
    intro i hi
    let z : Fin 3 → ℚ :=
      rationalEuclideanVectorDecode 3
        (natBits (euclideanCanonicalIndex 3 i))
    refine ⟨0, by decide, indexedReciprocal_jointRationalVector z, rfl, ?_⟩
    have hcenter :
        rationalEuclideanPoint z = (euclideanPresentation 3).ι i :=
      indexedReciprocal_canonicalTriple_center i
    have hz :
        dist (rationalEuclideanPoint z) (lineTriplePoint a b x) <
          dyadicRadius (r + c) := by
      simpa only [hcenter] using hi
    have hGeom :=
      indexedReciprocal_jointRational_geometry a b x hx z (r + c) hz
    have hrad :
        dyadicRadius (r + c) = dyadicRadius r * dyadicRadius c := by
      simp [dyadicRadius, pow_add]
    have hbound :
        2 * (|a| + 4) * dyadicRadius (r + c) <
          dyadicRadius r := by
      rw [hrad]
      have hm := mul_lt_mul_of_pos_right hfactor (dyadicRadius_pos r)
      nlinarith only [hm]
    exact hGeom.trans_lt hbound
  have hCost := hReconstruct (lineTriplePoint a b x)
    (euclideanAppend (lineParameters a b) (linePoint a b x))
    ([] : BitString) 0 (r + c) r hReconstructInput
  have hzero : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hCodeRaw :
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend (lineParameters a b) (linePoint a b x))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius (r + c)) : ℝ) +
          Crec + Crec + Crec := by
    simpa [hzero] using hCost
  have hCode :
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend (lineParameters a b) (linePoint a b x))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius (r + c)) : ℝ) +
      3 * Crec := by
    linarith only [hCodeRaw]
  have hRef :
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius (r + c)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius r) : ℝ) +
      Cref * Real.logb 2 ((r : ℝ) + 2) + Cref :=
    hRefine (lineTriplePoint a b x) r
  have hCoeff : Cref ≤ C := by
    dsimp only [C]
    linarith only [hCrec]
  have hConst : Cref + 3 * Crec ≤ C := by
    dsimp only [C]
    linarith only [hCrec]
  have hmult :=
    mul_le_mul_of_nonneg_right hCoeff (indexedReciprocal_fresh_log_nonneg r)
  linarith only [hCode, hRef, hmult, hConst]

private theorem indexedReciprocal_fresh_nat_lt_two_pow
    (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

private theorem indexedReciprocal_fresh_log_linear (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hnat : r + 2 ≤ 2 ^ (r + 2) :=
    (indexedReciprocal_fresh_nat_lt_two_pow (r + 2)).le
  have hreal : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast hnat
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (r : ℝ) + 2) hreal
  have hpow :
      Real.logb 2 ((2 : ℝ) ^ (r + 2)) = (r : ℝ) + 2 := by
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    push_cast
    ring
  rw [hpow] at hlog
  exact hlog

/-- Uniformly for every bounded abscissa on a fixed line, the
precision-r rational dyadic-grid code of the line point has
logarithmic description length in r. This permits the reverse
point-chain logarithm to be chosen before the abscissa.
Lutz–Lutz (2018), Theorems 3 and 5; Stull (2022), Lemma 19. -/
theorem indexedReciprocal_fresh_point_grid_log
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ r : ℕ,
        2 * Real.logb 2
          ((oracleComplexity ∅
            (rationalEuclideanVectorCode 2
              (realDyadicGrid (linePoint a b x) r)) : ℝ) + 1) ≤
          2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨R, hR⟩ := exists_nat_gt (|a| + |b| + 3)
  obtain ⟨Mshell, hMshell, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell ∅ 2 R
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv ∅ 2
  let M : ℝ := Mshell + 5 + |cGrid|
  have hM : 0 < M := by
    dsimp only [M]
    positivity
  let C : ℝ := 2 * |Real.logb 2 M|
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x hx0 hx1 r
  let P : PlanePoint := linePoint a b x
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hxAbs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hprod :
      |a * x| ≤ |a| := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hxAbs (abs_nonneg a)
    simpa only [mul_one] using hh
  have hyAbs :
      |a * x + b| ≤ |a| + |b| := by
    have htri := abs_add_le (a * x) b
    linarith only [htri, hprod]
  have hR1 : 1 ≤ (R : ℝ) := by
    have hpos := abs_nonneg a
    have hpos' := abs_nonneg b
    linarith only [hR, hpos, hpos']
  have hR2 : |a| + |b| ≤ (R : ℝ) := by
    linarith only [hR]
  have hCoordinates :
      ∀ j : Fin 2, |P j| ≤ (R : ℝ) := by
    intro j
    fin_cases j
    · change |P (0 : Fin 2)| ≤ (R : ℝ)
      rw [show P (0 : Fin 2) = x from linePoint_zero a b x]
      exact hxAbs.trans hR1
    · change |P (1 : Fin 2)| ≤ (R : ℝ)
      rw [show P (1 : Fin 2) = a * x + b from linePoint_one a b x]
      exact hyAbs.trans hR2
  have hPointCost :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ) + 1 ≤
          Mshell * ((r : ℝ) + 2) :=
    hShell P hCoordinates r
  have hGridCost :
      (oracleComplexity ∅
        (rationalEuclideanVectorCode 2 (realDyadicGrid P r)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ) + 4 * L + cGrid := by
    simpa only [L] using (hGrid P r).2
  have hRlinear :
      1 ≤ (r : ℝ) + 2 := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hLogLinear :
      L ≤ (r : ℝ) + 2 :=
    indexedReciprocal_fresh_log_linear r
  have hCgrid :
      cGrid ≤ |cGrid| * ((r : ℝ) + 2) := by
    have hb :=
      mul_le_mul_of_nonneg_left hRlinear (abs_nonneg cGrid)
    linarith only [hb, le_abs_self cGrid]
  have hBound :
      (oracleComplexity ∅
        (rationalEuclideanVectorCode 2 (realDyadicGrid P r)) : ℝ) + 1 ≤
          M * ((r : ℝ) + 2) := by
    dsimp only [M]
    nlinarith only [hPointCost, hGridCost, hRlinear,
      hLogLinear, hCgrid]
  have hLog :=
    oracle_coarseGrid_complexity_log_of_linear_bound
      ∅ 2 M hM P r hBound
  have hCupper :
      2 * Real.logb 2 M ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self (Real.logb 2 M)]
  change
    2 * Real.logb 2
      ((oracleComplexity ∅
        (rationalEuclideanVectorCode 2
          (realDyadicGrid P r)) : ℝ) + 1) ≤
    2 * L + C
  linarith only [hLog, hCupper]

/-- The positive rational copying fractions and their stage-local
tolerances permit rational caps with strict losses between
one-eighth and one-quarter of the tolerance, independently of
the eventual scale sequence. Stull (2022), Lemma 19. -/
theorem indexedReciprocal_fresh_rational_rates
    (s d : ℝ) (hd : 1 < d)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau) :
    ∃ sq dq : ℕ → ℚ,
      ∀ j,
        0 < (sq j : ℝ) ∧ 0 < (dq j : ℝ) ∧
        (gamma j : ℝ) / 8 < (rate j : ℝ) - (sq j : ℝ) ∧
        (rate j : ℝ) - (sq j : ℝ) < (gamma j : ℝ) / 4 ∧
        (gamma j : ℝ) / 8 < d - (dq j : ℝ) ∧
        d - (dq j : ℝ) < (gamma j : ℝ) / 4 := by
  classical
  rcases hProfile with
    ⟨hRates, _, _, _, hGamma, _, _, _⟩
  have hChoice (j : ℕ) :
      ∃ sq dq : ℚ,
        0 < (sq : ℝ) ∧ 0 < (dq : ℝ) ∧
        (gamma j : ℝ) / 8 < (rate j : ℝ) - (sq : ℝ) ∧
        (rate j : ℝ) - (sq : ℝ) < (gamma j : ℝ) / 4 ∧
        (gamma j : ℝ) / 8 < d - (dq : ℝ) ∧
        d - (dq : ℝ) < (gamma j : ℝ) / 4 := by
    have hgpos : 0 < (gamma j : ℝ) := by
      exact_mod_cast (hGamma j).1
    have hratePos : 0 < (rate j : ℝ) := by
      exact_mod_cast (hRates j).1
    have hrateOne : (rate j : ℝ) < 1 := by
      exact_mod_cast (hRates j).2
    have hsmall : (gamma j : ℝ) ≤ (rate j : ℝ) / 16 := by
      exact_mod_cast (hGamma j).2
    have hgRate : (gamma j : ℝ) < 4 * (rate j : ℝ) := by
      linarith only [hsmall, hratePos]
    have hgD : (gamma j : ℝ) < 4 * d := by
      linarith only [hsmall, hrateOne, hd]
    exact randomRegion_exists_rational_rates
      (rate j : ℝ) d (gamma j : ℝ) hgpos hgRate hgD
  choose sq dq hsqpos hdqpos hsqlo hsqhi hdqlo hdqhi using hChoice
  exact ⟨sq, dq, fun j =>
    ⟨hsqpos j, hdqpos j, hsqlo j, hsqhi j,
      hdqlo j, hdqhi j⟩⟩

/-- A previous copied rate always exceeds the current rate;
therefore the old source-prefix budget cancels leaving at
least (d-1) times the previous scale in the joint triple.
Stull (2022), Lemma 19, stage-rate cancellation. -/
theorem indexedReciprocal_fresh_copy_budget
    (d oldRate currentRate : ℝ) (H r : ℕ)
    (hAnti : currentRate ≤ oldRate) :
    (1 + currentRate) * (r : ℝ) + (d - 1) * (H : ℝ) ≤
      (currentRate * ((r : ℝ) - (H : ℝ)) +
        d * (H : ℝ)) +
      oldRate * (H : ℝ) + ((r : ℝ) - (H : ℝ)) := by
  have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hgap : 0 ≤ oldRate - currentRate :=
    sub_nonneg.mpr hAnti
  have hprod := mul_nonneg hgap hH
  nlinarith only [hprod]

/-- The uniform localized enumeration step uses a fixed cap slack
gamma²/512, the separation coefficient gamma/16, and an
additive gamma/8 loss. Its constant is chosen before the
abscissa, cap advice, and precision levels.
Stull (2022), Lemma 19, localized enumeration. -/
theorem indexedReciprocal_fresh_localized_enumeration
    (a b gamma M : ℝ) (hgamma : 0 < gamma) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (σ : BitString) (r m : ℕ) (eta : ℝ),
        m ≤ r → 0 ≤ eta → eta + gamma ^ 2 / 512 ≤ M →
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters a b) r σ : ℝ) ≤
            (eta + gamma ^ 2 / 512) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius m →
          (eta - gamma ^ 2 / 512) * (r : ℝ) +
            (gamma / 16) * ((r : ℝ) + Real.logb 2
              (dist (lineParameters u v) (lineParameters a b))) ≤
            (advisedPrecisionComplexityNat 2 ∅
              (lineParameters u v) r σ : ℝ)) →
        (advisedPrecisionComplexityNat 3 ∅
          (lineTriplePoint a b x) r σ : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) +
          (conditionalPrecisionComplexityNat 2 2
            (by decide) (by decide) ∅
            (lineParameters a b) (linePoint a b x) m r : ℝ) +
          (gamma / 8) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  have hdelta : 0 < gamma / 16 := by positivity
  have htheta : 0 < gamma ^ 2 / 512 := by positivity
  obtain ⟨C, hC, hlocal⟩ :=
    boundedAbscissa_localized_enumeration
      ∅ a b (gamma / 16) M hdelta hM
  refine ⟨C, hC, ?_⟩
  intro x hx0 hx1 σ r m eta hmr heta hetaM hcost hsep
  have hraw :=
    hlocal x hx0 hx1 σ r m eta (gamma ^ 2 / 512)
      hmr htheta heta hetaM hcost hsep
  have hratio :
      4 * (gamma ^ 2 / 512) / (gamma / 16) = gamma / 8 :=
    randomRegion_tolerance_ratio_eq gamma hgamma
  rw [hratio] at hraw
  exact hraw


/-- Every positive stage tolerance admits a predecessor-scale
threshold after which the rational two-piece cap rate is below
the actual parameter complexity at all later precisions.
The threshold is chosen from the fixed line parameters and
stage rates, without choosing a stage endpoint or a stream.
Stull (2022), Lemma 19, capped parameter information. -/
theorem indexedReciprocal_fresh_parameter_cap
    (a b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (rate gamma sq dq : ℕ → ℚ)
    (hRate : ∀ j, (rate j : ℝ) < 1)
    (hGamma : ∀ j, 0 < (gamma j : ℝ))
    (hsq : ∀ j, (gamma j : ℝ) / 8 <
      (rate j : ℝ) - (sq j : ℝ))
    (hdq : ∀ j, (gamma j : ℝ) / 8 <
      d - (dq j : ℝ)) :
    ∃ need : ℕ → ℕ,
      ∀ j H r, need j ≤ H → H ≤ r →
        (randomRegionRate (sq j) (dq j) H r : ℝ) *
          (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ) := by
  have hChoice (j : ℕ) :
      ∃ R : ℕ, ∀ H r, R ≤ H → H ≤ r →
        (randomRegionRate (sq j) (dq j) H r : ℝ) *
          (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius r) : ℝ) := by
    have hgpos : 0 < (gamma j : ℝ) := hGamma j
    have hdelta : 0 < (gamma j : ℝ) / 16 := by positivity
    have hdnonneg : 0 ≤ d := by linarith only [hd]
    have hdimension :
        ENNReal.ofReal d ≤
          (staticPointDimensions (euclideanPresentation 2) ∅
            (lineParameters a b)).1 := by
      rw [hDim]
    obtain ⟨D, hD⟩ :=
      staticPointDimension_linear_lower 2 ∅
        (lineParameters a b) d hdnonneg hdimension
        ((gamma j : ℝ) / 16) hdelta
    obtain ⟨R, hR⟩ :=
      exists_nat_gt (|D| / ((gamma j : ℝ) / 16) + 2)
    have hquotNonneg :
        0 ≤ |D| / ((gamma j : ℝ) / 16) :=
      div_nonneg (abs_nonneg D) hdelta.le
    have hRpos : 0 < R := by
      have hh : (0 : ℝ) < (R : ℝ) := by
        linarith only [hR, hquotNonneg]
      exact_mod_cast hh
    have hDleR :
        |D| ≤ ((gamma j : ℝ) / 16) * (R : ℝ) := by
      have hh :
          |D| / ((gamma j : ℝ) / 16) < (R : ℝ) := by
        linarith only [hR]
      have hprod := (div_lt_iff₀ hdelta).mp hh
      linarith only [hprod]
    have hSqD :
        (sq j : ℝ) ≤ d - (gamma j : ℝ) / 8 := by
      linarith only [hsq j, hRate j, hd]
    have hDqD :
        (dq j : ℝ) ≤ d - (gamma j : ℝ) / 8 := by
      linarith only [hdq j]
    refine ⟨R, ?_⟩
    intro H r hRH hHr
    have hrPos : 0 < r := hRpos.trans_le (hRH.trans hHr)
    have hRr : (R : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hRH.trans hHr
    have hDsmall :
        D ≤ ((gamma j : ℝ) / 16) * (r : ℝ) := by
      have hscaled :=
        mul_le_mul_of_nonneg_left hRr hdelta.le
      linarith only [le_abs_self D, hDleR, hscaled]
    have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have hHrreal : (H : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hHr
    have hGapNonneg : 0 ≤ (r : ℝ) - (H : ℝ) :=
      sub_nonneg.mpr hHrreal
    have hMul1 :=
      mul_le_mul_of_nonneg_right hSqD hGapNonneg
    have hMul2 :=
      mul_le_mul_of_nonneg_right hDqD hHnonneg
    have hRateIdentity :=
      randomRegionRate_mul_precision (sq j) (dq j)
        H r hrPos
    have hEta :
        (randomRegionRate (sq j) (dq j) H r : ℝ) *
            (r : ℝ) ≤
          (d - (gamma j : ℝ) / 8) * (r : ℝ) := by
      linarith only [hRateIdentity, hMul1, hMul2]
    have hParameter := hD r
    linarith only [hParameter, hDsmall, hEta]
  choose need hneed using hChoice
  exact ⟨need, hneed⟩


/-- A lower bound on the advised parameter–abscissa triple
at the current rational cap implies the weighted joint lower
bound after the current rationalization loss, while retaining
the previous-rate excess (d-1)H.
Stull (2022), Lemma 19, two-piece source information. -/
theorem indexedReciprocal_fresh_joint_weighted_budget
    (d previousRate currentRate gamma : ℝ)
    (sq dq : ℚ) (H r : ℕ)
    (hH : 0 < H) (hHr : H ≤ r)
    (hAnti : currentRate ≤ previousRate)
    (hsq : gamma / 8 < currentRate - (sq : ℝ) ∧
      currentRate - (sq : ℝ) < gamma / 4)
    (hdq : gamma / 8 < d - (dq : ℝ) ∧
      d - (dq : ℝ) < gamma / 4)
    (T E : ℝ)
    (hJoint :
      (randomRegionRate sq dq H r : ℝ) * (r : ℝ) +
        previousRate * (H : ℝ) +
        ((r : ℝ) - (H : ℝ)) - E ≤ T) :
    (1 + currentRate) * (r : ℝ) +
      (d - 1) * (H : ℝ) -
      (gamma / 4) * (r : ℝ) - E ≤ T := by
  have hrPos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hH hHr)
  have hRateGap :=
    (randomRegionRate_gap currentRate d gamma
      sq dq H r hH hHr hsq hdq).2
  have hGapMul :=
    mul_lt_mul_of_pos_right hRateGap hrPos
  have hRatio :
      ((currentRate * ((r : ℝ) - (H : ℝ)) +
        d * (H : ℝ)) / (r : ℝ)) * (r : ℝ) =
      currentRate * ((r : ℝ) - (H : ℝ)) +
        d * (H : ℝ) := by
    field_simp [hrPos.ne']
  have hGap :
      currentRate * ((r : ℝ) - (H : ℝ)) +
        d * (H : ℝ) ≤
      (randomRegionRate sq dq H r : ℝ) * (r : ℝ) +
        (gamma / 4) * (r : ℝ) := by
    rw [sub_mul, hRatio] at hGapMul
    linarith only [hGapMul]
  have hPrevious :=
    indexedReciprocal_fresh_copy_budget
      d previousRate currentRate H r hAnti
  linarith only [hPrevious, hGap, hJoint]

/-- The fixed source and the uniform finite prefix-decoder machine
give one constant for every separated indexed reciprocal stream,
before any scale endpoints or continuation lengths are selected.
Stull (2022), Proposition 16, fresh source information. -/
theorem indexedReciprocalBlockStream_after_lower_uniform
    (a b β : ℝ) (rate : ℕ → ℚ) (y : RealPoint)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
        IsIndexedReciprocalBlockStream β rate h n
          (signedBinaryBit (y 0)) w →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        ∀ j, 0 < j → ∀ r,
          h j ≤ r →
          r ≤ highDimensionIndexedCut rate h (j + 1) →
          (highDimensionIndexedCut rate h j : ℝ) +
            ((r : ℝ) - (h j : ℝ)) -
            C * (Real.logb 2 ((r : ℝ) + 2) +
              Real.logb 2 ((h j : ℝ) + 2)) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b)
            (euclideanOne (binaryReal w))
            (dyadicRadius r) : ℝ) := by
  let O : Set ℕ := lineParameterOracle ∅ a b
  obtain ⟨cTransfer, hcTransfer, hTransferCode⟩ :=
    precisionComplexity_le_of_prefix_decoder
      O indexedReciprocalAfterDecoder
        indexedReciprocalAfterDecoder_computable
  have hy0 : 0 ≤ y 0 := hRandom.1
  have hy1 : y 0 < 1 := hRandom.2.1
  obtain ⟨_, _, cRandom, hcRandom, hRandomBound⟩ := hRandom
  let A : ℝ := 6 * cTransfer + 1
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  let C : ℝ := cRandom + A + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro h n w hw hgrowth hsep
  have hmono : StrictMono h :=
    indexedReciprocalBlockStream_strictMono rate h hsep
  have hcanSource : HasCanonicalBinaryExpansion
      (signedBinaryBit (y 0)) :=
    signedBinaryBit_canonical (y 0)
  have hcanStream : HasCanonicalBinaryExpansion w :=
    indexedReciprocalBlockStream_canonical
      β rate h n (signedBinaryBit (y 0)) w hβ hmono
      (fun j hj => ⟨(hsep j).1, (hsep j).2.1⟩) hw
  have hReal : binaryReal (signedBinaryBit (y 0)) = y 0 :=
    binaryReal_signedBinaryBit (y 0) hy0 hy1
  have hY :
      euclideanOne (binaryReal (signedBinaryBit (y 0))) = y := by
    apply PiLp.ext
    intro k
    have hk : k = (0 : Fin 1) := Fin.eq_zero k
    subst k
    change binaryReal (signedBinaryBit (y 0)) = y 0
    exact hReal
  have hRecover :
      ∀ j, 0 < j → ∀ r,
        h j ≤ r →
        r ≤ highDimensionIndexedCut rate h (j + 1) →
        (precisionComplexityNat (euclideanPresentation 1)
          O y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1)
          O (euclideanOne (binaryReal w))
          (dyadicRadius r) : ℝ) +
        (((binaryPrefix (signedBinaryBit (y 0))
            (h (j - 1))).length +
          ((binaryPrefix (signedBinaryBit (y 0))
            (h j)).drop (highDimensionIndexedCut rate h j)).length : ℕ) : ℝ) +
        A * (Real.logb 2 ((r : ℝ) + 2) +
          Real.logb 2 ((h j : ℝ) + 2)) + A := by
    intro j hj r hr hnext
    let p : ℕ := h (j - 1)
    let q : ℕ := highDimensionIndexedCut rate h j
    let H : ℕ := h j
    let lit : BitString :=
      binaryPrefix (signedBinaryBit (y 0)) p ++
        (binaryPrefix (signedBinaryBit (y 0)) H).drop q
    let codeData : ℕ := Nat.pair p (Nat.pair q H)
    have hcode :
        indexedReciprocalAfterDecoder
          ((binaryPrefix w r, lit), codeData) =
        binaryPrefix (signedBinaryBit (y 0)) r := by
      simpa only [lit, codeData, p, q, H] using
        indexedReciprocalAfterDecoder_stage
          β rate h n (signedBinaryBit (y 0)) w
          hw hsep j r hj hr hnext
    have hTransfer :=
      hTransferCode (signedBinaryBit (y 0)) w
        hcanSource hcanStream r lit codeData hcode
    have hpq : p ≤ q := by
      have hs := (hsep (j - 1)).2.2
      rw [Nat.sub_add_cancel hj] at hs
      exact hs.le
    have hprev : p ≤ r := by
      have hh := hmono.monotone (Nat.sub_le j 1)
      dsimp only [p, H]
      omega
    have hq : q ≤ r := (hsep j).2.1.le.trans hr
    have hH : H ≤ r := hr
    have hMetaLog :
        Real.logb 2 ((codeData : ℝ) + 2) ≤
          4 * Real.logb 2 ((r : ℝ) + 2) := by
      simpa only [codeData, p, q, H] using
        indexedReciprocalAfter_metadata_bound p q H r
          hprev hq hH
    have hLr :
        0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hh : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hh]
    have hLH :
        0 ≤ Real.logb 2 ((h j : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hh : (0 : ℝ) ≤ (h j : ℝ) := Nat.cast_nonneg _
      linarith only [hh]
    have hMetaScaled :=
      mul_le_mul_of_nonneg_left hMetaLog hcTransfer
    have hCoef : 5 * cTransfer ≤ A := by
      dsimp only [A]
      linarith only [hcTransfer]
    have hConst : cTransfer ≤ A := by
      dsimp only [A]
      linarith only [hcTransfer]
    have hScaled :=
      mul_le_mul_of_nonneg_right hCoef hLr
    have hExtra :
        0 ≤ A * Real.logb 2 ((h j : ℝ) + 2) :=
      mul_nonneg hA hLH
    have hLit :
        lit.length =
          (binaryPrefix (signedBinaryBit (y 0))
            (h (j - 1))).length +
          ((binaryPrefix (signedBinaryBit (y 0))
            (h j)).drop (highDimensionIndexedCut rate h j)).length := by
      simp only [lit, List.length_append, p, q, H]
    rw [hY] at hTransfer
    change
      (precisionComplexityNat (euclideanPresentation 1)
        O y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1)
        O (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) +
      (((binaryPrefix (signedBinaryBit (y 0))
          (h (j - 1))).length +
        ((binaryPrefix (signedBinaryBit (y 0))
          (h j)).drop (highDimensionIndexedCut rate h j)).length : ℕ) : ℝ) +
      A * (Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((h j : ℝ) + 2)) + A
    rw [← hLit]
    nlinarith only [hTransfer, hMetaScaled, hScaled,
      hConst, hExtra, hLr, hLH]
  intro j hj r hr hnext
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let LH : ℝ := Real.logb 2 ((h j : ℝ) + 2)
  have hLr : 0 ≤ Lr := by
    dsimp only [Lr]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    linarith only [hh]
  have hLH : 0 ≤ LH := by
    dsimp only [LH]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (h j : ℝ) := Nat.cast_nonneg _
    linarith only [hh]
  have hWord :
      (((binaryPrefix (signedBinaryBit (y 0))
          (h (j - 1))).length +
        ((binaryPrefix (signedBinaryBit (y 0))
          (h j)).drop (highDimensionIndexedCut rate h j)).length : ℕ) : ℝ) ≤
        (h j : ℝ) -
          (highDimensionIndexedCut rate h j : ℝ) + LH := by
    simpa only [LH] using
      (indexedReciprocalBlockStream_literal_budget
        rate h (signedBinaryBit (y 0)) hgrowth hsep j hj)
  have hBound := hRecover j hj r hr hnext
  have hRand := hRandomBound r
  have hCoeffR : cRandom + A ≤ C := by
    dsimp only [C]
    linarith only [hcRandom, hA]
  have hCoeffH : A + 1 ≤ C := by
    dsimp only [C]
    linarith only [hcRandom]
  have hConst : cRandom + A ≤ C := hCoeffR
  have hScaleR := mul_le_mul_of_nonneg_right hCoeffR hLr
  have hScaleH := mul_le_mul_of_nonneg_right hCoeffH hLH
  change
    (highDimensionIndexedCut rate h j : ℝ) +
      ((r : ℝ) - (h j : ℝ)) -
      C * (Lr + LH) - C ≤
    (precisionComplexityNat (euclideanPresentation 1)
      (lineParameterOracle ∅ a b)
      (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ)
  linarith only [hBound, hRand, hWord, hScaleR, hScaleH, hConst]


private theorem indexedReciprocal_fresh_precision_monotone
    (A : Set ℕ) (z : RealPoint) (p q : ℕ)
    (hpq : p ≤ q) :
    precisionComplexityNat (euclideanPresentation 1) A z
      (dyadicRadius p) ≤
    precisionComplexityNat (euclideanPresentation 1) A z
      (dyadicRadius q) := by
  have hrad : dyadicRadius q ≤ dyadicRadius p :=
    dyadicRadius_antitone hpq
  obtain ⟨i, _, hi⟩ :=
    staticPointDimensions_attained (euclideanPresentation 1) A z
      (dyadicRadius q) (dyadicRadius_pos q)
  exact ENat.toNat_le_toNat
    (staticPointDimensions_antitone
      (euclideanPresentation 1) A z hrad)
    (by rw [hi]; exact ENat.natCast_ne_top _)

/-- The indexed stage rate is antitone under stepwise
antitonicity of the rational copying fractions.
Stull (2022), Section 5.2, variable copying rates. -/
private theorem indexedReciprocal_fresh_rate_antitone
    (rate : ℕ → ℚ) (hAnti : ∀ i, rate (i + 1) ≤ rate i)
    (i j : ℕ) (hij : i ≤ j) :
    (rate j : ℝ) ≤ (rate i : ℝ) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
      have hh : (rate (j + 1) : ℝ) ≤ (rate j : ℝ) := by
        exact_mod_cast hAnti j
      exact hh.trans ih

/-- Dyadic logarithms increase with the output precision.
Lutz–Lutz (2018), Appendix A, scale metadata. -/
private theorem indexedReciprocal_fresh_log_monotone
    (p q : ℕ) (hpq : p ≤ q) :
    Real.logb 2 ((p : ℝ) + 2) ≤
      Real.logb 2 ((q : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hh : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  linarith only [hh]

/-- Exponential separation and square-large indexed cuts
make the preceding endpoint logarithmic in every precision
at or above the present cut.
Stull (2022), Proposition 16, sparse-stage information budget. -/
private theorem indexedReciprocal_fresh_previous_log_bound
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hgrowth : ∀ i, 2 ^ h i ≤ h (i + 1))
    (hsq : ∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2)
    (i r : ℕ)
    (hqr : highDimensionIndexedCut rate h (i + 1) ≤ r) :
    (h i : ℝ) ≤ 2 * Real.logb 2 ((r : ℝ) + 2) := by
  have hpowNat :
      2 ^ h i ≤ (r + 2) ^ 2 := by
    have hh := (hgrowth i).trans (hsq (i + 1))
    have hk :
        (highDimensionIndexedCut rate h (i + 1)) ^ 2 ≤
          (r + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact hh.trans hk
  have hpow :
      (2 : ℝ) ^ (h i) ≤ ((r : ℝ) + 2) ^ 2 := by
    exact_mod_cast hpowNat
  have hbound :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (h i))
      hpow
  have hleft :
      Real.logb 2 ((2 : ℝ) ^ (h i)) = (h i : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)]
    ring
  have hright :
      Real.logb 2 (((r : ℝ) + 2) ^ 2) =
        2 * Real.logb 2 ((r : ℝ) + 2) := by
    rw [Real.logb_pow]
    ring
  simpa only [hleft, hright] using hbound

/-- A precision strictly after the first two stage endpoints
belongs to the first stage whose endpoint reaches it.
Stull (2022), Section 5.2, indexed interval partition. -/
private theorem indexedReciprocal_fresh_later_stage_cover
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hmono : StrictMono h)
    (hsep : ∀ j,
      0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧
      h j < highDimensionIndexedCut rate h (j + 1))
    (j t : ℕ) (hjt : t ≤ highDimensionIndexedCut rate h j)
    (ht : h 1 < t) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ j ∧ h (k - 1) < t ∧ t ≤ h k := by
  classical
  have htj : t ≤ h j :=
    hjt.trans (hsep j).2.1.le
  have hex : ∃ k : ℕ, t ≤ h k := ⟨j, htj⟩
  let k : ℕ := Nat.find hex
  have hk : t ≤ h k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex htj
  have hk2 : 2 ≤ k := by
    by_contra hnot
    have hk1 : k ≤ 1 := by omega
    have hh : h k ≤ h 1 := hmono.monotone hk1
    omega
  have hprev : h (k - 1) < t := by
    by_contra hnot
    have hpred : t ≤ h (k - 1) := Nat.le_of_not_gt hnot
    have hmin : k ≤ k - 1 := by
      simpa only [k] using (Nat.find_min' hex hpred)
    omega
  exact ⟨k, hk2, hkj, hprev, hk⟩


/-- Beyond the third indexed stage the first endpoint is
bounded by the dyadic logarithm of the present precision.
Stull (2022), Proposition 16, exponential scale separation. -/
private theorem indexedReciprocal_fresh_first_stage_log_bound
    (h : ℕ → ℕ) (hgrowth : ∀ j, 2 ^ h j ≤ h (j + 1))
    (hmono : StrictMono h) (j r : ℕ)
    (hj : 3 ≤ j) (hpr : h (j - 1) ≤ r) :
    (h 1 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
  have hj2 : 2 ≤ j - 1 := by omega
  have h2r : h 2 ≤ r :=
    (hmono.monotone hj2).trans hpr
  have hpow : 2 ^ h 1 ≤ h 2 := by
    simpa only [Nat.reduceAdd] using hgrowth 1
  have hpR : 2 ^ h 1 ≤ r + 2 := by omega
  have hreal :
      (2 : ℝ) ^ h 1 ≤ (r : ℝ) + 2 := by
    exact_mod_cast hpR
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ h 1)
      hreal
  have hleft :
      Real.logb 2 ((2 : ℝ) ^ h 1) = (h 1 : ℝ) := by
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  simpa only [hleft] using hlog

/-- Every sufficiently late local indexed stream prefix carries
the current copying-rate fraction of source randomness; the
constant precedes the scale schedule, continuation lengths and
selected stream. The exceptional first two stages are excluded
so that the initial endpoint is paid by a logarithm of precision.
Stull (2022), Proposition 16, local prefix-information estimate. -/
theorem indexedReciprocalBlockStream_local_lower_uniform
    (a b β : ℝ) (rate : ℕ → ℚ) (y : RealPoint)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hAnti : ∀ j, rate (j + 1) ≤ rate j)
    (hRate : ∀ j, 0 < rate j ∧ rate j < 1)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h n
          (signedBinaryBit (y 0)) w →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        ∀ j, 3 ≤ j → ∀ r t,
          h (j - 1) ≤ r →
          r ≤ highDimensionIndexedCut rate h j →
          t ≤ r →
          (rate j : ℝ) * (t : ℝ) -
            C * (Real.logb 2 ((r : ℝ) + 2) +
              Real.logb 2 ((h (j - 1) : ℝ) + 2)) - C ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b)
            (euclideanOne (binaryReal w))
            (dyadicRadius t) : ℝ) := by
  obtain ⟨cAfter, hcAfter, hAfterUniform⟩ :=
    indexedReciprocalBlockStream_after_lower_uniform
      a b β rate y hβ hRandom
  let C : ℝ := 16 + 8 * cAfter
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCcoef : 2 + 2 * cAfter ≤ C := by
    dsimp only [C]
    linarith only [hcAfter]
  have hCconst : cAfter + 2 ≤ C := by
    dsimp only [C]
    linarith only [hcAfter]
  refine ⟨C, hC, ?_⟩
  intro h n w hsq hw hgrowth hsep
  let O : Set ℕ := lineParameterOracle ∅ a b
  let z : RealPoint := euclideanOne (binaryReal w)
  have hmono : StrictMono h :=
    indexedReciprocalBlockStream_strictMono rate h hsep
  have hAfter := hAfterUniform h n w hw hgrowth hsep
  intro j hj r t hpr hrj htr
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lprev : ℝ :=
    Real.logb 2 ((h (j - 1) : ℝ) + 2)
  have hLr : 0 ≤ Lr := by
    dsimp only [Lr]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hh]
  have hLprev : 0 ≤ Lprev := by
    dsimp only [Lprev]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hh : (0 : ℝ) ≤ (h (j - 1) : ℝ) := Nat.cast_nonneg _
    linarith only [hh]
  have hKnonneg :
      (0 : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1)
          O z (dyadicRadius t) : ℝ) := Nat.cast_nonneg _
  have hratej : (0 : ℝ) ≤ (rate j : ℝ) ∧ (rate j : ℝ) ≤ 1 := by
    constructor
    · exact_mod_cast (hRate j).1.le
    · exact_mod_cast (hRate j).2.le
  have htReal : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  by_cases hbase : t ≤ h 1
  · have hrateBound :
        (rate j : ℝ) * (t : ℝ) ≤ (h 1 : ℝ) := by
      have hmult :=
        mul_le_mul_of_nonneg_right hratej.2 htReal
      have htOne : (t : ℝ) ≤ (h 1 : ℝ) := by
        exact_mod_cast hbase
      nlinarith only [hmult, htOne]
    change
      (rate j : ℝ) * (t : ℝ) -
        C * (Lr + Lprev) - C ≤
      (precisionComplexityNat (euclideanPresentation 1)
        O z (dyadicRadius t) : ℝ)
    have hFirstLog :
        (h 1 : ℝ) ≤ Lr :=
      indexedReciprocal_fresh_first_stage_log_bound
        h hgrowth hmono j r hj hpr
    have hUnit : (1 : ℝ) ≤ C := by
      dsimp only [C]
      linarith only [hcAfter]
    have hFirstPaid :
        (h 1 : ℝ) ≤ C * Lr :=
      hFirstLog.trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hUnit hLr)
    have hSpare : 0 ≤ C * Lprev :=
      mul_nonneg hC hLprev
    linarith only [hrateBound, hKnonneg, hFirstPaid, hSpare, hC]
  · have ht1 : h 1 < t := Nat.lt_of_not_ge hbase
    obtain ⟨k, hk2, hkj, hkt, htk⟩ :=
      indexedReciprocal_fresh_later_stage_cover
        rate h hmono hsep j t (htr.trans hrj) ht1
    let i : ℕ := k - 1
    have hi : 0 < i := by dsimp only [i]; omega
    have hik : i + 1 = k := by dsimp only [i]; omega
    have hiJ : i ≤ j := by dsimp only [i]; omega
    have hrateik :
        (rate j : ℝ) ≤ (rate i : ℝ) :=
      indexedReciprocal_fresh_rate_antitone rate hAnti i j hiJ
    have hratek :
        (rate j : ℝ) ≤ (rate k : ℝ) :=
      indexedReciprocal_fresh_rate_antitone rate hAnti k j hkj
    have hRi : (0 : ℝ) ≤ (rate i : ℝ) ∧ (rate i : ℝ) ≤ 1 := by
      constructor
      · exact_mod_cast (hRate i).1.le
      · exact_mod_cast (hRate i).2.le
    have hRk : (0 : ℝ) ≤ (rate k : ℝ) ∧ (rate k : ℝ) ≤ 1 := by
      constructor
      · exact_mod_cast (hRate k).1.le
      · exact_mod_cast (hRate k).2.le
    have hIt : h i ≤ t := by
      dsimp only [i] at hkt ⊢
      omega
    have hIr : h i ≤ r := hIt.trans htr
    have hlogT : Real.logb 2 ((t : ℝ) + 2) ≤ Lr :=
      indexedReciprocal_fresh_log_monotone t r htr
    have hlogI : Real.logb 2 ((h i : ℝ) + 2) ≤ Lr :=
      indexedReciprocal_fresh_log_monotone (h i) r hIr
    by_cases hfresh : t ≤ highDimensionIndexedCut rate h k
    · have hNext :
          t ≤ highDimensionIndexedCut rate h (i + 1) := by
        simpa only [hik] using hfresh
      have hAfterBound :=
        hAfter i hi t hIt hNext
      have hfloor :
          (rate i : ℝ) * (h i : ℝ) <
            (highDimensionIndexedCut rate h i : ℝ) + 1 := by
        change (rate i : ℝ) * (h i : ℝ) <
          (Nat.floor ((rate i : ℝ) * (h i : ℝ)) : ℝ) + 1
        exact Nat.lt_floor_add_one _
      have hrateComp :
          (rate j : ℝ) * (t : ℝ) ≤
            (highDimensionIndexedCut rate h i : ℝ) +
              ((t : ℝ) - (h i : ℝ)) + 1 := by
        have hhI :
            (0 : ℝ) ≤ (h i : ℝ) := Nat.cast_nonneg _
        have hit : (h i : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast hIt
        have hfirst :=
          mul_le_mul_of_nonneg_right hrateik hhI
        have hgap :
            (0 : ℝ) ≤ (t : ℝ) - (h i : ℝ) :=
          sub_nonneg.mpr hit
        have hsecond :
            (rate j : ℝ) * ((t : ℝ) - (h i : ℝ)) ≤
              (t : ℝ) - (h i : ℝ) := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hratej.2 hgap)
        nlinarith only [hfirst, hsecond, hfloor]
      have hAfterLogs :
          cAfter * (Real.logb 2 ((t : ℝ) + 2) +
            Real.logb 2 ((h i : ℝ) + 2)) ≤
              2 * cAfter * Lr := by
        have hsum : Real.logb 2 ((t : ℝ) + 2) +
            Real.logb 2 ((h i : ℝ) + 2) ≤ 2 * Lr := by
          linarith only [hlogT, hlogI]
        have hm := mul_le_mul_of_nonneg_left hsum hcAfter
        nlinarith only [hm]
      have hbudget := mul_le_mul_of_nonneg_right hCcoef hLr
      have hspare : 0 ≤ C * Lprev :=
        mul_nonneg hC hLprev
      change
        (rate j : ℝ) * (t : ℝ) -
          C * (Lr + Lprev) - C ≤
        (precisionComplexityNat (euclideanPresentation 1)
          O z (dyadicRadius t) : ℝ)
      change
        (highDimensionIndexedCut rate h i : ℝ) +
          ((t : ℝ) - (h i : ℝ)) -
            cAfter * (Real.logb 2 ((t : ℝ) + 2) +
              Real.logb 2 ((h i : ℝ) + 2)) - cAfter ≤
          (precisionComplexityNat (euclideanPresentation 1)
            O z (dyadicRadius t) : ℝ) at hAfterBound
      nlinarith only [hAfterBound, hrateComp, hAfterLogs,
        hbudget, hCconst, hspare, hLr]
    · have hcutlt :
          highDimensionIndexedCut rate h k < t := by omega
      let q : ℕ := highDimensionIndexedCut rate h k
      have hiq : h i ≤ q := by
        have hh := (hsep i).2.2
        simpa only [hik, q] using hh.le
      have hqr : q ≤ r := by
        dsimp only [q]
        omega
      have hAfterBound :=
        hAfter i hi q hiq
          (by simpa only [hik, q] using le_rfl)
      have hMonoCost :
          (precisionComplexityNat (euclideanPresentation 1)
            O z (dyadicRadius q) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1)
            O z (dyadicRadius t) : ℝ) := by
        exact_mod_cast
          (indexedReciprocal_fresh_precision_monotone O z q t
            (by dsimp only [q]; omega))
      have hPrevLog :
          (h i : ℝ) ≤ 2 * Lr := by
        simpa only [Lr, q] using
          indexedReciprocal_fresh_previous_log_bound
            rate h hgrowth hsq i r
            (by simpa only [hik, q] using hqr)
      have hlogQ : Real.logb 2 ((q : ℝ) + 2) ≤ Lr :=
        indexedReciprocal_fresh_log_monotone q r hqr
      have hfloor :
          (rate k : ℝ) * (h k : ℝ) < (q : ℝ) + 1 := by
        dsimp only [q, highDimensionIndexedCut]
        exact Nat.lt_floor_add_one _
      have hrateComp :
          (rate j : ℝ) * (t : ℝ) ≤ (q : ℝ) + 1 := by
        have htH : (t : ℝ) ≤ (h k : ℝ) := by
          exact_mod_cast htk
        have hk0 : (0 : ℝ) ≤ (h k : ℝ) :=
          Nat.cast_nonneg _
        have hrateScaled :=
          mul_le_mul_of_nonneg_right hratek hk0
        have htimeScaled :=
          mul_le_mul_of_nonneg_left htH hratej.1
        nlinarith only [hrateScaled, htimeScaled, hfloor]
      have hAfterLogs :
          cAfter * (Real.logb 2 ((q : ℝ) + 2) +
            Real.logb 2 ((h i : ℝ) + 2)) ≤
              2 * cAfter * Lr := by
        have hsum : Real.logb 2 ((q : ℝ) + 2) +
            Real.logb 2 ((h i : ℝ) + 2) ≤ 2 * Lr := by
          linarith only [hlogQ, hlogI]
        have hm := mul_le_mul_of_nonneg_left hsum hcAfter
        nlinarith only [hm]
      have hcostnonneg :
          (0 : ℝ) ≤ (highDimensionIndexedCut rate h i : ℝ) :=
        Nat.cast_nonneg _
      have hbudget := mul_le_mul_of_nonneg_right hCcoef hLr
      have hspare : 0 ≤ C * Lprev :=
        mul_nonneg hC hLprev
      change
        (rate j : ℝ) * (t : ℝ) -
          C * (Lr + Lprev) - C ≤
        (precisionComplexityNat (euclideanPresentation 1)
          O z (dyadicRadius t) : ℝ)
      change
        (highDimensionIndexedCut rate h i : ℝ) +
          ((q : ℝ) - (h i : ℝ)) -
            cAfter * (Real.logb 2 ((q : ℝ) + 2) +
              Real.logb 2 ((h i : ℝ) + 2)) - cAfter ≤
          (precisionComplexityNat (euclideanPresentation 1)
            O z (dyadicRadius q) : ℝ) at hAfterBound
      nlinarith only [hAfterBound, hMonoCost, hrateComp,
        hAfterLogs, hPrevLog, hcostnonneg,
        hbudget, hCconst, hspare]


/-- The indexed source-prefix lower bound is preserved under the
parameter oracle and fixed cap advice with one machine constant
chosen before the indexed schedule and the final stream.
Stull (2022), Lemma 19 and Proposition 16, advised fresh information. -/
theorem indexedReciprocal_fresh_advised_abscissa_lower
    (a b β : ℝ) (rate : ℕ → ℚ) (y : RealPoint)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hAnti : ∀ j, rate (j + 1) ≤ rate j)
    (hRate : ∀ j, 0 < rate j ∧ rate j < 1)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h n
          (signedBinaryBit (y 0)) w →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        ∀ η : ℝ, 0 ≤ η →
        ∀ j, 3 ≤ j → ∀ r t,
          h (j - 1) ≤ r →
          r ≤ highDimensionIndexedCut rate h j →
          t ≤ r →
          (rate j : ℝ) * (t : ℝ) -
            C * (Real.logb 2 ((r : ℝ) + 2) +
              Real.logb 2 ((h (j - 1) : ℝ) + 2)) - C ≤
          (advisedConditionalPrecisionComplexityNat 1 2
            (by decide) (by decide) ∅
            (euclideanOne (binaryReal w))
            (lineParameters a b) t r
            (advisedCapAdvice 2 (by decide) ∅
              (lineParameters a b) η r) : ℝ) := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨C₀, hC₀, hLocal⟩ :=
    indexedReciprocalBlockStream_local_lower_uniform
      a b β rate y hβ hAnti hRate hRandom
  obtain ⟨C₁, c₁, hC₁, hc₁, hPoint⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨C₂, hC₂, hPres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ p
  let C : ℝ := C₀ + C₁ + c₁ + C₂ + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hC₀, hC₁, hc₁, hC₂]
  refine ⟨C, hC, ?_⟩
  intro h n w hsq hw hgrowth hsep η hη j hj r t hpr hrj htr
  let x : ℝ := binaryReal w
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lprev : ℝ :=
    Real.logb 2 ((h (j - 1) : ℝ) + 2)
  have hLr : 0 ≤ Lr := indexedReciprocal_fresh_log_nonneg r
  have hLprev : 0 ≤ Lprev :=
    indexedReciprocal_fresh_log_nonneg (h (j - 1))
  have hSource :
      (rate j : ℝ) * (t : ℝ) -
        C₀ * (Lr + Lprev) - C₀ ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius t) : ℝ) := by
    simpa only [x, Lr, Lprev] using
      (hLocal h n w hsq hw hgrowth hsep
        j hj r t hpr hrj htr)
  have hOracle :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius t) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r : ℝ) +
        C₁ * Lr + c₁ := by
    simpa only [lineParameterOracle, p, Lr] using
      hPoint (euclideanOne x) t r htr
  have hPreservation :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r
        (advisedCapAdvice 2 (by decide) ∅ p η r) : ℝ) +
        C₂ * Lr + C₂ := by
    simpa only [p, Lr] using
      hPres η hη (euclideanOne x) t r
  have hRcoeff : C₀ + C₁ + C₂ ≤ C := by
    dsimp only [C]
    linarith only [hc₁]
  have hPrevCoeff : C₀ ≤ C := by
    dsimp only [C]
    linarith only [hC₁, hc₁, hC₂]
  have hConst : C₀ + c₁ + C₂ ≤ C := by
    dsimp only [C]
    linarith only [hC₁]
  have hRScaled :=
    mul_le_mul_of_nonneg_right hRcoeff hLr
  have hPrevScaled :=
    mul_le_mul_of_nonneg_right hPrevCoeff hLprev
  have hError :
      C₀ * (Lr + Lprev) + C₀ + C₁ * Lr +
          c₁ + C₂ * Lr + C₂ ≤
      C * (Lr + Lprev) + C := by
    nlinarith only [hRScaled, hPrevScaled, hConst]
  change
      (rate j : ℝ) * (t : ℝ) -
        C * (Lr + Lprev) - C ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r
        (advisedCapAdvice 2 (by decide) ∅ p η r) : ℝ)
  linarith only [hSource, hOracle, hPreservation, hError]

/-- In every indexed fresh interval, the advised parameter–abscissa
triple contains the parameter cap, the preceding cut's source bits
and the fresh bits accumulated after the preceding endpoint.
The constant is independent of the schedule and final stream.
Stull (2022), Lemma 19, joint information at a fresh precision. -/
theorem indexedReciprocal_fresh_joint_lower
    (a b β : ℝ) (rate : ℕ → ℚ) (y : RealPoint)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
        IsIndexedReciprocalBlockStream β rate h n
          (signedBinaryBit (y 0)) w →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        ∀ η : ℝ, 0 ≤ η →
        ∀ j, 2 ≤ j → ∀ r,
          h (j - 1) ≤ r →
          r ≤ highDimensionIndexedCut rate h j →
          η * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (lineParameters a b) (dyadicRadius r) : ℝ) →
          η * (r : ℝ) +
            (highDimensionIndexedCut rate h (j - 1) : ℝ) +
            ((r : ℝ) - (h (j - 1) : ℝ)) -
            C * (Real.logb 2 ((r : ℝ) + 2) +
              Real.logb 2 ((h (j - 1) : ℝ) + 2)) - C ≤
            (advisedPrecisionComplexityNat 3 ∅
              (lineTriplePoint a b (binaryReal w)) r
              (advisedCapAdvice 2 (by decide) ∅
                (lineParameters a b) η r) : ℝ) := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨Cafter, hCafter, hAfter⟩ :=
    indexedReciprocalBlockStream_after_lower_uniform
      a b β rate y hβ hRandom
  obtain ⟨Coracle, cOracle, hCoracle, hcOracle, hOracle⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨Cpres, hCpres, hPres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨Ccap, hCcap, hCap⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) ∅ p
  obtain ⟨Cchain, hCchain, hChain⟩ :=
    indexedReciprocal_uniform_advised_chain
      1 2 (by decide) (by decide) ∅ p
  let C : ℝ :=
    8 + Cafter + Coracle + cOracle + Cpres + Ccap + Cchain
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro h n w hw hgrowth hsep η hη j hj r hHr hrCut hηr
  let x : ℝ := binaryReal w
  let H : ℕ := h (j - 1)
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lprev : ℝ := Real.logb 2 ((H : ℝ) + 2)
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅ p η r
  have hLr : 0 ≤ Lr := indexedReciprocal_fresh_log_nonneg r
  have hLprev : 0 ≤ Lprev :=
    indexedReciprocal_fresh_log_nonneg H
  have hj1 : 0 < j - 1 := by omega
  have hstep : j - 1 + 1 = j := Nat.sub_add_cancel (by omega : 0 < j)
  have hAfterLower :
      (highDimensionIndexedCut rate h (j - 1) : ℝ) +
          ((r : ℝ) - (H : ℝ)) -
        Cafter * (Lr + Lprev) - Cafter ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius r) : ℝ) := by
    have h := hAfter h n w hw hgrowth hsep
      (j - 1) hj1 r
      (by simpa only [H] using hHr)
      (by simpa only [hstep] using hrCut)
    simpa only [x, H, Lr, Lprev] using h
  have hOracleBound :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r : ℝ) +
        Coracle * Lr + cOracle := by
    simpa only [lineParameterOracle, p, Lr] using
      hOracle (euclideanOne x) r r le_rfl
  have hPresBound :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r σ : ℝ) +
        Cpres * Lr + Cpres := by
    simpa only [p, σ, Lr] using
      hPres η hη (euclideanOne x) r r
  have hCapAt := (hCap η hη r).2 r le_rfl
  have hCapLower :
      η * (r : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) +
        Ccap * Lr + Ccap := by
    have hmin :
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) ∅
            p (dyadicRadius r) : ℝ) =
          η * (r : ℝ) := min_eq_left hηr
    rw [hmin] at hCapAt
    have hlo := (abs_le.mp hCapAt).1
    dsimp only [σ, Lr] at hlo ⊢
    linarith only [hlo]
  have hChainBound :
      (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) +
        Cchain * Lr + Cchain := by
    simpa only [lineTriplePoint, p] using
      (hChain (euclideanOne x) σ r).2
  have hCoeffR :
      Cafter + Coracle + Cpres + Ccap + Cchain ≤ C := by
    dsimp only [C]
    linarith only [hCafter, hCoracle, hcOracle, hCpres,
      hCcap, hCchain]
  have hCoeffPrev : Cafter ≤ C := by
    dsimp only [C]
    linarith only [hCoracle, hcOracle, hCpres, hCcap, hCchain]
  have hConst :
      Cafter + cOracle + Cpres + Ccap + Cchain ≤ C := by
    dsimp only [C]
    linarith only [hCafter, hCoracle, hCpres, hCcap, hCchain, hcOracle]
  have hScaledR := mul_le_mul_of_nonneg_right hCoeffR hLr
  have hScaledPrev :=
    mul_le_mul_of_nonneg_right hCoeffPrev hLprev
  have hError :
      Cafter * (Lr + Lprev) + Cafter + Coracle * Lr +
        cOracle + Cpres * Lr + Cpres + Ccap * Lr + Ccap +
        Cchain * Lr + Cchain ≤ C * (Lr + Lprev) + C := by
    nlinarith only [hScaledR, hScaledPrev, hConst]
  change
    η * (r : ℝ) +
      (highDimensionIndexedCut rate h (j - 1) : ℝ) +
        ((r : ℝ) - (H : ℝ)) -
      C * (Lr + Lprev) - C ≤
    (advisedPrecisionComplexityNat 3 ∅
      (lineTriplePoint a b x) r σ : ℝ)
  linarith only [hAfterLower, hOracleBound,
    hPresBound, hCapLower, hChainBound, hError]



/-- A competing incident line at fresh precision carries the
capped parameter information and the current rational-rate
fraction of the remaining annular digits. The overhead is
independent of the future scale sequence and abscissa.
Stull (2022), Lemma 19, competing-line information. -/
theorem indexedReciprocal_fresh_competing_line_lower
    (a b β : ℝ) (rate : ℕ → ℚ) (y : RealPoint)
    (hβ : 0 < β ∧ β < 1 / 8)
    (hAnti : ∀ j, rate (j + 1) ≤ rate j)
    (hRate : ∀ j, 0 < rate j ∧ rate j < 1)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
        (∀ j, h j ≤ (highDimensionIndexedCut rate h j) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h n
          (signedBinaryBit (y 0)) w →
        (∀ j, 2 ^ h j ≤ h (j + 1)) →
        (∀ j, 0 < highDimensionIndexedCut rate h j ∧
          highDimensionIndexedCut rate h j < h j ∧
          h j < highDimensionIndexedCut rate h (j + 1)) →
        ∀ η : ℝ, 0 ≤ η →
        ∀ j, 3 ≤ j → ∀ r k,
          h (j - 1) ≤ k → k ≤ r →
          r ≤ highDimensionIndexedCut rate h j →
          ∀ u v : ℝ,
            u * binaryReal w + v = a * binaryReal w + b →
            (u, v) ≠ (a, b) →
            dyadicRadius (k + 1) ≤
              dist (lineParameters a b) (lineParameters u v) →
            dist (lineParameters a b) (lineParameters u v) ≤
              dyadicRadius k →
            min (η * (r : ℝ))
              (precisionComplexityNat (euclideanPresentation 2) ∅
                (lineParameters a b) (dyadicRadius k) : ℝ) +
              (rate j : ℝ) * ((r - k : ℕ) : ℝ) -
              C * (Real.logb 2 ((r : ℝ) + 2) +
                Real.logb 2 ((h (j - 1) : ℝ) + 2)) - C ≤
            (advisedPrecisionComplexityNat 2 ∅
              (lineParameters u v) r
              (advisedCapAdvice 2 (by decide) ∅
                (lineParameters a b) η r) : ℝ) := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨C₀, hC₀, hSource⟩ :=
    indexedReciprocal_fresh_advised_abscissa_lower
      a b β rate y hβ hAnti hRate hRandom
  obtain ⟨C₁, hC₁, hCap⟩ :=
    randomRegion_cap_precision_lower_uniform ∅ p
  obtain ⟨C₂, hC₂, hAlt⟩ :=
    boundedAbscissa_lineAlternative_lower ∅ a b
  let C : ℝ := C₀ + C₁ + C₂ + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro h n w hsq hw hgrowth hsep η hη j hj
    r k hmk hkr hrCut u v hIncident hneq hDist hClose
  let x : ℝ := binaryReal w
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lprev : ℝ :=
    Real.logb 2 ((h (j - 1) : ℝ) + 2)
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅ p η r
  have hLr : 0 ≤ Lr := indexedReciprocal_fresh_log_nonneg r
  have hLprev : 0 ≤ Lprev :=
    indexedReciprocal_fresh_log_nonneg (h (j - 1))
  have hrPrev : h (j - 1) ≤ r := hmk.trans hkr
  have hSourceCost :
      (rate j : ℝ) * ((r - k : ℕ) : ℝ) -
          C₀ * (Lr + Lprev) - C₀ ≤
        (advisedConditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅
          (euclideanOne x) p (r - k) r σ : ℝ) := by
    simpa only [x, p, σ, Lr, Lprev] using
      hSource h n w hsq hw hgrowth hsep
        η hη j hj r (r - k) hrPrev hrCut (Nat.sub_le r k)
  have hCapCost :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          p (dyadicRadius k) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 ∅ p k σ : ℝ) +
          C₁ * Lr + C₁ := by
    simpa only [p, σ, Lr] using hCap η hη r k hkr
  have hx : 0 ≤ x ∧ x ≤ 1 := by
    simpa only [x] using indexedReciprocal_fresh_abscissa_bounds w
  have hAlternative :
      (advisedPrecisionComplexityNat 2 ∅ p k σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅
          (euclideanOne x) p (r - k) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r σ : ℝ) +
          C₂ * Lr + C₂ := by
    simpa only [x, p, σ, Lr] using
      hAlt x hx.1 hx.2 σ u v r k
        hIncident hneq hDist hClose hkr
  have hCoeff : C₀ + C₁ + C₂ ≤ C := by
    dsimp only [C]
    linarith only [hC₀, hC₁, hC₂]
  have hCoeffPrev : C₀ ≤ C := by
    dsimp only [C]
    linarith only [hC₁, hC₂]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hLr
  have hScaledPrev :=
    mul_le_mul_of_nonneg_right hCoeffPrev hLprev
  have hError :
      C₀ * (Lr + Lprev) + C₀ + C₁ * Lr + C₁ +
          C₂ * Lr + C₂ ≤ C * (Lr + Lprev) + C := by
    nlinarith only [hScaled, hScaledPrev, hCoeff]
  change
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          p (dyadicRadius k) : ℝ) +
        (rate j : ℝ) * ((r - k : ℕ) : ℝ) -
        C * (Lr + Lprev) - C ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ)
  linarith only [hSourceCost, hCapCost, hAlternative, hError]



/-- A dyadic annular upper distance controls its logarithmic
distance term by the remaining output precision.
Stull (2022), Lemma 19, annular scale inequality. -/
private theorem indexedReciprocal_fresh_annulus_log
    (r k : ℕ) (hkr : k ≤ r)
    (D : ℝ) (hD : 0 < D)
    (hUpper : D ≤ dyadicRadius k)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    γ * ((r : ℝ) + Real.logb 2 D) ≤
      γ * ((r - k : ℕ) : ℝ) := by
  have hlogradius :
      Real.logb 2 (dyadicRadius k) = -(k : ℝ) := by
    change Real.logb 2 (((2 : ℝ)⁻¹) ^ k) = -(k : ℝ)
    rw [Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hlog :
      Real.logb 2 D ≤ -(k : ℝ) := by
    calc
      Real.logb 2 D ≤ Real.logb 2 (dyadicRadius k) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hD hUpper
      _ = -(k : ℝ) := hlogradius
  have hcast : ((r - k : ℕ) : ℝ) =
      (r : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hkr]
  have hbase :
      (r : ℝ) + Real.logb 2 D ≤ ((r - k : ℕ) : ℝ) := by
    linarith only [hlog, hcast]
  exact mul_le_mul_of_nonneg_left hbase hγ

/-- The current rational cap rate satisfies the localized
separation inequality against every distinct incident line
within the preceding-stage dyadic annulus. The separation
threshold is selected from fixed stage data independently
of the schedule, the current endpoint and the future abscissa.
Stull (2022), Lemma 19, localized annular information. -/
theorem indexedReciprocal_fresh_local_separation
    (a b d β s : ℝ)
    (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hβ : 0 < β ∧ β < 1 / 8)
    (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau)
    (y : RealPoint)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (sq dq : ℕ → ℚ)
    (hRates : ∀ j,
      0 < (sq j : ℝ) ∧ 0 < (dq j : ℝ) ∧
      (gamma j : ℝ) / 8 <
        (rate j : ℝ) - (sq j : ℝ) ∧
      (rate j : ℝ) - (sq j : ℝ) <
        (gamma j : ℝ) / 4 ∧
      (gamma j : ℝ) / 8 <
        d - (dq j : ℝ) ∧
      d - (dq j : ℝ) < (gamma j : ℝ) / 4) :
    ∃ R : ℕ → ℕ,
      ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
        (∀ i, h i ≤ (highDimensionIndexedCut rate h i) ^ 2) →
        IsIndexedReciprocalBlockStream β rate h n
          (signedBinaryBit (y 0)) w →
        (∀ i, 2 ^ h i ≤ h (i + 1)) →
        (∀ i, 0 < highDimensionIndexedCut rate h i ∧
          highDimensionIndexedCut rate h i < h i ∧
          h i < highDimensionIndexedCut rate h (i + 1)) →
        ∀ j, 3 ≤ j →
        ∀ r, R j ≤ r →
          h (j - 1) < r →
          r ≤ highDimensionIndexedCut rate h j →
        ∀ u v : ℝ,
          u * binaryReal w + v = a * binaryReal w + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius (h (j - 1)) →
          let eta : ℝ :=
            randomRegionRate (sq j) (dq j) (h (j - 1)) r
          (eta - (gamma j : ℝ) ^ 2 / 512) * (r : ℝ) +
            ((gamma j : ℝ) / 16) *
              ((r : ℝ) + Real.logb 2
                (dist (lineParameters u v) (lineParameters a b))) ≤
            (advisedPrecisionComplexityNat 2 ∅
              (lineParameters u v) r
              (advisedCapAdvice 2 (by decide) ∅
                (lineParameters a b) eta r) : ℝ) := by
  classical
  have hAnti : ∀ i, rate (i + 1) ≤ rate i :=
    hProfile.2.1
  have hRate : ∀ i, 0 < rate i ∧ rate i < 1 :=
    hProfile.1
  obtain ⟨Ccomp, hCcomp, hComp⟩ :=
    indexedReciprocal_fresh_competing_line_lower
      a b β rate y hβ hAnti hRate hRandom
  have hChoice (j : ℕ) :
      ∃ R : ℕ,
        ∀ (h n : ℕ → ℕ) (w : ℕ → Bool),
          (∀ i, h i ≤ (highDimensionIndexedCut rate h i) ^ 2) →
          IsIndexedReciprocalBlockStream β rate h n
            (signedBinaryBit (y 0)) w →
          (∀ i, 2 ^ h i ≤ h (i + 1)) →
          (∀ i, 0 < highDimensionIndexedCut rate h i ∧
            highDimensionIndexedCut rate h i < h i ∧
            h i < highDimensionIndexedCut rate h (i + 1)) →
          3 ≤ j → ∀ r,
          R ≤ r → h (j - 1) < r →
          r ≤ highDimensionIndexedCut rate h j →
          ∀ u v : ℝ,
            u * binaryReal w + v = a * binaryReal w + b →
            dyadicRadius r ≤
              dist (lineParameters u v) (lineParameters a b) →
            dist (lineParameters u v) (lineParameters a b) <
              dyadicRadius (h (j - 1)) →
            let eta : ℝ :=
              randomRegionRate (sq j) (dq j) (h (j - 1)) r
            (eta - (gamma j : ℝ) ^ 2 / 512) * (r : ℝ) +
              ((gamma j : ℝ) / 16) *
                ((r : ℝ) + Real.logb 2
                  (dist (lineParameters u v) (lineParameters a b))) ≤
              (advisedPrecisionComplexityNat 2 ∅
                (lineParameters u v) r
                (advisedCapAdvice 2 (by decide) ∅
                  (lineParameters a b) eta r) : ℝ) := by
    let g : ℝ := (gamma j : ℝ)
    let δ : ℝ := g / 16
    let θ : ℝ := g ^ 2 / 512
    let ζ : ℝ := θ / 4
    have hg : 0 < g := by
      dsimp only [g]
      exact_mod_cast (hProfile.2.2.2.2.1 j).1
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    have hδrate : δ ≤ (rate j : ℝ) := by
      have hsmall : g ≤ (rate j : ℝ) / 16 := by
        dsimp only [g]
        exact_mod_cast (hProfile.2.2.2.2.1 j).2
      dsimp only [δ]
      have hRatePos : 0 < (rate j : ℝ) := by
        exact_mod_cast (hRate j).1
      linarith only [hsmall, hRatePos]
    have hθ : 0 < θ := by dsimp only [θ]; positivity
    have hζ : 0 < ζ := by dsimp only [ζ]; positivity
    obtain ⟨D, hParameter⟩ :=
      staticPointDimension_linear_lower
        2 ∅ (lineParameters a b) d
        (by linarith only [hd.1]) hDim.ge ζ hζ
    let E : ℝ := 4 * Ccomp + |D| + 8
    have _hE : 0 ≤ E := by dsimp only [E]; positivity
    have hEcoeff : 2 * Ccomp ≤ E := by
      dsimp only [E]
      linarith only [hCcomp, abs_nonneg D]
    have hEconst : Ccomp + |D| ≤ E := by
      dsimp only [E]
      linarith only [hCcomp]
    obtain ⟨R, hR⟩ :=
      eventually_logarithmic_precision_bound
        E (θ / 2) (by positivity)
    refine ⟨R, ?_⟩
    intro h n w hsq hw hgrowth hsep hj r hrR hHrl hrCut
      u v hIncident hDistLow hDistHigh
    let m : ℕ := h (j - 1)
    let eta : ℝ := randomRegionRate (sq j) (dq j) m r
    let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
    let Lm : ℝ := Real.logb 2 ((m : ℝ) + 2)
    let distance : ℝ :=
      dist (lineParameters u v) (lineParameters a b)
    let σ : BitString := advisedCapAdvice 2 (by decide) ∅
      (lineParameters a b) eta r
    have hmPos : 0 < m := by
      have hi : 0 < j - 1 := by omega
      have hh := (hsep (j - 1)).2.1
      dsimp only [m]
      omega
    have hmr : m ≤ r := by
      dsimp only [m]
      omega
    have hrPos : 0 < r := lt_of_lt_of_le hmPos hmr
    have hrReal : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
    have hmReal : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
    have hmle : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
    have hRr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hLr : 0 ≤ Lr := indexedReciprocal_fresh_log_nonneg r
    have hLm : 0 ≤ Lm := indexedReciprocal_fresh_log_nonneg m
    have hLmLe : Lm ≤ Lr := by
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      have hh : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
      linarith only [hh]
    have hEtaMul :
        eta * (r : ℝ) =
          (sq j : ℝ) * ((r : ℝ) - (m : ℝ)) +
            (dq j : ℝ) * (m : ℝ) := by
      simpa only [eta] using
        randomRegionRate_mul_precision (sq j) (dq j) m r hrPos
    have hEta : 0 ≤ eta := by
      have hRemainder : 0 ≤ (r : ℝ) - (m : ℝ) :=
        sub_nonneg.mpr hmle
      have hsum :
          0 ≤ (sq j : ℝ) * ((r : ℝ) - (m : ℝ)) +
            (dq j : ℝ) * (m : ℝ) :=
        add_nonneg
          (mul_nonneg (hRates j).1.le hRemainder)
          (mul_nonneg (hRates j).2.1.le hmReal.le)
      nlinarith only [hEtaMul, hsum, hrReal]
    have hGapNum :=
      (randomRegionRate_gap
        (rate j : ℝ) d g (sq j) (dq j) m r hmPos hmr
        ⟨(hRates j).2.2.1, (hRates j).2.2.2.1⟩
        ⟨(hRates j).2.2.2.2.1, (hRates j).2.2.2.2.2⟩).1
    have hAlpha :
        (eta + δ) * (r : ℝ) ≤
          (rate j : ℝ) * ((r : ℝ) - (m : ℝ)) +
            d * (m : ℝ) := by
      have hgdelta :
          δ < ((rate j : ℝ) * ((r : ℝ) - (m : ℝ)) +
            d * (m : ℝ)) / (r : ℝ) - eta := by
        dsimp only [δ]
        linarith only [hGapNum, hg]
      have hh := mul_lt_mul_of_pos_right hgdelta hrReal
      have hdiv :
          (((rate j : ℝ) * ((r : ℝ) - (m : ℝ)) +
            d * (m : ℝ)) / (r : ℝ)) * (r : ℝ) =
            (rate j : ℝ) * ((r : ℝ) - (m : ℝ)) +
              d * (m : ℝ) := by
        field_simp [hrReal.ne']
      nlinarith only [hh, hdiv]
    have hDpos : 0 < distance := by
      dsimp only [distance]
      exact (dyadicRadius_pos r).trans_le hDistLow
    have hMone : dyadicRadius m < 1 := by
      have hrad : dyadicRadius m ≤ dyadicRadius 1 :=
        dyadicRadius_antitone hmPos
      have hOne : dyadicRadius 1 = (1 / 2 : ℝ) := by
        norm_num [dyadicRadius]
      linarith only [hrad, hOne]
    have hDone : distance < 1 := by
      dsimp only [distance]
      linarith only [hDistHigh, hMone]
    obtain ⟨k, hkr, hAnnLower, hAnnUpper⟩ :=
      exists_dyadicRadius_bracket
        distance r hDpos hDone hDistLow
    have hmk : m ≤ k := by
      by_contra hbad
      have hsmall : k + 1 ≤ m := by omega
      have hrad : dyadicRadius m ≤ dyadicRadius (k + 1) :=
        dyadicRadius_antitone hsmall
      have hh : dyadicRadius (k + 1) < distance := hAnnLower
      linarith only [hrad, hh, hDistHigh]
    have hNotEqual : (u, v) ≠ (a, b) := by
      intro heq
      have hu : u = a := congrArg Prod.fst heq
      have hv : v = b := congrArg Prod.snd heq
      have hzero : distance = 0 := by
        dsimp only [distance]
        rw [hu, hv, dist_self]
      linarith only [hDpos, hzero]
    let E₀ : ℝ := Ccomp * (Lr + Lm) + Ccomp
    have hCompBound :
        min (eta * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) +
          (rate j : ℝ) * ((r - k : ℕ) : ℝ) - E₀ ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r σ : ℝ) := by
      have hh :=
        hComp h n w hsq hw hgrowth hsep
          eta hEta j hj r k hmk hkr hrCut
          u v hIncident hNotEqual
          (by simpa only [distance, dist_comm] using hAnnLower.le)
          (by simpa only [distance, dist_comm] using hAnnUpper)
      simpa only [eta, E₀, σ, Lr, Lm, m, sub_sub] using hh
    have hEbound :
        E₀ + |D| ≤ E * Lr + E := by
      have hscaled :=
        mul_le_mul_of_nonneg_right hEcoeff hLr
      have hscaledLm :=
        mul_le_mul_of_nonneg_left hLmLe hCcomp
      dsimp only [E₀]
      linarith only [hscaled, hscaledLm, hEconst]
    have hAbsorb :
        E * Lr + E ≤ (θ / 2) * (r : ℝ) := by
      simpa only [Lr] using hR r hrR
    have hζk : ζ * (k : ℝ) ≤ (θ / 4) * (r : ℝ) := by
      have hk : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      have hh := mul_le_mul_of_nonneg_left hk hζ.le
      simpa only [ζ] using hh
    have hBudget :
        E₀ + ζ * (k : ℝ) + |D| ≤ θ * (r : ℝ) := by
      have hsmall :
          E₀ + ζ * (k : ℝ) + |D| ≤
            (3 / 4 : ℝ) * (θ * (r : ℝ)) := by
        nlinarith only [hEbound, hAbsorb, hζk]
      have hθr : 0 ≤ θ * (r : ℝ) :=
        mul_nonneg hθ.le hRr
      nlinarith only [hsmall, hθr]
    have hPlain :
        (d - ζ) * (k : ℝ) - |D| ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) := by
      have hh := hParameter k
      linarith only [hh, le_abs_self D]
    have hNumerical :
        (eta - θ) * (r : ℝ) +
          δ * ((r - k : ℕ) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r σ : ℝ) := by
      have hrd : (rate j : ℝ) ≤ d := by
        have hh : (rate j : ℝ) < 1 := by
          exact_mod_cast (hRate j).2
        linarith only [hh, hd.1]
      exact randomRegion_min_separation
        d (rate j : ℝ) δ θ eta ζ |D| E₀
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ)
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r σ : ℝ)
        r m k hmk hkr hδ hδrate hrd hζ.le
        (abs_nonneg D) hAlpha hBudget hPlain hCompBound
    have hLogDistance :
        δ * ((r : ℝ) + Real.logb 2 distance) ≤
          δ * ((r - k : ℕ) : ℝ) :=
      indexedReciprocal_fresh_annulus_log
        r k hkr distance hDpos hAnnUpper δ hδ
    change
      (eta - θ) * (r : ℝ) +
        δ * ((r : ℝ) + Real.logb 2 distance) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ)
    exact (add_le_add le_rfl hLogDistance).trans hNumerical
  choose R hR using hChoice
  refine ⟨R, ?_⟩
  intro h n w hsq hw hgrowth hsep j hj r hrR hHrl hrCut u v
    hIncident hDistLow hDistHigh
  exact hR j h n w hsq hw hgrowth hsep hj
    r hrR hHrl hrCut u v hIncident hDistLow hDistHigh



/-- The fresh-region information loss includes the current
rationalization tolerance, the preceding crossing tolerance,
and the preceding good-scale tolerance. The finite initial
stages are paid by a vacuous coefficient.
Stull (2022), Lemma 19, stage-dependent error rate. -/
noncomputable def indexedReciprocalFreshError
    (gamma tau : ℕ → ℚ) (j : ℕ) : ℝ :=
  if j < 3 then 2 else
    4 * (gamma j : ℝ) +
      8 * (tau (j - 1) : ℝ) +
        4 * ((2 : ℝ)⁻¹) ^ (j - 1)

/-- The explicit fresh-region error is nonnegative at every
stage and converges to zero for every indexed copy profile,
without requiring the good-scale error to be negligible
relative to the current fresh tolerance.
Stull (2022), Lemma 19, error-limit bookkeeping. -/
theorem indexedReciprocalFreshError_nonneg_tendsto
    (s : ℝ) (rate gamma tau : ℕ → ℚ)
    (hProfile : IsIndexedCopyProfile s rate gamma tau) :
    (∀ j, 0 ≤ indexedReciprocalFreshError gamma tau j) ∧
      Tendsto (indexedReciprocalFreshError gamma tau)
        atTop (nhds 0) := by
  have hGpos : ∀ j, 0 ≤ (gamma j : ℝ) := by
    intro j
    exact_mod_cast (hProfile.2.2.2.2.1 j).1.le
  have hTpos : ∀ j, 0 ≤ (tau j : ℝ) := by
    intro j
    exact_mod_cast (hProfile.2.2.2.2.2.1 j).1.le
  have hNonneg : ∀ j, 0 ≤ indexedReciprocalFreshError gamma tau j := by
    intro j
    by_cases hj : j < 3
    · simp [indexedReciprocalFreshError, hj]
    · simp only [indexedReciprocalFreshError, ite_eq_right hj]
      have hg := hGpos j
      have ht := hTpos (j - 1)
      have hp : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (j - 1) := by positivity
      linarith only [hg, ht, hp]
  have hShift :
      Tendsto (fun j : ℕ => j - 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (N + 1)] with j hj
    omega
  have hGamma :
      Tendsto (fun j => (gamma j : ℝ)) atTop (nhds 0) :=
    hProfile.2.2.2.2.2.2.1
  have hTau :
      Tendsto (fun j => (tau j : ℝ)) atTop (nhds 0) :=
    hProfile.2.2.2.2.2.2.2
  have hTauPrev :
      Tendsto (fun j => (tau (j - 1) : ℝ))
        atTop (nhds 0) := hTau.comp hShift
  have hPow :
      Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (j - 1))
        atTop (nhds 0) := by
    have hbase :
        Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n)
          atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    exact hbase.comp hShift
  have hSum :
      Tendsto (fun j : ℕ =>
        4 * (gamma j : ℝ) +
          8 * (tau (j - 1) : ℝ) +
            4 * ((2 : ℝ)⁻¹) ^ (j - 1))
        atTop (nhds 0) := by
    have h :=
      ((hGamma.const_mul 4).add (hTauPrev.const_mul 8)).add
        (hPow.const_mul 4)
    simpa only [mul_zero, zero_add, add_zero] using h
  have hEqual :
      (fun j : ℕ => indexedReciprocalFreshError gamma tau j)
        =ᶠ[atTop]
      (fun j : ℕ =>
        4 * (gamma j : ℝ) +
          8 * (tau (j - 1) : ℝ) +
            4 * ((2 : ℝ)⁻¹) ^ (j - 1)) := by
    filter_upwards [eventually_ge_atTop 3] with j hj
    simp only [indexedReciprocalFreshError, ite_eq_right
      (not_lt.mpr hj)]
  exact ⟨hNonneg, hSum.congr' hEqual.symm⟩

/-- The predecessor tolerance in the fresh error is precisely
the good-scale tolerance at the preceding stage, alongside
the preceding crossing tolerance.
Stull (2022), Lemma 19, numerical error decomposition. -/
theorem indexedReciprocalFreshError_at_late_stage
    (gamma tau : ℕ → ℚ) (j : ℕ) (hj : 3 ≤ j) :
    indexedReciprocalFreshError gamma tau j =
      4 * (gamma j : ℝ) +
        8 * (tau (j - 1) : ℝ) +
          4 * ((2 : ℝ) ^ (j - 1))⁻¹ := by
  simp only [indexedReciprocalFreshError, ite_eq_right
    (not_lt.mpr hj), inv_pow]

/-- The first two indexed stages automatically satisfy the
fresh-region point-complexity lower inequality because their
chosen error makes the required coefficient negative.
Stull (2022), Lemma 19, finite initial stages. -/
theorem indexedReciprocal_fresh_initial_stages
    (a b : ℝ) (rate gamma tau : ℕ → ℚ)
    (hRate : ∀ j, (rate j : ℝ) < 1)
    (w : ℕ → Bool) (j r : ℕ) (hj : j < 3) :
    (1 + (rate j : ℝ) -
      indexedReciprocalFreshError gamma tau j) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal w))
          (dyadicRadius r) : ℝ) := by
  have hCoeff : 1 + (rate j : ℝ) - 2 ≤ 0 := by
    linarith only [hRate j]
  have hNonpositive :
      (1 + (rate j : ℝ) - 2) * (r : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hCoeff (Nat.cast_nonneg r)
  have hCost : (0 : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ) :=
    Nat.cast_nonneg _
  simpa only [indexedReciprocalFreshError, ite_eq_left hj] using
    hNonpositive.trans hCost

/-- Once the fresh-region lower estimate is established beyond
the first two stages, its explicit vanishing error and finite
initial-stage bound give the estimate at every positive stage.
Stull (2022), Lemma 19, stage gluing. -/
theorem indexedReciprocal_fresh_gluing
    (a b : ℝ) (rate gamma tau : ℕ → ℚ)
    (hRate : ∀ j, (rate j : ℝ) < 1)
    (h : ℕ → ℕ) (w : ℕ → Bool)
    (hLate :
      ∀ j, 3 ≤ j → ∀ r,
        h (j - 1) < r →
        r ≤ highDimensionIndexedCut rate h j →
        (1 + (rate j : ℝ) -
          indexedReciprocalFreshError gamma tau j) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal w))
          (dyadicRadius r) : ℝ)) :
    ∀ j, 0 < j → ∀ r,
      h (j - 1) < r →
      r ≤ highDimensionIndexedCut rate h j →
      (1 + (rate j : ℝ) -
        indexedReciprocalFreshError gamma tau j) * (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (binaryReal w))
        (dyadicRadius r) : ℝ) := by
  intro j hj r hprev hrCut
  by_cases hsmall : j < 3
  · exact indexedReciprocal_fresh_initial_stages
      a b rate gamma tau hRate w j r hsmall
  · exact hLate j (by omega) r hprev hrCut



/-- The midpoint coding allowance can be selected before the
entire scale sequence; only its formal arguments range over
the eventual schedule. Stull (2022), Lemma 19. -/
theorem indexedReciprocal_previous_midpoint_all_scales
    (a b d : ℝ) (rate tau : ℕ → ℚ)
    (hRate : ∀ k, 0 ≤ (rate k : ℝ))
    (Cx : ℝ) (hCx : 0 ≤ Cx) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℕ → ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ j, 0 < j →
      let H := h (j - 1)
      let S := highDimensionIndexedCut rate h (j - 1)
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius H) : ℝ) ≤
          (d + ((2 : ℝ) ^ (j - 1))⁻¹) * (H : ℝ) →
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅ (euclideanOne x)
        (lineParameters a b) H H : ℝ) ≤
          (S : ℝ) + Cx * Real.logb 2 ((H : ℝ) + 2) + Cx →
      (1 + (rate (j - 1) : ℝ) -
        2 * (tau (j - 1) : ℝ)) * (H : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius H) : ℝ) →
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x) H H : ℝ) ≤
        ((d - 1) + ((2 : ℝ) ^ (j - 1))⁻¹ +
          2 * (tau (j - 1) : ℝ)) * (H : ℝ) +
          C * Real.logb 2 ((H : ℝ) + 2) + C := by
  obtain ⟨Cmap, hCmap, hMap⟩ :=
    indexedReciprocal_parameterLinePoint_le_triple a b
  obtain ⟨Cgrid, hCgrid, hGrid⟩ :=
    indexedReciprocal_fresh_point_grid_log a b
  obtain ⟨cForward, hForward⟩ :=
    euclideanPointChain_with_conditionCode
      1 2 (by decide) (by decide) ∅
  obtain ⟨cReverse, hReverse⟩ :=
    euclideanPointChain_with_conditionCode
      2 2 (by decide) (by decide) ∅
  let C : ℝ :=
    48 + Cx + Cmap + Cgrid + |cForward| + |cReverse|
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCoeff : 34 + Cx + Cmap ≤ C := by
    dsimp only [C]
    linarith only [hCgrid, abs_nonneg cForward,
      abs_nonneg cReverse]
  have hConst :
      Cx + Cmap + Cgrid + cForward + cReverse ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cForward, le_abs_self cReverse]
  refine ⟨C, hC, ?_⟩
  intro h x hx0 hx1 j hj
  dsimp only
  intro hParam hXupper hPointLower
  let H : ℕ := h (j - 1)
  let S : ℕ := highDimensionIndexedCut rate h (j - 1)
  let L : ℝ := Real.logb 2 ((H : ℝ) + 2)
  let p : PlanePoint := lineParameters a b
  let P : PlanePoint := linePoint a b x
  have hL : 0 ≤ L := indexedReciprocal_fresh_log_nonneg H
  have hCut :
      (S : ℝ) ≤ (rate (j - 1) : ℝ) * (H : ℝ) := by
    change
      (Nat.floor ((rate (j - 1) : ℝ) *
        (h (j - 1) : ℝ)) : ℝ) ≤
      (rate (j - 1) : ℝ) * (h (j - 1) : ℝ)
    exact Nat.floor_le
      (mul_nonneg (hRate (j - 1)) (Nat.cast_nonneg _))
  have hJoint :
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend p P) (dyadicRadius H) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius H) : ℝ) +
        Cmap * L + Cmap := by
    simpa only [p, P, L] using hMap x hx0 hx1 H
  have hChainForward :
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius H) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius H) : ℝ) +
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅ (euclideanOne x) p H H : ℝ) +
        16 * L + cForward := by
    simpa only [lineTriplePoint, p, L] using
      (hForward (euclideanOne x) p H).1
  have hGridLog :
      2 * Real.logb 2
          ((oracleComplexity ∅
            (rationalEuclideanVectorCode 2
              (realDyadicGrid P H)) : ℝ) + 1) ≤
        2 * L + Cgrid := by
    simpa only [P, L] using hGrid x hx0 hx1 H
  have hChainReverse :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius H) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H H : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend p P) (dyadicRadius H) : ℝ) +
        18 * L + Cgrid + cReverse := by
    have hh := (hReverse p P H).2
    dsimp only [L] at hGridLog ⊢
    linarith only [hh, hGridLog]
  have hParamBound :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius H) : ℝ) ≤
          (d + ((2 : ℝ) ^ (j - 1))⁻¹) * (H : ℝ) := by
    simpa only [p, H] using hParam
  have hXBound :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅ (euclideanOne x) p H H : ℝ) ≤
          (S : ℝ) + Cx * L + Cx := by
    simpa only [p, S, H, L] using hXupper
  have hPointBound :
      (1 + (rate (j - 1) : ℝ) -
        2 * (tau (j - 1) : ℝ)) * (H : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius H) : ℝ) := by
    simpa only [P, H] using hPointLower
  have hRaw :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H H : ℝ) ≤
      ((d - 1) + ((2 : ℝ) ^ (j - 1))⁻¹ +
        2 * (tau (j - 1) : ℝ)) * (H : ℝ) +
        (34 + Cmap + Cx) * L +
        (Cmap + Cx + Cgrid + cForward + cReverse) := by
    linarith only [hJoint, hChainForward, hChainReverse,
      hParamBound, hXBound, hPointBound, hCut]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) ∅ p P H H : ℝ) ≤
    ((d - 1) + ((2 : ℝ) ^ (j - 1))⁻¹ +
      2 * (tau (j - 1) : ℝ)) * (H : ℝ) + C * L + C
  linarith only [hRaw, hScaled, hConst]


/-- Any stage-dependent logarithmic coding overhead can be
absorbed uniformly at every future precision above a
preselected predecessor threshold. The threshold depends
only on the fixed stage data and not on the future scale.
Stull (2022), Lemma 19, logarithmic lookahead estimate. -/
theorem indexedReciprocal_fresh_logarithmic_lookahead
    (gamma : ℕ → ℚ)
    (hGamma : ∀ j, 0 < (gamma j : ℝ))
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (stageNeed : ℕ → ℕ) :
    ∃ freshNeed : ℕ → ℕ,
      ∀ j H r, freshNeed j ≤ H → H ≤ r →
        stageNeed j ≤ r ∧
        C j * (Real.logb 2 ((r : ℝ) + 2) +
          Real.logb 2 ((H : ℝ) + 2)) + C j + 1 ≤
          ((gamma j : ℝ) / 8) * (r : ℝ) := by
  have hChoice (j : ℕ) :
      ∃ R : ℕ, ∀ r, R ≤ r →
        (2 * C j + 1) * Real.logb 2 ((r : ℝ) + 2) +
            (2 * C j + 1) ≤
          ((gamma j : ℝ) / 8) * (r : ℝ) := by
    have _hBound : 0 ≤ 2 * C j + 1 := by
      linarith only [hC j]
    have hPos : 0 < (gamma j : ℝ) / 8 :=
      div_pos (hGamma j) (by norm_num)
    exact eventually_logarithmic_precision_bound
      (2 * C j + 1) ((gamma j : ℝ) / 8) hPos
  choose R hR using hChoice
  refine ⟨fun j => max (stageNeed j) (R j), ?_⟩
  intro j H r hNeed hHr
  have hStage : stageNeed j ≤ r :=
    ((le_max_left _ _).trans hNeed).trans hHr
  have hAbs : R j ≤ r :=
    ((le_max_right _ _).trans hNeed).trans hHr
  have hLogMono :
      Real.logb 2 ((H : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hcast : (H : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hHr
    linarith only [hcast]
  have hLogNonneg := indexedReciprocal_fresh_log_nonneg r
  have hScaled :=
    mul_le_mul_of_nonneg_left hLogMono (hC j)
  have hError :
      C j * (Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((H : ℝ) + 2)) + C j + 1 ≤
      (2 * C j + 1) * Real.logb 2 ((r : ℝ) + 2) +
        (2 * C j + 1) := by
    nlinarith only [hScaled, hC j, hLogNonneg]
  exact ⟨hStage, hError.trans (hR j r hAbs)⟩

/-- The capped joint source bound, the previous midpoint cost
and the localized enumeration cost imply the desired fresh
point lower bound with explicit previous good-scale and
crossing losses. The remainder budgets are fully numerical.
Stull (2022), Lemma 19, three-information calculation. -/
theorem indexedReciprocal_fresh_information_arithmetic
    (d previousRate currentRate gamma rho tau : ℝ)
    (sq dq : ℚ) (H r : ℕ) (S : ℕ)
    (hH : 0 < H) (hHr : H ≤ r)
    (hAnti : currentRate ≤ previousRate)
    (hGamma : 0 ≤ gamma) (hRho : 0 ≤ rho)
    (hTau : 0 ≤ tau)
    (hsq : gamma / 8 < currentRate - (sq : ℝ) ∧
      currentRate - (sq : ℝ) < gamma / 4)
    (hdq : gamma / 8 < d - (dq : ℝ) ∧
      d - (dq : ℝ) < gamma / 4)
    (hCut : previousRate * (H : ℝ) ≤ (S : ℝ) + 1)
    (P T Q E₁ E₂ E₃ : ℝ)
    (hEnumeration :
      T ≤ P + Q + (gamma / 8) * (r : ℝ) + E₁)
    (hCondition :
      Q ≤ (d - 1 + rho + 2 * tau) * (H : ℝ) + E₂)
    (hJoint :
      (randomRegionRate sq dq H r : ℝ) * (r : ℝ) +
        (S : ℝ) + ((r : ℝ) - (H : ℝ)) - E₃ ≤ T)
    (hErrors : E₁ + E₂ + E₃ + 1 ≤
      (gamma / 2) * (r : ℝ)) :
    (1 + currentRate - (gamma + rho + 2 * tau)) *
      (r : ℝ) ≤ P := by
  have hJointCut :
      (randomRegionRate sq dq H r : ℝ) * (r : ℝ) +
        previousRate * (H : ℝ) +
        ((r : ℝ) - (H : ℝ)) - (E₃ + 1) ≤ T := by
    linarith only [hJoint, hCut]
  have hWeighted :=
    indexedReciprocal_fresh_joint_weighted_budget
      d previousRate currentRate gamma sq dq H r hH hHr
      hAnti hsq hdq T (E₃ + 1) hJointCut
  have hHrReal : (H : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hHr
  have hLoss : 0 ≤ rho + 2 * tau := by
    linarith only [hRho, hTau]
  have hScaled :=
    mul_le_mul_of_nonneg_left hHrReal hLoss
  have hConditionR :
      Q ≤ (d - 1) * (H : ℝ) +
        (rho + 2 * tau) * (r : ℝ) + E₂ := by
    linarith only [hCondition, hScaled]
  have hrNonneg : 0 ≤ (r : ℝ) :=
    Nat.cast_nonneg _
  have hMargin : 0 ≤ (gamma / 8) * (r : ℝ) :=
    mul_nonneg (div_nonneg hGamma (by norm_num)) hrNonneg
  linarith only [hWeighted, hEnumeration,
    hConditionR, hErrors, hMargin]


end Kolmogorov.PointToSet
