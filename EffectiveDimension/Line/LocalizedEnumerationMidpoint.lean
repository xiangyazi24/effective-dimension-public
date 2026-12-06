/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedEnumerationContexts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Dyadic midpoint geometry and local line enumeration

The rational midpoint of a signed dyadic cell is used as the
localization center. Its encoding is distinct from the signed
floor at the next finer precision. The localized incidence
test selects codes relative to the original oracle and finite
advice and its constants do not depend on the search scale.

Reference: D. M. Stull, "The Dimension Spectrum Conjecture for
Planar Lines", ICALP (2022), Lemma 6; N. Lutz and D. M. Stull,
"Bounding the Dimension of Points on a Line" (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The rational dyadic precision-r grid code of a point on a line.
Stull (2022), Lemma 6. -/
noncomputable def linePointGridCode
    (a b x : ℝ) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode 2
    (realDyadicGrid (linePoint a b x) r)

/-- The rational midpoint of the signed dyadic parameter cell
at precision m+3, encoded with its scale m.
Stull (2022), Lemma 6. -/
noncomputable def lineParameterMidpointCode
    (a b : ℝ) (m : ℕ) : BitString :=
  localizedLineMidpointCode
    (rationalEuclideanVectorCode 2
      (realDyadicGrid (lineParameters a b) (m + 3))) m

/-- A midpoint code is canonical under the rational-vector
encoder and decoder. Stull (2022), Lemma 6. -/
theorem lineParameterMidpointCode_canonical
    (a b : ℝ) (m : ℕ) :
    rationalEuclideanVectorCode 2
      (rationalEuclideanVectorDecode 2
        (lineParameterMidpointCode a b m)) =
      lineParameterMidpointCode a b m := by
  simp [lineParameterMidpointCode, localizedLineMidpointCode,
    rationalEuclideanVectorDecode_code]

/-- Each coordinate of the midpoint of the dyadic parameter
cell is within dyadic precision m+4 of the true parameter.
Stull (2022), Lemma 6, midpoint estimate. -/
theorem lineParameterMidpoint_coordinate_error
    (a b : ℝ) (m : ℕ) (j : Fin 2) :
    |(rationalEuclideanVectorDecode 2
        (lineParameterMidpointCode a b m) j : ℝ) -
        (lineParameters a b) j| ≤ dyadicRadius (m + 4) := by
  simpa only [lineParameterMidpointCode] using
    localizedLineMidpointCode_center_error
      (lineParameters a b) m j

/-- The rational midpoint belongs to the scale-m Euclidean
ball around the true slope/intercept point.
Stull (2022), Lemma 6, midpoint geometry. -/
theorem lineParameterMidpoint_distance
    (a b : ℝ) (m : ℕ) :
    dist (rationalEuclideanPoint
      (rationalEuclideanVectorDecode 2
        (lineParameterMidpointCode a b m)))
      (lineParameters a b) ≤ dyadicRadius m := by
  let u : Fin 2 → ℚ :=
    rationalEuclideanVectorDecode 2
      (lineParameterMidpointCode a b m)
  let p : PlanePoint := lineParameters a b
  have hcoord (j : Fin 2) :
      |(u j : ℝ) - p j| ≤ dyadicRadius (m + 4) := by
    simpa only [u, p] using
      lineParameterMidpoint_coordinate_error a b m j
  have hrad : 0 ≤ dyadicRadius (m + 4) :=
    (dyadicRadius_pos (m + 4)).le
  have hsquare (j : Fin 2) :
      ((u j : ℝ) - p j) ^ 2 ≤
        (dyadicRadius (m + 4)) ^ 2 := by
    have hh :=
      (sq_le_sq₀ (abs_nonneg _) hrad).mpr (hcoord j)
    simpa only [sq_abs] using hh
  have hsq :
      dist (rationalEuclideanPoint u) p ^ 2 =
        ((u 0 : ℝ) - p 0) ^ 2 +
          ((u 1 : ℝ) - p 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, rationalEuclideanPoint_apply, sq_abs]
  have hsqBound :
      dist (rationalEuclideanPoint u) p ^ 2 ≤
        2 * (dyadicRadius (m + 4)) ^ 2 := by
    nlinarith only [hsq, hsquare 0, hsquare 1]
  have hscale :
      dyadicRadius (m + 4) =
        (1 / 16 : ℝ) * dyadicRadius m := by
    simp only [dyadicRadius, pow_add]
    norm_num
    ring
  have hbound :
      2 * (dyadicRadius (m + 4)) ^ 2 ≤
        (dyadicRadius m) ^ 2 := by
    rw [hscale]
    nlinarith only [sq_nonneg (dyadicRadius m)]
  change dist (rationalEuclideanPoint u) p ≤ dyadicRadius m
  exact (sq_le_sq₀ dist_nonneg (dyadicRadius_pos m).le).mp
    (hsqBound.trans hbound)

/-- Every rational precision-r center of the true line passes
the localized incidence test with the dyadic midpoint as
localization center when m+4 ≤ r.
Stull (2022), Lemma 6, midpoint completeness. -/
theorem localizedLine_midpoint_test_complete (a b x : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ),
      dist (rationalEuclideanPoint p₀)
        (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧
      ∀ (m r i : ℕ), m + 4 ≤ r →
        dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius r →
        localizedLineTest p₀ M
          (lineMidpointTestWord
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m) r m)
          (natBits (euclideanCanonicalIndex 2 i)) = true := by
  obtain ⟨p₀, M, hp₀, hM, hcomplete⟩ :=
    lineEnumerationTest_complete a b x
  refine ⟨p₀, M, hp₀, hM, ?_⟩
  intro m r i hmr hi
  let X : BitString := linePointGridCode a b x r
  let y : BitString := natBits (euclideanCanonicalIndex 2 i)
  let c : Fin 2 → ℚ :=
    rationalEuclideanVectorDecode 2
      (lineParameterMidpointCode a b m)
  have hcenter : ∀ j : Fin 2,
      |(c j : ℝ) - (lineParameters a b) j| ≤
        dyadicRadius (m + 4) := by
    intro j
    simpa only [c] using
      lineParameterMidpoint_coordinate_error a b m j
  have hcode :
      rationalEuclideanVectorCode 2 c =
        lineParameterMidpointCode a b m := by
    simpa only [c] using
      lineParameterMidpointCode_canonical a b m
  have hcenterIndex :
      (euclideanPresentation 2).ι i =
        rationalEuclideanPoint
          (rationalEuclideanVectorDecode 2 y) := by
    rw [euclideanPresentation_center_rationalVector 2 i]
    congr 1
    simp [y, rationalEuclideanVectorDecode,
      euclideanCanonicalIndex, natBits, decodeBits_natBits]
  have hy :
      dist (rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2 y))
        (lineParameters a b) < dyadicRadius r := by
    rw [← hcenterIndex]
    exact hi
  have hglobal :
      lineEnumerationTest p₀ M (pairCode X (natBits r)) y = true := by
    simpa only [X, y, linePointGridCode] using
      hcomplete r (by omega) i hi
  have htest :=
    localizedLineTest_accepts_nearby_center a b p₀ c M
      (pairCode X (natBits r)) y m r hmr hy hcenter hglobal
  rw [hcode] at htest
  simpa only [lineMidpointTestWord, X, y] using htest

/-- The fixed oracle's budgeted enumeration selects a rational
line whose exact incident line is within the requested
dyadic localization radius, when the precision gap is large.
The bound is uniform in advice, scales, and the integer budget.
Stull (2022), Lemma 6, localized search. -/
theorem localizedLine_midpoint_search_choice
    (A : Set ℕ) (a b x : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ) (H : ℕ),
      dist (rationalEuclideanPoint p₀)
        (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧ 4 ≤ H ∧
      ∀ (σ : BitString) (m r budget : ℕ),
        m + H ≤ r →
        advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ ≤ budget →
        ∃ y : BitString,
          y ∈ budgetedSearchOutput A
            (localizedLineTest p₀ M)
            (localizedLineTest_computable p₀ M)
            σ (lineMidpointTestWord
              (linePointGridCode a b x r)
              (lineParameterMidpointCode a b m) r m) budget ∧
          localizedLineTest p₀ M
            (lineMidpointTestWord
              (linePointGridCode a b x r)
              (lineParameterMidpointCode a b m) r m) y = true ∧
          oraclePrefixComplexityNat A y σ ≤ budget ∧
          dist
            (lineParameters
              (rationalEuclideanVectorDecode 2 y 0 : ℝ)
              (a * x + b -
                (rationalEuclideanVectorDecode 2 y 0 : ℝ) * x))
            (lineParameters a b) < dyadicRadius m := by
  obtain ⟨p₀, M, hp₀, hM, hcomplete⟩ :=
    localizedLine_midpoint_test_complete a b x
  obtain ⟨H₀, hlocal⟩ :=
    localizedLine_test_incident_locality a b x p₀ M hM
  let H : ℕ := max 4 H₀
  have hH : 4 ≤ H := le_max_left 4 H₀
  refine ⟨p₀, M, H, hp₀, hM, hH, ?_⟩
  intro σ m r budget hmr hbudget
  have hmr4 : m + 4 ≤ r := by omega
  have hmr₀ : m + H₀ ≤ r := by
    dsimp [H] at hmr
    omega
  let X : BitString := linePointGridCode a b x r
  let center : BitString := lineParameterMidpointCode a b m
  let w : BitString := lineMidpointTestWord X center r m
  have haccepted (i : ℕ)
      (hi : dist ((euclideanPresentation 2).ι i)
        (lineParameters a b) < dyadicRadius r) :
      localizedLineTest p₀ M w
        (natBits (euclideanCanonicalIndex 2 i)) = true := by
    simpa only [w, X, center] using
      hcomplete m r i hmr4 hi
  have hlocalTest (y : BitString)
      (htest : localizedLineTest p₀ M w y = true) :
      dist
        (lineParameters
          (rationalEuclideanVectorDecode 2 y 0 : ℝ)
          (a * x + b -
            (rationalEuclideanVectorDecode 2 y 0 : ℝ) * x))
        (lineParameters a b) < dyadicRadius m := by
    let c : Fin 2 → ℚ :=
      rationalEuclideanVectorDecode 2 center
    have hc : ∀ j : Fin 2,
        |(c j : ℝ) - (lineParameters a b) j| ≤
          dyadicRadius (m + 4) := by
      intro j
      simpa only [c, center] using
        lineParameterMidpoint_coordinate_error a b m j
    have hcode :
        rationalEuclideanVectorCode 2 c = center := by
      simpa only [c, center] using
        lineParameterMidpointCode_canonical a b m
    have htest' :
        localizedLineTest p₀ M
          (pairCode
            (pairCode
              (rationalEuclideanVectorCode 2
                (realDyadicGrid (linePoint a b x) r))
              (natBits r))
            (pairCode (rationalEuclideanVectorCode 2 c) (natBits m)))
          y = true := by
      rw [hcode]
      simpa only [w, X, center, lineMidpointTestWord,
        linePointGridCode] using htest
    have hh := hlocal m r c y hmr₀ hc htest'
    dsimp only at hh
    exact hh.2
  obtain ⟨y, hy, htest, hcost, hnear⟩ :=
    localizedLine_search_choice A a b x p₀ M
      σ w r m budget hbudget haccepted hlocalTest
  refine ⟨y, ?_, ?_, hcost, hnear⟩
  · simpa only [w, X, center] using hy
  · simpa only [w, X, center] using htest

/-- A selected rational line code specifies a nearby exactly
incident line. Its advised r-precision complexity is bounded by
the code's conditional prefix complexity plus O(log r), with
constants independent of the finite advice and scales.
Stull (2022), Lemma 6; Lutz–Stull (2020), Lemma 3.1. -/
theorem localizedLine_incident_code_bounds
    (A : Set ℕ) (a b x : ℝ)
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀)
      (lineParameters a b) < (1 / 8 : ℝ))
    (hM : 0 ≤ M) :
    ∃ (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (σ : BitString) (m r : ℕ) (y : BitString),
        localizedLineTest p₀ M
          (lineMidpointTestWord
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m) r m) y = true →
        let u := rationalEuclideanVectorDecode 2 y
        let q := lineParameters (u 0 : ℝ)
          (a * x + b - (u 0 : ℝ) * x)
        dist (rationalEuclideanPoint u) q ≤
          B * dyadicRadius r ∧
        (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (oraclePrefixComplexityNat A y σ : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cInc, hInc⟩ :=
    lineEnumeration_incident_code_with_advice
      A a b x p₀ M hp₀ hM
  let B : ℝ := (M : ℝ) + |a| + 2
  let C : ℝ := |cInc| + 1
  have hMReal : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B, C, hB, hC, ?_⟩
  intro σ m r y htest
  dsimp only
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint := lineParameters (u 0 : ℝ)
    (a * x + b - (u 0 : ℝ) * x)
  let p : PlanePoint := lineParameters a b
  change dist (rationalEuclideanPoint u) q ≤
    B * dyadicRadius r ∧
    (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C
  have hglobal :
      lineEnumerationTest p₀ M
        (pairCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid (linePoint a b x) r))
          (natBits r)) y = true := by
    have hh := (localizedLineTest_bounds p₀ M
      (pairCode (linePointGridCode a b x r) (natBits r))
      (lineParameterMidpointCode a b m) y m
      (by simpa only [lineMidpointTestWord] using htest)).1
    simpa only [linePointGridCode] using hh
  let c : Fin 2 → ℚ :=
    rationalEuclideanVectorDecode 2 (lineParameterMidpointCode a b m)
  have hc : ∀ j : Fin 2,
      |(c j : ℝ) - p j| ≤ dyadicRadius (m + 4) := by
    intro j
    simpa only [c, p] using
      lineParameterMidpoint_coordinate_error a b m j
  have hcode :
      rationalEuclideanVectorCode 2 c =
        lineParameterMidpointCode a b m := by
    simpa only [c] using
      lineParameterMidpointCode_canonical a b m
  have htest' :
      localizedLineTest p₀ M
        (pairCode
          (pairCode (linePointGridCode a b x r) (natBits r))
          (pairCode (rationalEuclideanVectorCode 2 c)
            (natBits m))) y = true := by
    rw [hcode]
    simpa only [lineMidpointTestWord] using htest
  have hbox :
      dist (rationalEuclideanPoint u) p ≤
        (1 / 2 : ℝ) * dyadicRadius m := by
    exact localizedLineTest_parameter_box p₀ M a b m c
      (pairCode (linePointGridCode a b x r) (natBits r))
      y hc htest'
  have hcoord :
      |(u 0 : ℝ) - a| ≤
        (1 / 2 : ℝ) * dyadicRadius m := by
    have hh := euclidean_coordinate_dist_le
      (rationalEuclideanPoint u) p (0 : Fin 2)
    have hreal :
        dist (u 0 : ℝ) a ≤
          dist (rationalEuclideanPoint u) p := by
      simpa only [rationalEuclideanPoint_apply,
        p, lineParameters_zero] using hh
    simpa only [Real.dist_eq] using hreal.trans hbox
  have hrad : dyadicRadius m ≤ (1 : ℝ) := by
    simpa only [dyadicRadius, pow_zero] using
      (dyadicRadius_antitone (Nat.zero_le m))
  have hSlope : |(u 0 : ℝ)| ≤ |a| + 1 := by
    have ht := abs_add_le ((u 0 : ℝ) - a) a
    have heq : ((u 0 : ℝ) - a) + a = (u 0 : ℝ) := by ring
    rw [heq] at ht
    have hdiff : |(u 0 : ℝ) - a| ≤ 1 := by
      linarith only [hcoord, hrad]
    linarith only [ht, hdiff]
  have hgeometry := lineEnumerationTest_near_incident_line
    p₀ M a b x r y hglobal
  have hNear :
      dist q (rationalEuclideanPoint u) ≤
        ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r := by
    simpa only [q, u] using hgeometry
  have hCoeff :
      ((M : ℝ) + |(u 0 : ℝ)| + 1) ≤ B := by
    dsimp only [B]
    linarith only [hSlope]
  have hNear' :
      dist (rationalEuclideanPoint u) q ≤
        B * dyadicRadius r := by
    calc
      dist (rationalEuclideanPoint u) q =
          dist q (rationalEuclideanPoint u) := dist_comm _ _
      _ ≤ ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r := hNear
      _ ≤ B * dyadicRadius r :=
        mul_le_mul_of_nonneg_right hCoeff (dyadicRadius_pos r).le
  have hCost :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ) +
          cInc * Real.logb 2 ((r : ℝ) + 2) + cInc := by
    simpa only [q, u] using hInc σ r y hglobal
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by
        have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hr])
  have hConstant : cInc ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cInc]
  have hScaled := mul_le_mul_of_nonneg_right hConstant hLog
  exact ⟨hNear', by linarith only [hCost, hConstant, hScaled]⟩

end Kolmogorov.PointToSet
