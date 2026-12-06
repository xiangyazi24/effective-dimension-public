/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedEnumerationMidpoint
import EffectiveDimension.Line.LocalizedEnumerationTheorem
import EffectiveDimension.Line.LineSeparation
import EffectiveDimension.Line.LineEnumerationBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Uniform finite-advice information for bounded line abscissas

The bounded-abscissa localization test and its search center
are independent of the particular point on the line.
Stull (2022), Lemma 6, and Lutz–Stull (2020), Lemma 3.2.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- A single rational parameter center and incidence tolerance accept
all nearby rational parameter codes for points on a bounded line segment.
Stull (2022), Lemma 6, bounded midpoint completeness. -/
theorem boundedAbscissa_lineEnumerationTest_complete
    (a b : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ),
      dist (rationalEuclideanPoint p₀) (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (r : ℕ), 3 ≤ r →
        ∀ (i : ℕ),
          dist ((euclideanPresentation 2).ι i)
            (lineParameters a b) < dyadicRadius r →
          lineEnumerationTest p₀ M
            (pairCode (rationalEuclideanVectorCode 2
              (realDyadicGrid (linePoint a b x) r)) (natBits r))
            (natBits (euclideanCanonicalIndex 2 i)) = true := by
  classical
  let p : PlanePoint := lineParameters a b
  let p₀ : Fin 2 → ℚ := realDyadicGrid p (4 + dyadicGridShift 2)
  have hp₀ :
      dist (rationalEuclideanPoint p₀) p < (1 / 8 : ℝ) := by
    have h := Metric.mem_ball.mp (realDyadicGrid_mem_ball p 4)
    have hrad : dyadicRadius 4 = (1 / 16 : ℝ) := by
      norm_num [dyadicRadius]
    change
      dist (rationalEuclideanPoint p₀) p < dyadicRadius 4 at h
    linarith only [h, hrad]
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + 6)
  let M : ℚ := (N : ℚ)
  have hM0 : |a| + 6 ≤ (M : ℝ) := by
    have hcast : ((M : ℚ) : ℝ) = (N : ℝ) := by simp [M]
    rw [hcast]
    exact le_of_lt hN
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  refine ⟨p₀, M, hp₀, hMnonneg, ?_⟩
  intro x hx0 hx1 r hr i hi
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hM : |a| + |x| + 5 ≤ (M : ℝ) := by
    linarith only [hxabs, hM0]
  let u : Fin 2 → ℚ :=
    ((@Encodable.decode (Fin 2 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0)
  let z : Fin 2 → ℚ := realDyadicGrid (linePoint a b x) r
  have hcenter :
      (euclideanPresentation 2).ι i = rationalEuclideanPoint u :=
    euclideanPresentation_center_rationalVector 2 i
  have huDist :
      dist (rationalEuclideanPoint u) p < dyadicRadius r := by
    rw [← hcenter]
    exact hi
  have hradius : dyadicRadius r ≤ (1 / 8 : ℝ) := by
    calc
      dyadicRadius r ≤ dyadicRadius 3 := dyadicRadius_antitone hr
      _ = (1 / 8 : ℝ) := by norm_num [dyadicRadius]
  have hradiusNonneg : 0 ≤ dyadicRadius r := (dyadicRadius_pos r).le
  have huCoord (j : Fin 2) :
      |(u j : ℝ) - p j| ≤ dyadicRadius r := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint u) p j
    have ht := h.trans_lt huDist
    have ht' :
        |(u j : ℝ) - p j| < dyadicRadius r := by
      simpa only [Real.dist_eq, rationalEuclideanPoint_apply] using ht
    exact ht'.le
  have hpCoord (j : Fin 2) :
      |(p₀ j : ℝ) - p j| ≤ (1 / 8 : ℝ) := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint p₀) p j
    have ht := h.trans_lt hp₀
    have ht' :
        |(p₀ j : ℝ) - p j| < (1 / 8 : ℝ) := by
      simpa only [Real.dist_eq, rationalEuclideanPoint_apply] using ht
    exact ht'.le
  have hEnclose (j : Fin 2) :
      |(u j : ℝ) - (p₀ j : ℝ)| ≤ (1 / 2 : ℝ) := by
    have ht := abs_add_le ((u j : ℝ) - p j)
      (p j - (p₀ j : ℝ))
    have hreverse :
        |p j - (p₀ j : ℝ)| ≤ (1 / 8 : ℝ) := by
      simpa only [abs_sub_comm] using hpCoord j
    have heq :
        (u j : ℝ) - (p₀ j : ℝ) =
          ((u j : ℝ) - p j) + (p j - (p₀ j : ℝ)) := by ring
    rw [heq]
    linarith only [ht, hreverse, huCoord j, hradius]
  have hLeft (j : Fin 2) : p₀ j - (1 / 2 : ℚ) ≤ u j := by
    have ht := (abs_le.mp (hEnclose j)).1
    have hreal : ((p₀ j - 1 / 2 : ℚ) : ℝ) ≤ ((u j : ℚ) : ℝ) := by
      push_cast
      linarith only [ht]
    exact Rat.cast_le.mp hreal
  have hRight (j : Fin 2) : u j ≤ p₀ j + (1 / 2 : ℚ) := by
    have ht := (abs_le.mp (hEnclose j)).2
    have hreal : ((u j : ℚ) : ℝ) ≤ ((p₀ j + 1 / 2 : ℚ) : ℝ) := by
      push_cast
      linarith only [ht]
    exact Rat.cast_le.mp hreal
  have hu₀ : |(u 0 : ℝ) - a| ≤ dyadicRadius r := by
    simpa only [p, lineParameters_zero] using huCoord (0 : Fin 2)
  have hu₁ : |(u 1 : ℝ) - b| ≤ dyadicRadius r := by
    simpa only [p, lineParameters_one] using huCoord (1 : Fin 2)
  have hxFloor :
      |(realDyadicFloor x r : ℝ) - x| ≤ dyadicRadius r := by
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error x r
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  have hyFloor :
      |(realDyadicFloor (a * x + b) r : ℝ) -
        (a * x + b)| ≤ dyadicRadius r := by
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (a * x + b) r
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  have hz₀ : |(z 0 : ℝ) - x| ≤ dyadicRadius r := by
    simpa only [z, realDyadicGrid, linePoint_zero] using hxFloor
  have hz₁ :
      |(z 1 : ℝ) - (a * x + b)| ≤ dyadicRadius r := by
    simpa only [z, realDyadicGrid, linePoint_one] using hyFloor
  have huBound : |(u 0 : ℝ)| ≤ |a| + 1 := by
    have ht := abs_add_le ((u 0 : ℝ) - a) a
    have heq : ((u 0 : ℝ) - a) + a = (u 0 : ℝ) := by ring
    rw [heq] at ht
    linarith only [ht, hu₀, hradius]
  have hTerm₀ :
      |(u 0 : ℝ) * ((z 0 : ℝ) - x)| ≤
        (|a| + 1) * dyadicRadius r := by
    rw [abs_mul]
    calc
      |(u 0 : ℝ)| * |(z 0 : ℝ) - x| ≤
        |(u 0 : ℝ)| * dyadicRadius r :=
          mul_le_mul_of_nonneg_left hz₀ (abs_nonneg _)
      _ ≤ (|a| + 1) * dyadicRadius r :=
          mul_le_mul_of_nonneg_right huBound hradiusNonneg
  have hTerm₁ :
      |((u 0 : ℝ) - a) * x| ≤ |x| * dyadicRadius r := by
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_right hu₀ (abs_nonneg x)
    nlinarith only [hmul]
  have hId :
      (u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ) =
        ((u 0 : ℝ) * ((z 0 : ℝ) - x) +
          ((u 0 : ℝ) - a) * x) +
        ((u 1 : ℝ) - b) +
        ((a * x + b) - (z 1 : ℝ)) := by ring
  have hTriangle :
      |(u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ)| ≤
        |(u 0 : ℝ) * ((z 0 : ℝ) - x)| +
          |((u 0 : ℝ) - a) * x| +
          |(u 1 : ℝ) - b| +
          |(a * x + b) - (z 1 : ℝ)| := by
    rw [hId]
    have h₁ := abs_add_le
      ((u 0 : ℝ) * ((z 0 : ℝ) - x))
      (((u 0 : ℝ) - a) * x)
    have h₂ := abs_add_le
      ((u 0 : ℝ) * ((z 0 : ℝ) - x) + ((u 0 : ℝ) - a) * x)
      ((u 1 : ℝ) - b)
    have h₃ := abs_add_le
      (((u 0 : ℝ) * ((z 0 : ℝ) - x) +
        ((u 0 : ℝ) - a) * x) + ((u 1 : ℝ) - b))
      ((a * x + b) - (z 1 : ℝ))
    linarith only [h₁, h₂, h₃]
  have hMscale :
      (|a| + |x| + 3) * dyadicRadius r ≤
        (M : ℝ) * dyadicRadius r := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hM])
      hradiusNonneg
  have hFitReal :
      |(u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ)| ≤
        (M : ℝ) * dyadicRadius r := by
    have hReverse :
        |(a * x + b) - (z 1 : ℝ)| ≤ dyadicRadius r := by
      simpa only [abs_sub_comm] using hz₁
    linarith only [hTriangle, hTerm₀, hTerm₁, hu₁,
      hReverse, hMscale]
  have hFitRat :
      |u 0 * z 0 + u 1 - z 1| ≤
        M * ((2 : ℚ) ^ r)⁻¹ := by
    have hcast :
        ((|u 0 * z 0 + u 1 - z 1| : ℚ) : ℝ) ≤
          ((M * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ) := by
      simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
        dyadicRadius, inv_pow] using hFitReal
    exact_mod_cast hcast
  have hcode :
      natBits (euclideanCanonicalIndex 2 i) =
        rationalEuclideanVectorCode 2 u := by
    simp [u, euclideanCanonicalIndex, rationalEuclideanVectorCode,
      natBits]
  have hTest :
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r))
        (rationalEuclideanVectorCode 2 u) = true := by
    apply (lineEnumerationTest_at_grid p₀ z M r
      (rationalEuclideanVectorCode 2 u)).2
    simpa only [rationalEuclideanVectorDecode_code] using
      (show
        p₀ 0 - 1 / 2 ≤ u 0 ∧
        u 0 ≤ p₀ 0 + 1 / 2 ∧
        p₀ 1 - 1 / 2 ≤ u 1 ∧
        u 1 ≤ p₀ 1 + 1 / 2 ∧
        -(M * ((2 : ℚ) ^ r)⁻¹) ≤ u 0 * z 0 + u 1 - z 1 ∧
        u 0 * z 0 + u 1 - z 1 ≤ M * ((2 : ℚ) ^ r)⁻¹ from
          ⟨hLeft 0, hRight 0, hLeft 1, hRight 1,
            (abs_le.mp hFitRat).1, (abs_le.mp hFitRat).2⟩)
  simpa only [z, hcode] using hTest

/-- The distance of a selected exact incident line from the original
line is bounded uniformly over abscissas in the unit interval.
Stull (2022), Lemma 6, localized incident-line geometry. -/
theorem boundedAbscissa_test_incident_locality
    (a b : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hM : 0 ≤ M) :
    ∃ H : ℕ, ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (m r : ℕ) (c : Fin 2 → ℚ)
      (y : BitString), m + H ≤ r →
      (∀ j : Fin 2,
        |(c j : ℝ) - (lineParameters a b) j| ≤
          dyadicRadius (m + 4)) →
      localizedLineTest p₀ M
        (pairCode
          (pairCode
            (rationalEuclideanVectorCode 2
              (realDyadicGrid (linePoint a b x) r))
            (natBits r))
          (pairCode (rationalEuclideanVectorCode 2 c) (natBits m)))
        y = true →
      let u := rationalEuclideanVectorDecode 2 y
      let q := lineParameters (u 0 : ℝ)
        (a * x + b - (u 0 : ℝ) * x)
      (u 0 : ℝ) * x + (a * x + b - (u 0 : ℝ) * x) =
        a * x + b ∧
      dist q (lineParameters a b) < dyadicRadius m := by
  have hMReal : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let B : ℝ := (M : ℝ) + |a| + 2
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hpositive : (0 : ℝ) < 1 / (4 * B) := by positivity
  obtain ⟨K, hK⟩ := exists_dyadicRadius_lt hpositive
  refine ⟨K + 4, ?_⟩
  intro x _ _ m r c y hmr hc htest
  dsimp only
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint :=
    lineParameters (u 0 : ℝ) (a * x + b - (u 0 : ℝ) * x)
  let p : PlanePoint := lineParameters a b
  have hbound :
      dist (rationalEuclideanPoint u) p ≤
        (1 / 2 : ℝ) * dyadicRadius m :=
    localizedLineTest_parameter_box p₀ M a b m c
      (pairCode
        (rationalEuclideanVectorCode 2
          (realDyadicGrid (linePoint a b x) r))
        (natBits r)) y hc htest
  have hcoord :
      |(u 0 : ℝ) - a| ≤
        (1 / 2 : ℝ) * dyadicRadius m := by
    have ht := euclidean_coordinate_dist_le
      (rationalEuclideanPoint u) p (0 : Fin 2)
    have hreal : dist (u 0 : ℝ) a ≤
        dist (rationalEuclideanPoint u) p := by
      simpa only [rationalEuclideanPoint_apply,
        p, lineParameters_zero] using ht
    simpa only [Real.dist_eq] using hreal.trans hbound
  have hradLe : dyadicRadius m ≤ (1 : ℝ) := by
    simpa only [dyadicRadius, pow_zero] using
      (dyadicRadius_antitone (Nat.zero_le m))
  have hSlope : |(u 0 : ℝ)| ≤ |a| + 1 := by
    have ht := abs_add_le ((u 0 : ℝ) - a) a
    have heq : ((u 0 : ℝ) - a) + a = (u 0 : ℝ) := by ring
    rw [heq] at ht
    linarith only [ht, hcoord, hradLe]
  have hglobal :
      lineEnumerationTest p₀ M
        (pairCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid (linePoint a b x) r))
          (natBits r)) y = true := by
    exact (localizedLineTest_bounds p₀ M
      (pairCode
        (rationalEuclideanVectorCode 2
          (realDyadicGrid (linePoint a b x) r))
        (natBits r))
      (rationalEuclideanVectorCode 2 c) y m htest).1
  have hincidence :=
    lineEnumerationTest_near_incident_line p₀ M a b x r y hglobal
  have hNear :
      dist q (rationalEuclideanPoint u) ≤
        B * dyadicRadius r := by
    change dist q (rationalEuclideanPoint u) ≤
      ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r at hincidence
    have hcoeff :
        (M : ℝ) + |(u 0 : ℝ)| + 1 ≤ B := by
      dsimp [B]
      linarith only [hSlope]
    exact hincidence.trans
      (mul_le_mul_of_nonneg_right hcoeff (dyadicRadius_pos r).le)
  have hrate :
      B * dyadicRadius K < (1 / 4 : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hK hB
    have hcancel : B * (1 / (4 * B)) = (1 / 4 : ℝ) := by
      field_simp [ne_of_gt hB]
    linarith only [hmul, hcancel]
  have hsub : m + K ≤ r := by omega
  have hrad :
      dyadicRadius r ≤ dyadicRadius (m + K) :=
    dyadicRadius_antitone hsub
  have hradprod :
      dyadicRadius (m + K) =
        dyadicRadius m * dyadicRadius K := by
    simp only [dyadicRadius, pow_add]
  have hNearSmall :
      B * dyadicRadius r < (1 / 4 : ℝ) * dyadicRadius m := by
    calc
      B * dyadicRadius r ≤ B * dyadicRadius (m + K) :=
        mul_le_mul_of_nonneg_left hrad hB.le
      _ = dyadicRadius m * (B * dyadicRadius K) := by
        rw [hradprod]
        ring
      _ < dyadicRadius m * (1 / 4 : ℝ) :=
        mul_lt_mul_of_pos_left hrate (dyadicRadius_pos m)
      _ = (1 / 4 : ℝ) * dyadicRadius m := by ring
  have htriangle :=
    dist_triangle q (rationalEuclideanPoint u) p
  have hlocal :
      dist q p < dyadicRadius m := by
    linarith only [htriangle, hNearSmall, hNear, hbound,
      dyadicRadius_pos m]
  change
    (u 0 : ℝ) * x + (a * x + b - (u 0 : ℝ) * x) =
      a * x + b ∧ dist q p < dyadicRadius m
  exact ⟨lineEnumeration_line_incidence a b x (u 0 : ℝ), hlocal⟩

/-- Every nearby rational parameter center passes the localized
midpoint test at a sufficiently fine point-grid precision,
uniformly over bounded abscissas.
Stull (2022), Lemma 6, midpoint completeness. -/
theorem boundedAbscissa_midpoint_test_complete (a b : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ),
      dist (rationalEuclideanPoint p₀)
        (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (m r i : ℕ), m + 4 ≤ r →
        dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius r →
        localizedLineTest p₀ M
          (lineMidpointTestWord
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m) r m)
          (natBits (euclideanCanonicalIndex 2 i)) = true := by
  obtain ⟨p₀, M, hp₀, hM, hcomplete⟩ :=
    boundedAbscissa_lineEnumerationTest_complete a b
  refine ⟨p₀, M, hp₀, hM, ?_⟩
  intro x hx0 hx1 m r i hmr hi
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
    simp [c, lineParameterMidpointCode, localizedLineMidpointCode,
      rationalEuclideanVectorDecode_code]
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
      hcomplete x hx0 hx1 r (by omega) i hi
  have htest :=
    localizedLineTest_accepts_nearby_center a b p₀ c M
      (pairCode X (natBits r)) y m r hmr hy hcenter hglobal
  rw [hcode] at htest
  simpa only [lineMidpointTestWord, X, y] using htest

/-- One rational search center and radius control suffice for all
abscissas in the unit interval, with the point supplied in the
input word rather than hard-coded in the machine.
Stull (2022), Lemma 6, bounded localized search. -/
theorem boundedAbscissa_midpoint_search
    (A : Set ℕ) (a b : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ) (H : ℕ),
      dist (rationalEuclideanPoint p₀)
        (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧ 4 ≤ H ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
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
    boundedAbscissa_midpoint_test_complete a b
  obtain ⟨H₀, hlocal⟩ :=
    boundedAbscissa_test_incident_locality a b p₀ M hM
  let H : ℕ := max 4 H₀
  have hH : 4 ≤ H := le_max_left 4 H₀
  refine ⟨p₀, M, H, hp₀, hM, hH, ?_⟩
  intro x hx0 hx1 σ m r budget hmr hbudget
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
      hcomplete x hx0 hx1 m r i hmr4 hi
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
      simp [c, center, lineParameterMidpointCode,
        localizedLineMidpointCode,
        rationalEuclideanVectorDecode_code]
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
    have hh := hlocal x hx0 hx1 m r c y hmr₀ hc htest'
    dsimp only at hh
    exact hh.2
  obtain ⟨y, hy, htest, hcost, hnear⟩ :=
    localizedLine_search_choice A a b x p₀ M
      σ w r m budget hbudget haccepted hlocalTest
  refine ⟨y, ?_, ?_, hcost, hnear⟩
  · simpa only [w, X, center] using hy
  · simpa only [w, X, center] using htest


private theorem boundedAbscissa_lineIntersection_one_distance (x y : ℝ) :
    dist (euclideanOne x) (euclideanOne y) = dist x y := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

private theorem boundedAbscissa_lineIntersection_dyadic_error (z : ℝ) (r : ℕ) :
    |(realDyadicFloor z r : ℝ) - z| ≤ dyadicRadius r := by
  obtain ⟨hlo, hhi⟩ := realDyadicFloor_error z r
  rw [abs_sub_comm, abs_of_nonneg hlo]
  exact hhi.le

private theorem boundedAbscissa_lineIntersection_rational_perturbation
    (a b u v x ε : ℝ) (p q : Fin 2 → ℚ)
    (hinc : u * x + v = a * x + b)
    (ha : |(p 0 : ℝ) - a| ≤ ε)
    (hb : |(p 1 : ℝ) - b| ≤ ε)
    (hu : |(q 0 : ℝ) - u| ≤ ε)
    (hv : |(q 1 : ℝ) - v| ≤ ε)
    (hgap : 2 * ε < |a - u|) :
    |(lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) - x| ≤
      (2 * ε * (1 + |x|)) / (|a - u| - 2 * ε) := by
  have hden : p 0 ≠ q 0 := by
    intro heq
    have heqR : (p 0 : ℝ) = (q 0 : ℝ) := by
      exact_mod_cast heq
    have hfirst : |a - (p 0 : ℝ)| ≤ ε := by
      simpa only [abs_sub_comm] using ha
    have hlast :
        a - u = (a - (p 0 : ℝ)) + ((q 0 : ℝ) - u) := by
      rw [← heqR]
      ring
    have htriangle :
        |a - u| ≤ |a - (p 0 : ℝ)| + |(q 0 : ℝ) - u| := by
      rw [hlast]
      exact abs_add_le _ _
    linarith only [htriangle, hfirst, hu, hgap]
  have hpert :=
    lineIntersection_perturbation_separated
      a b u v x (p 0 : ℝ) (p 1 : ℝ)
      (q 0 : ℝ) (q 1 : ℝ) ε
      hinc ha hb hu hv hgap
  have hrat :
      (lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) =
        ((q 1 : ℝ) - (p 1 : ℝ)) /
          ((p 0 : ℝ) - (q 0 : ℝ)) := by
    simp [lineIntersectionRational, hden]
  rw [hrat]
  exact hpert

private theorem boundedAbscissa_lineIntersection_grid_perturbation
    (a b u v x : ℝ) (r : ℕ)
    (hinc : u * x + v = a * x + b)
    (hgap : 2 * dyadicRadius r < |a - u|) :
    let p := realDyadicGrid (lineParameters a b) r
    let q := realDyadicGrid (lineParameters u v) r
    |(lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) - x| ≤
      (2 * dyadicRadius r * (1 + |x|)) /
        (|a - u| - 2 * dyadicRadius r) := by
  let p := realDyadicGrid (lineParameters a b) r
  let q := realDyadicGrid (lineParameters u v) r
  have ha : |(p 0 : ℝ) - a| ≤ dyadicRadius r := by
    simpa only [p, realDyadicGrid, lineParameters_zero] using
      boundedAbscissa_lineIntersection_dyadic_error a r
  have hb : |(p 1 : ℝ) - b| ≤ dyadicRadius r := by
    simpa only [p, realDyadicGrid, lineParameters_one] using
      boundedAbscissa_lineIntersection_dyadic_error b r
  have hu : |(q 0 : ℝ) - u| ≤ dyadicRadius r := by
    simpa only [q, realDyadicGrid, lineParameters_zero] using
      boundedAbscissa_lineIntersection_dyadic_error u r
  have hv : |(q 1 : ℝ) - v| ≤ dyadicRadius r := by
    simpa only [q, realDyadicGrid, lineParameters_one] using
      boundedAbscissa_lineIntersection_dyadic_error v r
  exact boundedAbscissa_lineIntersection_rational_perturbation
    a b u v x (dyadicRadius r) p q hinc ha hb hu hv hgap

private theorem boundedAbscissa_lineIntersection_natural_le_two_pow (n : ℕ) :
    n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

private theorem boundedAbscissa_lineIntersection_large_scales (x : ℝ) :
    ∃ H : ℕ, ∀ t : ℕ, H ≤ t →
      8 * Real.sqrt (1 + x ^ 2) * dyadicRadius t ≤ 1 := by
  obtain ⟨H, hH⟩ :=
    exists_nat_gt (8 * Real.sqrt (1 + x ^ 2) + 1)
  have htwo : (H : ℝ) ≤ (2 : ℝ) ^ H := by
    exact_mod_cast boundedAbscissa_lineIntersection_natural_le_two_pow H
  have hpow :
      8 * Real.sqrt (1 + x ^ 2) ≤ (2 : ℝ) ^ H := by
    linarith only [hH, htwo]
  have hp : 0 < (2 : ℝ) ^ H := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow (inv_pos.mpr hp).le
  have hbase :
      8 * Real.sqrt (1 + x ^ 2) * dyadicRadius H ≤ 1 := by
    simpa [dyadicRadius, inv_pow, mul_inv_cancel₀ (ne_of_gt hp)] using hmul
  refine ⟨H, ?_⟩
  intro t ht
  have hradius : dyadicRadius t ≤ dyadicRadius H :=
    dyadicRadius_antitone ht
  have hfactor : 0 ≤ 8 * Real.sqrt (1 + x ^ 2) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hradius hfactor).trans hbase

private theorem boundedAbscissa_lineIntersection_grid_near
    (a b u v x : ℝ) (r k : ℕ)
    (hinc : u * x + v = a * x + b)
    (hneq : (u, v) ≠ (a, b))
    (hdist :
      dyadicRadius (k + 1) ≤
        dist (lineParameters a b) (lineParameters u v))
    (hkr : k ≤ r)
    (hscale :
      8 * Real.sqrt (1 + x ^ 2) * dyadicRadius (r - k) ≤ 1) :
    let p := realDyadicGrid (lineParameters a b) r
    let q := realDyadicGrid (lineParameters u v) r
    dist
      (rationalEuclideanPoint
        (fun _ : Fin 1 =>
          lineIntersectionRational (p 0) (p 1) (q 0) (q 1)))
      (euclideanOne x) ≤
        (8 * (1 + |x|) * Real.sqrt (1 + x ^ 2)) *
          dyadicRadius (r - k) := by
  let p := realDyadicGrid (lineParameters a b) r
  let q := realDyadicGrid (lineParameters u v) r
  let S : ℝ := Real.sqrt (1 + x ^ 2)
  let Δ : ℝ := dist (lineParameters a b) (lineParameters u v)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hrad : 0 < dyadicRadius r := dyadicRadius_pos r
  have ht : 0 < dyadicRadius (r - k) :=
    dyadicRadius_pos (r - k)
  have hk : 0 < dyadicRadius k := dyadicRadius_pos k
  have hradProd :
      dyadicRadius r =
        dyadicRadius k * dyadicRadius (r - k) := by
    have hsum : k + (r - k) = r := by omega
    calc
      dyadicRadius r = dyadicRadius (k + (r - k)) :=
        congrArg dyadicRadius hsum.symm
      _ = dyadicRadius k * dyadicRadius (r - k) := by
        simp only [dyadicRadius, pow_add]
  have hradSucc :
      dyadicRadius (k + 1) = dyadicRadius k / 2 := by
    simp [dyadicRadius, pow_succ, div_eq_mul_inv]
  have hbase :
      4 * dyadicRadius r * S ≤ dyadicRadius (k + 1) := by
    rw [hradProd, hradSucc]
    have hm := mul_le_mul_of_nonneg_right hscale hk.le
    dsimp only [S] at *
    nlinarith only [hm]
  obtain ⟨_, _, hgeom⟩ :=
    line_intersection_geometry a b u v x hinc hneq
  have hdistEq : Δ = |a - u| * S := by
    have hh : |a - u| * S = Δ :=
      (eq_div_iff (ne_of_gt hS)).mp hgeom
    exact hh.symm
  have hgapFour : 4 * dyadicRadius r ≤ |a - u| := by
    have htmp :
        4 * dyadicRadius r * S ≤ Δ :=
      hbase.trans hdist
    rw [hdistEq] at htmp
    have htmp' :
        (4 * dyadicRadius r) * S ≤ |a - u| * S := by
      nlinarith only [htmp]
    exact (mul_le_mul_iff_of_pos_right hS).mp htmp'
  have hgap : 2 * dyadicRadius r < |a - u| := by
    linarith only [hgapFour, hrad]
  have herror :
      |(lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) -
          x| ≤
        (2 * dyadicRadius r * (1 + |x|)) /
          (|a - u| - 2 * dyadicRadius r) :=
    boundedAbscissa_lineIntersection_grid_perturbation a b u v x r hinc hgap
  have hden : 0 < |a - u| - 2 * dyadicRadius r := by
    linarith only [hgap]
  have hhalf :
      |a - u| / 2 ≤ |a - u| - 2 * dyadicRadius r := by
    linarith only [hgapFour]
  have hdeltaK :
      dyadicRadius k / 2 ≤ |a - u| * S := by
    calc
      dyadicRadius k / 2 = dyadicRadius (k + 1) := hradSucc.symm
      _ ≤ Δ := hdist
      _ = |a - u| * S := hdistEq
  have hhalfMul :=
    mul_le_mul_of_nonneg_right hhalf hS.le
  have hdenLower :
      dyadicRadius k ≤
        4 * S * (|a - u| - 2 * dyadicRadius r) := by
    have htwice :
        dyadicRadius k ≤ 2 * (|a - u| * S) := by
      linarith only [hdeltaK]
    have hfour :
        2 * (|a - u| * S) ≤
          4 * S * (|a - u| - 2 * dyadicRadius r) := by
      nlinarith only [hhalfMul]
    exact htwice.trans hfour
  have hfactor :
      0 ≤ 2 * dyadicRadius (r - k) * (1 + |x|) := by
    positivity
  have hm := mul_le_mul_of_nonneg_right hdenLower hfactor
  have hnumer :
      2 * dyadicRadius r * (1 + |x|) ≤
        (8 * (1 + |x|) * S) *
          dyadicRadius (r - k) *
            (|a - u| - 2 * dyadicRadius r) := by
    have hlhs :
        2 * dyadicRadius r * (1 + |x|) =
          dyadicRadius k * (2 * dyadicRadius (r - k) * (1 + |x|)) := by
      rw [hradProd]
      ring
    rw [hlhs]
    linarith only [hm]
  have hdiv :
      (2 * dyadicRadius r * (1 + |x|)) /
          (|a - u| - 2 * dyadicRadius r) ≤
        (8 * (1 + |x|) * S) * dyadicRadius (r - k) :=
    (div_le_iff₀ hden).mpr hnumer
  have hp :
      rationalEuclideanPoint
          (fun _ : Fin 1 =>
            lineIntersectionRational (p 0) (p 1) (q 0) (q 1)) =
        euclideanOne
          (lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) := by
    apply PiLp.ext
    intro j
    fin_cases j
    simp [rationalEuclideanPoint_apply, euclideanOne]
  change
    dist
      (rationalEuclideanPoint
        (fun _ : Fin 1 =>
          lineIntersectionRational (p 0) (p 1) (q 0) (q 1)))
      (euclideanOne x) ≤
      (8 * (1 + |x|) * S) * dyadicRadius (r - k)
  rw [hp, boundedAbscissa_lineIntersection_one_distance, Real.dist_eq]
  exact herror.trans hdiv

private theorem boundedAbscissa_lineIntersection_gridCode_nearby_cost
    (A : Set ℕ) (M : ℝ) :
    ∃ c : ℝ, ∀ (τ : BitString)
      (z : EuclideanSpace ℝ (Fin 1))
      (q : Fin 1 → ℚ) (t : ℕ),
      dist (rationalEuclideanPoint q) z ≤ M * dyadicRadius t →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 1 (realDyadicGrid z t)) τ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode 1 q) τ : ℝ) +
          c * Real.logb 2 ((t : ℝ) + 2) + c := by
  obtain ⟨cNear, hNear⟩ :=
    advisedPrecisionComplexityNat_le_nearby_rationalCode
      1 (by decide) A M
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 1 (by decide) A
  let c : ℝ := |cNear| + |cGrid| + 1
  refine ⟨c, ?_⟩
  intro τ z q t hnear
  have hN := hNear τ z q t hnear
  have hG := (hGrid τ z t).2
  have hlog :
      0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) t
          linarith)
  have hcoeff : cNear + cGrid ≤ c := by
    dsimp [c]
    linarith [le_abs_self cNear, le_abs_self cGrid]
  have hmul :=
    mul_le_mul_of_nonneg_right hcoeff hlog
  linarith only [hN, hG, hcoeff, hmul]

private theorem boundedAbscissa_lineIntersection_code_information
    (A : Set ℕ) (M : ℝ) :
    ∃ c : ℝ, ∀ (σ pCode qCode : BitString)
      (x : ℝ) (t r : ℕ), t ≤ r →
      dist
        (rationalEuclideanPoint
          (fun _ : Fin 1 =>
            lineIntersectionRational
              (rationalEuclideanVectorDecode 2 pCode 0)
              (rationalEuclideanVectorDecode 2 pCode 1)
              (rationalEuclideanVectorDecode 2 qCode 0)
              (rationalEuclideanVectorDecode 2 qCode 1)))
        (euclideanOne x) ≤ M * dyadicRadius t →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 1
          (realDyadicGrid (euclideanOne x) t))
        (pairCode pCode σ) : ℝ) ≤
        (oraclePrefixComplexityNat A qCode (pairCode pCode σ) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cNear, hNear⟩ :=
    boundedAbscissa_lineIntersection_gridCode_nearby_cost A M
  obtain ⟨cMap, hMap⟩ :=
    lineIntersectionCode_conditional_cost A
  let c : ℝ := |cNear| + (cMap : ℝ) + 1
  refine ⟨c, ?_⟩
  intro σ pCode qCode x t r htr hnear
  let z : Fin 1 → ℚ := fun _ =>
    lineIntersectionRational
      (rationalEuclideanVectorDecode 2 pCode 0)
      (rationalEuclideanVectorDecode 2 pCode 1)
      (rationalEuclideanVectorDecode 2 qCode 0)
      (rationalEuclideanVectorDecode 2 qCode 1)
  have hcode :
      rationalEuclideanVectorCode 1 z =
        lineIntersectionCode qCode pCode := rfl
  have hnearZ :
      dist (rationalEuclideanPoint z) (euclideanOne x) ≤
        M * dyadicRadius t := by
    exact hnear
  have hnearCost :=
    hNear (pairCode pCode σ) (euclideanOne x) z t hnearZ
  rw [hcode] at hnearCost
  have hmapNat := hMap qCode pCode σ
  have hmapReal :
      (oraclePrefixComplexityNat A
        (lineIntersectionCode qCode pCode) (pairCode pCode σ) : ℝ) ≤
        (oraclePrefixComplexityNat A qCode (pairCode pCode σ) : ℝ) +
          (cMap : ℝ) := by
    exact_mod_cast hmapNat
  have hlogT :
      0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) t
          linarith)
  have hlogR :
      Real.logb 2 ((t : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hcast : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    linarith
  have hcoeffAbs : |cNear| ≤ c := by
    dsimp [c]
    have hcMap : (0 : ℝ) ≤ (cMap : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hcMap]
  have hconst : cNear + (cMap : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cNear]
  have hmul₁ :=
    mul_le_mul_of_nonneg_right
      (le_abs_self cNear) hlogT
  have hmul₂ :=
    mul_le_mul_of_nonneg_left hlogR (abs_nonneg cNear)
  have hlogRNonneg :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r
          linarith)
  have hmul₃ :=
    mul_le_mul_of_nonneg_right hcoeffAbs hlogRNonneg
  linarith only [hnearCost, hmapReal, hconst,
    hmul₁, hmul₂, hmul₃]


/-- Conditional information for a bounded abscissa at finitely many
output precision levels is uniformly bounded independently of
finite advice, the conditioning parameters, and the abscissa.
Lutz–Stull (2020), Lemma 3.2, bounded small precisions. -/
theorem boundedAbscissa_conditional_small_precision
    (A : Set ℕ) (H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (σ : BitString) (p : PlanePoint) (t r : ℕ),
        t ≤ r → t ≤ H →
        (advisedConditionalPrecisionComplexityNat
          1 2 (by decide) (by decide) A
          (euclideanOne x) p t r σ : ℝ) ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨M, hM, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell A 1 1
  obtain ⟨cCond, hCond⟩ :=
    advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat
      1 2 (by decide) (by decide) A
  obtain ⟨cAdv, hAdv⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 1 A
  let C : ℝ := M * ((H : ℝ) + 2) +
    (cCond : ℝ) + (cAdv : ℝ) + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x hx0 hx1 σ p t r htr htH
  have hxCoord :
      ∀ j : Fin 1, |(euclideanOne x) j| ≤ ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    intro j
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    simpa [euclideanOne, abs_of_nonneg hx0] using hx1
  have hShellT :=
    hShell (euclideanOne x) hxCoord t
  have hTReal : (t : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast htH
  have hScale :
      M * ((t : ℝ) + 2) ≤ M * ((H : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hTReal]) hM.le
  have hPlain :
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne x) (dyadicRadius t) : ℝ) ≤
          M * ((H : ℝ) + 2) := by
    linarith only [hShellT, hScale]
  have hCondReal :
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) A
        (euclideanOne x) p t r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 1 A
        (euclideanOne x) t σ : ℝ) + (cCond : ℝ) := by
    exact_mod_cast hCond σ (euclideanOne x) p t r
  have hAdvReal :
      (advisedPrecisionComplexityNat 1 A
        (euclideanOne x) t σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne x) (dyadicRadius t) : ℝ) +
        (cAdv : ℝ) := by
    exact_mod_cast hAdv σ (euclideanOne x) t
  have hL :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hScaled :
      0 ≤ C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_nonneg hC hL
  have hCost :
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) A
        (euclideanOne x) p t r σ : ℝ) ≤
      M * ((H : ℝ) + 2) + (cCond : ℝ) + (cAdv : ℝ) := by
    linarith only [hPlain, hCondReal, hAdvReal]
  have hConstant :
      M * ((H : ℝ) + 2) + (cCond : ℝ) + (cAdv : ℝ) ≤ C := by
    dsimp only [C]
    linarith
  linarith only [hCost, hConstant, hScaled]

/-- Recovering the intersection abscissa from two nearby line
parameter codes has a uniform logarithmic overhead for every
abscissa in the unit interval.
Lutz–Stull (2020), Lemma 3.2 and Observation A.5. -/
theorem boundedAbscissa_lineIntersection_information
    (A : Set ℕ) (a b : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (σ : BitString) (u v : ℝ) (r k : ℕ),
      u * x + v = a * x + b →
      (u, v) ≠ (a, b) →
      dyadicRadius (k + 1) ≤
        dist (lineParameters a b) (lineParameters u v) →
      k ≤ r →
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) A
        (euclideanOne x) (lineParameters a b) (r - k) r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨H, hH⟩ := boundedAbscissa_lineIntersection_large_scales (1 : ℝ)
  let M : ℝ := 16 * Real.sqrt 2
  have _hM : 0 ≤ M := by
    dsimp [M]
    positivity
  obtain ⟨cDecode, hDecode⟩ :=
    boundedAbscissa_lineIntersection_code_information A M
  obtain ⟨cSmall, hcSmall, hSmall⟩ :=
    boundedAbscissa_conditional_small_precision A H
  obtain ⟨cX, hX⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      1 2 (by decide) (by decide) A
  obtain ⟨cQ, hQ⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) A
  let c : ℝ := |cDecode| + |cSmall| + |cX| + |cQ| + 4
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro x hx0 hx1 σ u v r k hinc hneq hdist hkr
  have hXabs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hXsquared : x ^ 2 ≤ (1 : ℝ) := by
    have h := (sq_le_sq₀ hx0 (by norm_num : (0 : ℝ) ≤ 1)).mpr hx1
    simpa only [one_pow] using h
  have hXsqr :
      Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (2 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith only [hXsquared])
  have hFactor :
      8 * (1 + |x|) * Real.sqrt (1 + x ^ 2) ≤ M := by
    have hMul₁ :
        8 * (1 + |x|) ≤ (16 : ℝ) := by
      linarith only [hXabs]
    have hMul₂ := mul_le_mul_of_nonneg_right
      hMul₁ (Real.sqrt_nonneg (1 + x ^ 2))
    have hMul₃ := mul_le_mul_of_nonneg_left
      hXsqr (by norm_num : (0 : ℝ) ≤ 16)
    dsimp only [M]
    linarith only [hMul₂, hMul₃]
  let pCode := rationalEuclideanVectorCode 2
    (realDyadicGrid (lineParameters a b) r)
  let qCode := rationalEuclideanVectorCode 2
    (realDyadicGrid (lineParameters u v) r)
  let t : ℕ := r - k
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have htr : t ≤ r := Nat.sub_le r k
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r
          linarith)
  by_cases hlarge : H ≤ t
  · have hHone : 8 * Real.sqrt (2 : ℝ) *
        dyadicRadius t ≤ 1 := by
      have h := hH t hlarge
      norm_num at h
      exact h
    have hScaledSqrt := mul_le_mul_of_nonneg_right
      hXsqr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        (dyadicRadius_pos t).le)
    have hscale :
        8 * Real.sqrt (1 + x ^ 2) *
          dyadicRadius t ≤ 1 := by
      nlinarith only [hScaledSqrt, hHone]
    have hnear :
        dist
          (rationalEuclideanPoint
            (fun _ : Fin 1 =>
              lineIntersectionRational
                (rationalEuclideanVectorDecode 2 pCode 0)
                (rationalEuclideanVectorDecode 2 pCode 1)
                (rationalEuclideanVectorDecode 2 qCode 0)
                (rationalEuclideanVectorDecode 2 qCode 1)))
          (euclideanOne x) ≤ M * dyadicRadius t := by
      have hNearGeom :
          dist
            (rationalEuclideanPoint
              (fun _ : Fin 1 =>
                lineIntersectionRational
                  (rationalEuclideanVectorDecode 2 pCode 0)
                  (rationalEuclideanVectorDecode 2 pCode 1)
                  (rationalEuclideanVectorDecode 2 qCode 0)
                  (rationalEuclideanVectorDecode 2 qCode 1)))
            (euclideanOne x) ≤
          (8 * (1 + |x|) * Real.sqrt (1 + x ^ 2)) *
            dyadicRadius t := by
        simpa only [pCode, qCode, t,
          rationalEuclideanVectorDecode_code] using
          boundedAbscissa_lineIntersection_grid_near
            a b u v x r k hinc hneq hdist hkr hscale
      exact hNearGeom.trans
        (mul_le_mul_of_nonneg_right hFactor
          (dyadicRadius_pos t).le)
    have hcostDecode :=
      hDecode σ pCode qCode x t r htr hnear
    have hcostX :=
      (hX σ (euclideanOne x) (lineParameters a b) t r).1
    have hcostQ :=
      (hQ σ (lineParameters u v) (lineParameters a b) r r).2
    have hmax : max t r = r := max_eq_right htr
    rw [hmax] at hcostX
    simp only [max_self] at hcostQ
    have hcombine : cX + cDecode + cQ ≤ c := by
      dsimp [c]
      linarith [le_abs_self cX, le_abs_self cDecode,
        le_abs_self cQ, abs_nonneg cSmall]
    have hcoeff :=
      mul_le_mul_of_nonneg_right hcombine hL
    have hresult :
        (advisedConditionalPrecisionComplexityNat
          1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) t r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) +
          c * L + c := by
      dsimp only [pCode, qCode, L] at hcostX hcostQ hcostDecode
      linarith only [hcostX, hcostDecode, hcostQ, hcombine, hcoeff]
    simpa only [t, L] using hresult
  · have ht : t ≤ H := by omega
    have hsmall :=
      hSmall x hx0 hx1 σ (lineParameters a b) t r htr ht
    have hnonneg :
        0 ≤ (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) :=
      Nat.cast_nonneg _
    have hcombine : cSmall ≤ c := by
      dsimp [c]
      linarith [le_abs_self cSmall, abs_nonneg cDecode,
        abs_nonneg cX, abs_nonneg cQ]
    have hcoeff :=
      mul_le_mul_of_nonneg_right hcombine hL
    have hresult :
        (advisedConditionalPrecisionComplexityNat
          1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) t r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) +
          c * L + c := by
      linarith only [hsmall, hnonneg, hcombine, hcoeff]
    simpa only [t, L] using hresult



private theorem boundedAbscissa_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

private theorem boundedAbscissa_log_mono
    (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hsrReal : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith only [hsrReal]

/-- Finite-advice information in incident alternatives is uniformly
controlled on a bounded abscissa interval.
Lutz–Stull (2020), Lemma 3.2; Stull (2022), Lemma 20. -/
theorem boundedAbscissa_lineAlternative_lower
    (A : Set ℕ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (σ : BitString) (u v : ℝ) (r k : ℕ),
      u * x + v = a * x + b →
      (u, v) ≠ (a, b) →
      dyadicRadius (k + 1) ≤ dist (lineParameters a b) (lineParameters u v) →
      dist (lineParameters a b) (lineParameters u v) ≤ dyadicRadius k →
      k ≤ r →
      (advisedPrecisionComplexityNat 2 A (lineParameters a b) k σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) A
            (euclideanOne x) (lineParameters a b) (r - k) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A (lineParameters u v) r σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let p : PlanePoint := lineParameters a b
  obtain ⟨cUpper, hUpper⟩ :=
    euclideanPointChain_with_advice_upper
      2 2 (by decide) (by decide) A
  obtain ⟨cLower, hLower⟩ :=
    euclideanPointChain_with_advice_lower
      2 2 (by decide) (by decide) A p
  obtain ⟨cSwap, hSwap⟩ :=
    euclideanAppend_with_advice_swap
      2 2 (by decide) (by decide) A
  obtain ⟨cSelf, hSelf⟩ :=
    advisedCoarse_add_conditional_le_precisionComplexity
      2 (by decide) A p
  obtain ⟨cStep, hStep⟩ :=
    linePrecision_step_with_advice A p
  obtain ⟨cIntersection, hcIntersection, hIntersection⟩ :=
    boundedAbscissa_lineIntersection_information A a b
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  obtain ⟨cZero, hZero⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  let dZero : ℝ :=
    (precisionComplexityNat (euclideanPresentation 2) A p
      (dyadicRadius 0) : ℝ) + (cZero : ℝ)
  have hdZero : 0 ≤ dZero := by
    dsimp [dZero]
    positivity
  let C : ℝ := 30 + |cUpper| + |cLower| + |cSwap| +
    |cSelf| + |cStep| + |cIntersection| + (cIgnore : ℝ) + dZero
  have hC : 0 ≤ C := by
    dsimp only [C, dZero]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x hx0 hx1 σ u v r k heq hne hsep hclose hkr
  let q : PlanePoint := lineParameters u v
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let pR : ℝ := (advisedPrecisionComplexityNat 2 A p r σ : ℝ)
  let qR : ℝ := (advisedPrecisionComplexityNat 2 A q r σ : ℝ)
  let pK : ℝ := (advisedPrecisionComplexityNat 2 A p k σ : ℝ)
  let pGivenQ : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A p q r r σ : ℝ)
  let qGivenP : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A q p r r σ : ℝ)
  let xGivenP : ℝ :=
    (advisedConditionalPrecisionComplexityNat
      1 2 (by decide) (by decide) A
      (euclideanOne x) p (r - k) r σ : ℝ)
  have hL : 0 ≤ L := boundedAbscissa_log_nonneg r
  have hUpper' :
      (advisedPrecisionComplexityNat (2 + 2) A
        (euclideanAppend p q) r σ : ℝ) ≤
        qR + pGivenQ + cUpper * L + cUpper := by
    simpa only [qR, pGivenQ, L] using hUpper σ p q r
  have hLower' :
      pR + qGivenP ≤
        (advisedPrecisionComplexityNat (2 + 2) A
          (euclideanAppend q p) r σ : ℝ) +
          cLower * L + cLower := by
    simpa only [pR, qGivenP, L] using hLower σ q r
  have hSwap' :
      (advisedPrecisionComplexityNat (2 + 2) A
        (euclideanAppend q p) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat (2 + 2) A
          (euclideanAppend p q) r σ : ℝ) +
          cSwap * L + cSwap := by
    simpa only [L] using (hSwap σ p q r).2
  have hIntersection' :
      xGivenP ≤ qGivenP + cIntersection * L + cIntersection := by
    simpa only [xGivenP, qGivenP, p, q, L] using
      hIntersection x hx0 hx1 σ u v r k heq hne hsep hkr
  change pK + xGivenP ≤ qR + C * L + C
  by_cases hk0 : k = 0
  · subst k
    have hIgnoreNat :
        advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A p q r r σ ≤
        advisedPrecisionComplexityNat 2 A p r σ + cIgnore :=
      hIgnore σ p q r r
    have hIgnoreReal : pGivenQ ≤ pR + (cIgnore : ℝ) := by
      dsimp only [pGivenQ, pR]
      exact_mod_cast hIgnoreNat
    have hZeroReal : pK ≤ dZero := by
      have hz := hZero σ p 0
      have hz' :
          (advisedPrecisionComplexityNat 2 A p 0 σ : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) A p
              (dyadicRadius 0) : ℝ) + (cZero : ℝ) := by
        exact_mod_cast hz
      simpa only [pK, dZero] using hz'
    have hCoeff :
        cUpper + cLower + cSwap + cIntersection ≤ C := by
      dsimp [C]
      linarith [le_abs_self cUpper, le_abs_self cLower,
        le_abs_self cSwap, abs_nonneg cSelf, abs_nonneg cStep,
        le_abs_self cIntersection, hdZero,
        (Nat.cast_nonneg cIgnore : (0 : ℝ) ≤ (cIgnore : ℝ))]
    have hConst :
        cUpper + cLower + cSwap + cIntersection +
          (cIgnore : ℝ) + dZero ≤ C := by
      dsimp [C]
      linarith [le_abs_self cUpper, le_abs_self cLower,
        le_abs_self cSwap, abs_nonneg cSelf, abs_nonneg cStep,
        le_abs_self cIntersection]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hUpper', hLower', hSwap', hIntersection',
      hIgnoreReal, hZeroReal, hScaled, hConst]
  · have hk : 1 ≤ k := by omega
    have hpred : k - 1 + 1 = k := by omega
    have hprevr : k - 1 ≤ r := by omega
    let pPrev : ℝ :=
      (advisedPrecisionComplexityNat 2 A p (k - 1) σ : ℝ)
    let self : ℝ :=
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A p p r (k - 1) σ : ℝ)
    have hBallNat :=
      lineConditionBallInclusion_with_advice
        A p q σ r k
          (by simpa only [p, q, dist_comm] using hclose)
          hk hkr
    have hBall : pGivenQ ≤ self := by
      dsimp only [pGivenQ, self]
      exact_mod_cast hBallNat
    have hSelf' :
        pPrev + self ≤ pR + cSelf * L + cSelf := by
      simpa only [pPrev, self, pR, L] using hSelf σ r (k - 1) hprevr
    have hStep0 :
        pK ≤ pPrev +
          cStep * Real.logb 2 (((k - 1 : ℕ) : ℝ) + 2) + cStep := by
      have h := hStep σ (k - 1)
      rw [hpred] at h
      simpa only [pK, pPrev] using h
    have hLogStep :
        Real.logb 2 (((k - 1 : ℕ) : ℝ) + 2) ≤ L := by
      simpa only [L] using boundedAbscissa_log_mono (k - 1) r hprevr
    have hStepNonneg :
        0 ≤ Real.logb 2 (((k - 1 : ℕ) : ℝ) + 2) :=
      boundedAbscissa_log_nonneg (k - 1)
    have hStepMul₁ := mul_le_mul_of_nonneg_right
      (le_abs_self cStep) hStepNonneg
    have hStepMul₂ := mul_le_mul_of_nonneg_left
      hLogStep (abs_nonneg cStep)
    have hStep' :
        pK ≤ pPrev + |cStep| * L + |cStep| := by
      linarith only [hStep0, hStepMul₁, hStepMul₂, le_abs_self cStep]
    have hCoeff :
        cUpper + cLower + cSwap + cSelf +
          |cStep| + cIntersection ≤ C := by
      dsimp [C]
      linarith [le_abs_self cUpper, le_abs_self cLower,
        le_abs_self cSwap, le_abs_self cSelf,
        le_abs_self cIntersection, hdZero,
        (Nat.cast_nonneg cIgnore : (0 : ℝ) ≤ (cIgnore : ℝ))]
    have hConst :
        cUpper + cLower + cSwap + cSelf +
          |cStep| + cIntersection ≤ C := hCoeff
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hUpper', hLower', hSwap', hIntersection',
      hBall, hSelf', hStep', hScaled, hConst]



/-!
### Uniform point-grid coding
The map from the rational line-point grid and rational parameters to the
parameter–abscissa triple is computable, with a constant independent
of the abscissa. Stull (2022), Lemma 6.
-/
private def boundedAbscissaTripleGridCode (z : BitString) : BitString :=
  pairCode (decodeSecond z)
    (rationalEuclideanVectorCode 1
      (fun _ : Fin 1 =>
        rationalEuclideanVectorDecode 2 (decodeFirst z) 0))

private theorem boundedAbscissaTripleGridCode_computable :
    Computable boundedAbscissaTripleGridCode := by
  have hdecoded :
      Computable (fun z : BitString =>
        rationalEuclideanVectorDecode 2 (decodeFirst z)) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp
      decodeFirst_computable
    exact h
  have hzero :
      Computable (fun z : BitString =>
        rationalEuclideanVectorDecode 2 (decodeFirst z) 0) := by
    have h := Computable.fin_app.comp hdecoded
      (Computable.const (0 : Fin 2))
    exact h
  have hvector :
      Computable (fun z : BitString =>
        fun _ : Fin 1 =>
          rationalEuclideanVectorDecode 2 (decodeFirst z) 0) := by
    apply computable_rational_coordinates
    intro j
    exact hzero
  have hcode :
      Computable (fun z : BitString =>
        rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalEuclideanVectorDecode 2 (decodeFirst z) 0)) := by
    have h := (rationalEuclideanVectorCode_computable 1).comp hvector
    exact h
  have hargs :
      Computable (fun z : BitString =>
        (decodeSecond z,
          rationalEuclideanVectorCode 1
            (fun _ : Fin 1 =>
              rationalEuclideanVectorDecode 2 (decodeFirst z) 0))) := by
    have h := decodeSecond_computable.pair hcode
    exact h
  have h := pairCode_computable.comp hargs
  exact h

private def boundedAbscissaReassociateCondition (z : BitString) : BitString :=
  let v := decodeFirst z
  let w := decodeSecond z
  pairCode (decodeFirst v)
    (pairCode (pairCode (decodeSecond v) (decodeFirst w))
      (decodeSecond w))

private theorem boundedAbscissaReassociateCondition_computable :
    Computable boundedAbscissaReassociateCondition := by
  have hv : Computable (fun z : BitString => decodeFirst z) :=
    decodeFirst_computable
  have hw : Computable (fun z : BitString => decodeSecond z) :=
    decodeSecond_computable
  have hfirst : Computable (fun z : BitString =>
      decodeFirst (decodeFirst z)) := by
    have h := decodeFirst_computable.comp hv
    exact h
  have hpoint : Computable (fun z : BitString =>
      decodeSecond (decodeFirst z)) := by
    have h := decodeSecond_computable.comp hv
    exact h
  have hr : Computable (fun z : BitString =>
      decodeFirst (decodeSecond z)) := by
    have h := decodeFirst_computable.comp hw
    exact h
  have hbudget : Computable (fun z : BitString =>
      decodeSecond (decodeSecond z)) := by
    have h := decodeSecond_computable.comp hw
    exact h
  have hpointR : Computable (fun z : BitString =>
      pairCode (decodeSecond (decodeFirst z))
        (decodeFirst (decodeSecond z))) := by
    have h := pairCode_computable.comp (hpoint.pair hr)
    exact h
  have hpointRB : Computable (fun z : BitString =>
      pairCode
        (pairCode (decodeSecond (decodeFirst z))
          (decodeFirst (decodeSecond z)))
        (decodeSecond (decodeSecond z))) := by
    have h := pairCode_computable.comp (hpointR.pair hbudget)
    exact h
  have h := pairCode_computable.comp (hfirst.pair hpointRB)
  exact h

private def boundedAbscissaPrecisionPairCode
    (z : BitString × ℕ) : BitString :=
  pairCode (natBits z.2) z.1

private theorem boundedAbscissaPrecisionPairCode_computable :
    Computable boundedAbscissaPrecisionPairCode := by
  have hsnd : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hfst : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hbits :
      Computable (fun z : BitString × ℕ => natBits z.2) := by
    have h := natBits_computable.comp hsnd
    exact h
  have hargs :
      Computable (fun z : BitString × ℕ => (natBits z.2, z.1)) := by
    have h := hbits.pair hfst
    exact h
  have h := pairCode_computable.comp hargs
  exact h

/-! The finite-advice triple chain estimate uses one coding constant
for all abscissas. Lutz–Stull (2020), Lemma 3.1. -/
private theorem boundedAbscissa_triple_pointPrecisionWord
    (A : Set ℕ) (a b : ℝ) :
    ∃ c : ℝ, ∀ (x : ℝ) (σ : BitString) (r budget : ℕ),
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r σ : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (pairCode σ
            (pairCode (linePointPrecisionWord a b x r)
              (natBits budget))) : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 ((budget : ℝ) + 2) + c := by
  obtain ⟨cJoin, hJoin⟩ :=
    advisedEuclideanAppend_gridCode_equiv
      1 2 (by decide) (by decide) A
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cMap, hMap⟩ := oracle_output_map_le A
    boundedAbscissaTripleGridCode
    boundedAbscissaTripleGridCode_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cAssoc, hAssoc⟩ := oracle_condition_map_le A
    boundedAbscissaReassociateCondition
    boundedAbscissaReassociateCondition_computable
  obtain ⟨cPrecision, hPrecision⟩ :=
    oracle_precision_parameter_conditional_cost A
      boundedAbscissaPrecisionPairCode
      boundedAbscissaPrecisionPairCode_computable
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  let c : ℝ := 20 + |cJoin| + 2 * |cGrid| +
    |cChain| + |cPrecision| + |cNat| +
    (cMap : ℝ) + (cRemove : ℝ) + (cAssoc : ℝ)
  refine ⟨c, ?_⟩
  intro x σ r budget
  let P : PlanePoint := linePoint a b x
  let p : PlanePoint := lineParameters a b
  let X : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid P r)
  let E : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid p r)
  let Z : BitString :=
    rationalEuclideanVectorCode 1
      (realDyadicGrid (euclideanOne x) r)
  let k : BitString := pairCode (natBits r) (natBits budget)
  let v : BitString := pairCode σ X
  let ext : BitString := pairCode v k
  let context : BitString := pairCode σ
    (pairCode (linePointPrecisionWord a b x r)
      (natBits budget))
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lb : ℝ := Real.logb 2 ((budget : ℝ) + 2)
  have hL : 0 ≤ L := boundedAbscissa_log_nonneg r
  have hLb : 0 ≤ Lb := boundedAbscissa_log_nonneg budget
  have hgridPoint :
      realDyadicGrid P r =
        Fin.append (realDyadicGrid (euclideanOne x) r)
          (realDyadicGrid (euclideanOne (a * x + b)) r) := by
    change realDyadicGrid
      (euclideanAppend (euclideanOne x)
        (euclideanOne (a * x + b))) r = _
    exact realDyadicGrid_append _ _ r
  have hmapCode :
      boundedAbscissaTripleGridCode (pairCode X E) =
        pairCode E Z := by
    have hZero :
        (realDyadicGrid P r) 0 =
          (realDyadicGrid (euclideanOne x) r) 0 := by
      rw [hgridPoint]
      exact Fin.append_left _ _ (0 : Fin 1)
    have hX :
        rationalEuclideanVectorDecode 2 X = realDyadicGrid P r := by
      simp only [X, rationalEuclideanVectorDecode_code]
    have hvector :
        (fun _ : Fin 1 => rationalEuclideanVectorDecode 2 X 0) =
          realDyadicGrid (euclideanOne x) r := by
      funext j
      fin_cases j
      simpa only [hX, hZero]
    have hcode :
        rationalEuclideanVectorCode 1
          (fun _ : Fin 1 =>
            rationalEuclideanVectorDecode 2 X 0) = Z := by
      simpa only [Z] using
        congrArg (rationalEuclideanVectorCode 1) hvector
    dsimp only [boundedAbscissaTripleGridCode]
    simp only [decodeFirst_pairCode, decodeSecond_pairCode]
    rw [hcode]
  have hAssocCode :
      boundedAbscissaReassociateCondition ext = context := by
    simp only [boundedAbscissaReassociateCondition, ext, v, k,
      decodeFirst_pairCode, decodeSecond_pairCode,
      context, linePointPrecisionWord, X, P]
  have hJoint :
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode E Z) σ : ℝ) +
          cJoin * L + cJoin := by
    simpa only [lineTriplePoint, p, Z, E, L] using
      (hJoin σ (euclideanOne x) p r).1
  have hMapR :
      (oraclePrefixComplexityNat A (pairCode E Z) σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode X E) σ : ℝ) +
          (cMap : ℝ) := by
    have hh := hMap (pairCode X E) σ
    rw [hmapCode] at hh
    exact_mod_cast hh
  have hChainR :
      (oraclePrefixComplexityNat A (pairCode X E) σ : ℝ) ≤
        (oraclePrefixComplexityNat A X σ : ℝ) +
          (oraclePrefixComplexityNat A E v : ℝ) + cChain := by
    simpa only [v] using (hChain σ X E).1
  have hRemoveR :
      (oraclePrefixComplexityNat A E v : ℝ) ≤
        (oraclePrefixComplexityNat A E ext : ℝ) +
          (oracleComplexity A k : ℝ) +
          (cRemove : ℝ) := by
    have hh := hRemove E v k
    simpa only [ext, v, k] using
      (show
        (oraclePrefixComplexityNat A E v : ℝ) ≤
          (oraclePrefixComplexityNat A E (pairCode v k) : ℝ) +
            (oracleComplexity A k : ℝ) + (cRemove : ℝ) by
        exact_mod_cast hh)
  have hAssocR :
      (oraclePrefixComplexityNat A E ext : ℝ) ≤
        (oraclePrefixComplexityNat A E context : ℝ) +
          (cAssoc : ℝ) := by
    have hh := hAssoc E ext
    rw [hAssocCode] at hh
    exact_mod_cast hh
  have hGridPoint :
      (oraclePrefixComplexityNat A X σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A P r σ : ℝ) +
          cGrid * L + cGrid := by
    simpa only [X, L] using (hGrid σ P r).2
  have hGridParam :
      (oraclePrefixComplexityNat A E context : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A p r context : ℝ) +
          cGrid * L + cGrid := by
    simpa only [E, L] using (hGrid context p r).2
  have hPrecisionR :
      (oracleComplexity A k : ℝ) ≤
        (oracleNatComplexity A budget : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + cPrecision := by
    have hh := hPrecision (natBits budget) ([] : BitString) r
    simpa only [boundedAbscissaPrecisionPairCode,
      oracleComplexity, oracleNatComplexity, k] using hh
  have hNatR :
      (oracleNatComplexity A budget : ℝ) ≤
        2 * Real.logb 2 ((budget : ℝ) + 1) + cNat :=
    hNat budget
  have hlogR :
      Real.logb 2 ((r : ℝ) + 1) ≤ L := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith
  have hlogB :
      Real.logb 2 ((budget : ℝ) + 1) ≤ Lb := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith
  have hInfo :
      (oracleComplexity A k : ℝ) ≤
        2 * L + 2 * Lb + cPrecision + cNat := by
    linarith only [hPrecisionR, hNatR, hlogR, hlogB]
  have hCoeff :
      cJoin + 2 * cGrid + 2 ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoin, le_abs_self cGrid,
      abs_nonneg cGrid, abs_nonneg cChain,
      abs_nonneg cPrecision, abs_nonneg cNat,
      (Nat.cast_nonneg cMap : (0 : ℝ) ≤ (cMap : ℝ)),
      (Nat.cast_nonneg cRemove : (0 : ℝ) ≤ (cRemove : ℝ)),
      (Nat.cast_nonneg cAssoc : (0 : ℝ) ≤ (cAssoc : ℝ))]
  have hConst :
      cJoin + 2 * cGrid + (cMap : ℝ) + cChain +
        (cRemove : ℝ) + (cAssoc : ℝ) + cPrecision + cNat ≤ c := by
    dsimp [c]
    linarith [le_abs_self cJoin, le_abs_self cGrid,
      abs_nonneg cGrid, le_abs_self cChain,
      le_abs_self cPrecision, le_abs_self cNat]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 3 A
      (lineTriplePoint a b x) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A P r σ : ℝ) +
      (advisedPrecisionComplexityNat 2 A p r context : ℝ) +
      c * L + 2 * Lb + c
  linarith only [hJoint, hMapR, hChainR,
    hRemoveR, hAssocR, hGridPoint, hGridParam,
    hInfo, hScaled, hConst]

/-! The dyadic parameter midpoint is charged uniformly relative to the
point-grid condition. Stull (2022), Lemma 6. -/
private theorem boundedAbscissa_midpoint_center_cost
    (A : Set ℕ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (σ : BitString) (m r : ℕ), m ≤ r →
      (oraclePrefixComplexityNat A
        (localizedLineMidpointCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid (lineParameters a b) (m + 3))) m)
        (pairCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid (linePoint a b x) r)) σ) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) A
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  obtain ⟨cRefine, hRefine⟩ :=
    oracle_advice_cost_conditional A
      (rationalConditionalRefinementCode 2)
      (rationalConditionalRefinementCode_computable 2)
      (refinementAdviceBound 2)
  obtain ⟨cMiddle, hMiddle⟩ :=
    oracle_precision_parameter_conditional_cost A
      (fun z : BitString × ℕ =>
        localizedLineMidpointCode z.1 z.2)
      localizedLineMidpointCode_computable
  let C : ℝ :=
    |cGrid| + |cRefine| + |cMiddle| + (cIgnore : ℝ) + 10
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x σ m r hmr
  let p : PlanePoint := lineParameters a b
  let P : PlanePoint := linePoint a b x
  let X : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid P r)
  let V : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid p m)
  let W : BitString :=
    rationalEuclideanVectorCode 2 (realDyadicGrid p (m + 3))
  let τ : BitString := pairCode X σ
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith only [hr])
  have hmax : max m r = r := max_eq_right hmr
  have hbase :
      (oraclePrefixComplexityNat A V τ : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A p P m r : ℝ) +
          cGrid * L + cGrid + (cIgnore : ℝ) := by
    have hh := (hGrid σ p P m r).2
    rw [hmax] at hh
    have hforget := hIgnore σ p P m r
    have hforgetReal :
        (advisedConditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A p P m r σ : ℝ) ≤
          (conditionalPrecisionComplexityNat 2 2
            (by decide) (by decide) A p P m r : ℝ) +
            (cIgnore : ℝ) := by
      exact_mod_cast hforget
    change
      (oraclePrefixComplexityNat A V τ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A p P m r σ : ℝ) +
          cGrid * L + cGrid at hh
    linarith only [hh, hforgetReal]
  obtain ⟨d, hd, hcode⟩ := rationalConditionalRefinementCode_exists p m
  have hshift : dyadicGridShift 2 = 3 := by
    norm_num [dyadicGridShift]
  have hcodeW :
      rationalConditionalRefinementCode 2 V m d = W := by
    simpa only [V, W, hshift] using hcode
  have href :
      (oraclePrefixComplexityNat A W τ : ℝ) ≤
        (oraclePrefixComplexityNat A V τ : ℝ) +
          4 * Real.logb 2 ((m : ℝ) + 2) + cRefine := by
    have hh := hRefine V τ m d hd
    rw [hcodeW] at hh
    exact hh
  have hmid :
      (oraclePrefixComplexityNat A
        (localizedLineMidpointCode W m) τ : ℝ) ≤
        (oraclePrefixComplexityNat A W τ : ℝ) +
          2 * Real.logb 2 ((m : ℝ) + 1) + cMiddle :=
    hMiddle W τ m
  have hlog2 :
      Real.logb 2 ((m : ℝ) + 2) ≤ L := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hcast : (m : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hmr
    linarith only [hcast]
  have hlog1 :
      Real.logb 2 ((m : ℝ) + 1) ≤ L := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hcast : (m : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hmr
    linarith only [hcast]
  have hcoeff : cGrid + 6 ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cGrid, abs_nonneg cRefine,
      abs_nonneg cMiddle,
      (Nat.cast_nonneg cIgnore : (0 : ℝ) ≤ (cIgnore : ℝ))]
  have hconst :
      cGrid + (cIgnore : ℝ) + cRefine + cMiddle ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cGrid,
      le_abs_self cRefine, le_abs_self cMiddle]
  have hscaled :=
    mul_le_mul_of_nonneg_right hcoeff hL
  change
    (oraclePrefixComplexityNat A
      (localizedLineMidpointCode W m) τ : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) A p P m r : ℝ) +
        C * L + C
  linarith only [hbase, href, hmid, hlog1, hlog2,
    hconst, hscaled]

/-! The midpoint-conditioned line-triple estimate has one constant
independent of the chosen abscissa. Stull (2022), Lemma 6. -/
private theorem boundedAbscissa_triple_midpoint_conditional
    (A : Set ℕ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ) (σ : BitString) (m r budget : ℕ), m ≤ r →
        (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (lineMidpointBudgetContext σ
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m)
            r m budget) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 ((budget : ℝ) + 2) + C := by
  obtain ⟨cTriple, hTriple⟩ :=
    boundedAbscissa_triple_pointPrecisionWord A a b
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  obtain ⟨cTransfer, hTransferNonneg, hTransfer⟩ :=
    lineMidpoint_condition_information_transfer A
  obtain ⟨cCenter, hCenterNonneg, hCenter⟩ :=
    boundedAbscissa_midpoint_center_cost A a b
  let C : ℝ := |cTriple| + 2 * |cGrid| +
    cTransfer + cCenter + (cIgnore : ℝ) + 5
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x σ m r budget hmr
  let X : BitString := linePointGridCode a b x r
  let E : BitString :=
    rationalEuclideanVectorCode 2
      (realDyadicGrid (lineParameters a b) r)
  let center : BitString := lineParameterMidpointCode a b m
  let base : BitString := linePointBudgetContext σ X r budget
  let enriched : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lbudget : ℝ := Real.logb 2 ((budget : ℝ) + 2)
  have hL : 0 ≤ L := boundedAbscissa_log_nonneg r
  have hWord :
      linePointPrecisionWord a b x r = pairCode X (natBits r) := rfl
  have hTripleBound :
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A
        (linePoint a b x) r σ : ℝ) +
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r base : ℝ) +
      cTriple * L + 2 * Lbudget + cTriple := by
    have h := hTriple x σ r budget
    rw [hWord] at h
    simpa only [base, linePointBudgetContext, L, Lbudget] using h
  have hIgnoreBound :
      (advisedPrecisionComplexityNat 2 A
        (linePoint a b x) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        A (linePoint a b x) (dyadicRadius r) : ℝ) +
      (cIgnore : ℝ) := by
    exact_mod_cast hIgnore σ (linePoint a b x) r
  have hGridBase :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r base : ℝ) ≤
      (oraclePrefixComplexityNat A E base : ℝ) +
        cGrid * L + cGrid := by
    simpa only [E, L] using
      (hGrid base (lineParameters a b) r).1
  have hTransferBound :
      (oraclePrefixComplexityNat A E base : ℝ) ≤
      (oraclePrefixComplexityNat A E enriched : ℝ) +
        (oraclePrefixComplexityNat A center (pairCode X σ) : ℝ) +
        cTransfer * L + cTransfer := by
    simpa only [base, enriched, L] using
      hTransfer σ X center E m r budget hmr
  have hGridEnriched :
      (oraclePrefixComplexityNat A E enriched : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r enriched : ℝ) +
        cGrid * L + cGrid := by
    simpa only [E, L] using
      (hGrid enriched (lineParameters a b) r).2
  have hCenterBound :
      (oraclePrefixComplexityNat A center (pairCode X σ) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) A
        (lineParameters a b) (linePoint a b x) m r : ℝ) +
        cCenter * L + cCenter := by
    simpa only [center, X, lineParameterMidpointCode,
      linePointGridCode, L] using
        hCenter x σ m r hmr
  have hCoeff :
      cTriple + 2 * cGrid + cTransfer + cCenter ≤ C := by
    dsimp [C]
    have hIgnoreNonneg : (0 : ℝ) ≤ (cIgnore : ℝ) :=
      Nat.cast_nonneg _
    linarith only [le_abs_self cTriple, le_abs_self cGrid,
      hIgnoreNonneg, hTransferNonneg, hCenterNonneg,
      abs_nonneg cGrid]
  have hConst :
      cTriple + 2 * cGrid + cTransfer + cCenter +
        (cIgnore : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cTriple, le_abs_self cGrid,
      abs_nonneg cGrid]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 3 A
      (lineTriplePoint a b x) r σ : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      A (linePoint a b x) (dyadicRadius r) : ℝ) +
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) A
      (lineParameters a b) (linePoint a b x) m r : ℝ) +
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r enriched : ℝ) +
    C * L + 2 * Lbudget + C
  linarith only [hTripleBound, hIgnoreBound, hGridBase,
    hTransferBound, hGridEnriched, hCenterBound,
    hScaled, hConst]

/-! A midpoint determines parameter refinements across bounded gaps
with an oracle-uniform logarithmic cost. Stull (2022), Lemma 6. -/
private theorem boundedAbscissa_bounded_gap_refinement
    (A : Set ℕ) (a b : ℝ) (H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ) (σ : BitString) (m r budget : ℕ),
        m ≤ r → r < m + H →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (lineMidpointBudgetContext σ
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m)
            r m budget) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRefine, hRefine⟩ :=
    localizedLine_refinement_from_code A 1
  obtain ⟨cCenter, hCenterNonneg, hCenter⟩ :=
    lineMidpoint_context_center_cost A
  obtain ⟨cCanonical, hCanonicalNonneg, hCanonical⟩ :=
    localizedLine_canonical_code_cost A
  let C : ℝ := |cRefine| + cCenter + cCanonical +
    2 * (H : ℝ) + 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x σ m r budget hmr hgap
  let X : BitString := linePointGridCode a b x r
  let center : BitString := lineParameterMidpointCode a b m
  let condition : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 center
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := boundedAbscissa_log_nonneg r
  have hCenterCost :
      (oraclePrefixComplexityNat A center condition : ℝ) ≤
        cCenter := by
    simpa only [condition, X, center] using
      hCenter σ (linePointGridCode a b x r)
        (lineParameterMidpointCode a b m) r m budget
  have hCanonicalCost :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
      cCenter + cCanonical := by
    have h := hCanonical center condition
    change
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
      (oraclePrefixComplexityNat A center condition : ℝ) +
        cCanonical at h
    linarith only [h, hCenterCost]
  have hNear :
      dist (rationalEuclideanPoint u) (lineParameters a b) ≤
        dyadicRadius m := by
    simpa only [u, center] using
      lineParameterMidpoint_distance a b m
  have hRefineBound :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) +
      2 * ((r : ℝ) - (m : ℝ)) + cRefine * L + cRefine := by
    have h := hRefine condition (lineParameters a b) u r m
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ)
      hmr (by simpa only [one_mul] using hNear) le_rfl
    simpa only [L] using h
  have hgapLe : r ≤ m + H := Nat.le_of_lt hgap
  have hgapReal : ((r : ℝ) - (m : ℝ)) ≤ (H : ℝ) := by
    have hcast : (r : ℝ) ≤ (m : ℝ) + (H : ℝ) := by
      exact_mod_cast hgapLe
    linarith only [hcast]
  have hCoeff : cRefine ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine, hCenterNonneg,
      hCanonicalNonneg, (Nat.cast_nonneg H : (0 : ℝ) ≤ (H : ℝ))]
  have hConst : cRefine + cCenter + cCanonical +
      2 * (H : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r condition : ℝ) ≤ C * L + C
  linarith only [hRefineBound, hCanonicalCost, hgapReal,
    hScaled, hConst]

/-! Annular separation refines a low-cost incident code with constants
independent of the abscissa. Stull (2022), Lemma 6. -/
private theorem boundedAbscissa_selected_code_refinement
    (A : Set ℕ) (a b δ B c : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ) (σ condition y : BitString) (m r : ℕ)
        (η ε D : ℝ), m ≤ r → 0 < ε →
        let u := rationalEuclideanVectorDecode 2 y
        let q := lineParameters (u 0 : ℝ)
          (a * x + b - (u 0 : ℝ) * x)
        dist q (lineParameters a b) < dyadicRadius m →
        dist (rationalEuclideanPoint u) q ≤
          B * dyadicRadius r →
        (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (η + ε) * (r : ℝ) +
            c * Real.logb 2 ((r : ℝ) + 2) + c →
        (∀ v w : ℝ, v * x + w = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters v w) (lineParameters a b) →
          dist (lineParameters v w) (lineParameters a b) <
            dyadicRadius m →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2
              (dist (lineParameters v w)
                (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters v w) r σ : ℝ)) →
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤ D →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) ≤
          D + (4 * ε / δ) * (r : ℝ) +
            ((2 / δ) * c + C) *
              Real.logb 2 ((r : ℝ) + 2) +
            ((2 / δ) * c + C) := by
  obtain ⟨cRefine, hRefine⟩ :=
    localizedLine_refinement_from_code A (B + 1)
  let C : ℝ := |cRefine| + 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro x σ condition y m r η ε D hmr hε
  dsimp only
  intro hwithin hnear hupper hSep hcode
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint := lineParameters (u 0 : ℝ)
    (a * x + b - (u 0 : ℝ) * x)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let E : ℝ := c * L + c
  let V : ℝ := (2 * ε * (r : ℝ) + E) / δ
  let s : ℕ := r - min r (Nat.ceil V)
  have hL : 0 ≤ L := boundedAbscissa_log_nonneg r
  have hloc :=
    localizedLine_complexity_localization A a b x δ B c
      hδ hB hc σ r m η ε y hmr hε
      hwithin hnear hupper hSep
  have hs : s ≤ r := by
    simpa only [s, V, E, L] using hloc.1
  have hnearS :
      dist (rationalEuclideanPoint u) (lineParameters a b) ≤
        (B + 1) * dyadicRadius s := by
    simpa only [s, V, E, L, u] using hloc.2.1
  have hscale :
      2 * ((r : ℝ) - (s : ℝ)) ≤
        (4 * ε / δ) * (r : ℝ) +
          (2 / δ) * E + 2 := by
    simpa only [s, V, E, L] using hloc.2.2
  have hRefineBound :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
        D + 2 * ((r : ℝ) - (s : ℝ)) +
          cRefine * L + cRefine := by
    have h := hRefine condition (lineParameters a b) u r s D
      hs hnearS hcode
    simpa only [L] using h
  have hExpand :
      (2 / δ) * E =
        ((2 / δ) * c) * L + (2 / δ) * c := by
    dsimp only [E]
    ring
  have hCoeff : cRefine ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine]
  have hConst : cRefine + 2 ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cRefine]
  have hSum :
      (2 / δ) * c + cRefine ≤
        (2 / δ) * c + C :=
    add_le_add le_rfl hCoeff
  have hScaled := mul_le_mul_of_nonneg_right hSum hL
  have hConstSum :
      (2 / δ) * c + cRefine + 2 ≤
        (2 / δ) * c + C := by
    linarith only [hConst]
  change
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r condition : ℝ) ≤
      D + (4 * ε / δ) * (r : ℝ) +
        ((2 / δ) * c + C) * L + ((2 / δ) * c + C)
  calc
    (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
        D + 2 * ((r : ℝ) - (s : ℝ)) +
          cRefine * L + cRefine := hRefineBound
    _ ≤ D + ((4 * ε / δ) * (r : ℝ) +
        (2 / δ) * E + 2) + cRefine * L + cRefine := by
          linarith only [hscale]
    _ = D + (4 * ε / δ) * (r : ℝ) +
          ((2 / δ) * c + cRefine) * L +
          ((2 / δ) * c + cRefine + 2) := by
          rw [hExpand]
          ring
    _ ≤ D + (4 * ε / δ) * (r : ℝ) +
          ((2 / δ) * c + C) * L +
          ((2 / δ) * c + C) := by
          linarith only [hScaled, hConstSum]

/-! The rational incidence test bounds nearby exact incident-line costs
uniformly in the abscissa. Stull (2022), Lemma 6. -/
private theorem boundedAbscissa_incident_code_bounds
    (A : Set ℕ) (a b : ℝ)
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hM : 0 ≤ M) :
    ∃ (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (x : ℝ) (σ : BitString) (m r : ℕ) (y : BitString),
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
  have hMReal : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  let B : ℝ := (M : ℝ) + |a| + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨cMetric, hMetric⟩ :=
    advisedPrecisionComplexityNat_le_nearby_rationalCode
      2 (by decide) A B
  obtain ⟨cCanonical, hcCanonical, hCanonical⟩ :=
    localizedLine_canonical_code_cost A
  let C : ℝ := |cMetric| + cCanonical + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨B, C, hB, hC, ?_⟩
  intro x σ m r y htest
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
  have hMetricBound :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) σ : ℝ) +
          cMetric * Real.logb 2 ((r : ℝ) + 2) + cMetric := by
    exact hMetric σ q u r hNear'
  have hCanonicalBound :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ) + cCanonical :=
    hCanonical y σ
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    boundedAbscissa_log_nonneg r
  have hCoeff : cMetric ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cMetric, hcCanonical]
  have hConst : cMetric + cCanonical ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cMetric]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hLog
  exact ⟨hNear', by linarith only
    [hMetricBound, hCanonicalBound, hScaled, hConst]⟩

/-! A single bounded midpoint search controls all abscissas in the
unit interval. Stull (2022), Lemma 6. -/
private theorem boundedAbscissa_long_gap_refinement
    (A : Set ℕ) (a b δ M : ℝ)
    (hδ : 0 < δ) :
    ∃ (H : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (σ : BitString) (r m : ℕ) (η ε : ℝ),
        m + H ≤ r → 0 < ε → 0 ≤ η → η + ε ≤ M →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ : ℝ) ≤
            (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius m →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2
              (dist (lineParameters u v)
                (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ)) →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (lineMidpointBudgetContext σ
            (linePointGridCode a b x r)
            (lineParameterMidpointCode a b m) r m
            (Nat.ceil ((η + ε) * (r : ℝ)))) : ℝ) ≤
          (4 * ε / δ) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨p₀, Mtest, H, -, hMtest, _hH, hsearch⟩ :=
    boundedAbscissa_midpoint_search A a b
  obtain ⟨B, cIncident, hB, hcIncident, hincident⟩ :=
    boundedAbscissa_incident_code_bounds
      A a b p₀ Mtest hMtest
  obtain ⟨cSearch, hsearchCost⟩ :=
    localizedLine_output_midpoint_condition_cost A p₀ Mtest
  obtain ⟨cCanonical, hcCanonical, hcanonical⟩ :=
    localizedLine_canonical_code_cost A
  let c : ℝ := cIncident + 1
  have hc : 0 ≤ c := by
    dsimp only [c]
    linarith only [hcIncident]
  obtain ⟨cRefine, hcRefine, hrefine⟩ :=
    boundedAbscissa_selected_code_refinement
      A a b δ B c hδ hB hc
  let C : ℝ :=
    |cSearch| + cCanonical + ((2 / δ) * c + cRefine) + 1
  have hRatio : 0 ≤ (2 / δ) * c :=
    mul_nonneg (div_nonneg (by norm_num) hδ.le) hc
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cSearch, hcCanonical, hRatio, hcRefine]
  refine ⟨H, C, hC, ?_⟩
  intro x hx0 hx1 σ r m η ε hgap hε hη hrate hcost hsep
  let budget : ℕ := Nat.ceil ((η + ε) * (r : ℝ))
  let X : BitString := linePointGridCode a b x r
  let center : BitString := lineParameterMidpointCode a b m
  let condition : BitString :=
    lineMidpointBudgetContext σ X center r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hmr : m ≤ r := by omega
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    linarith only [hr]
  have hbudgetPair :=
    localizedLine_budget_bound
      A a b σ r η ε M hη hε hrate hcost
  have hbudget :
      advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ ≤ budget := by
    simpa only [budget] using hbudgetPair.1
  obtain ⟨y, hfound, htest, hyCost, hlocal⟩ :=
    hsearch x hx0 hx1 σ m r budget hgap hbudget
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint :=
    lineParameters (u 0 : ℝ) (a * x + b - (u 0 : ℝ) * x)
  have hIncidentPair := hincident x σ m r y htest
  dsimp only at hIncidentPair
  have hNear :
      dist (rationalEuclideanPoint u) q ≤
        B * dyadicRadius r := by
    simpa only [u, q] using hIncidentPair.1
  have hIncidentCost :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ) +
          cIncident * L + cIncident := by
    simpa only [u, q, L] using hIncidentPair.2
  have hLocal :
      dist q (lineParameters a b) < dyadicRadius m := by
    simpa only [q, u] using hlocal
  have hyCostReal :
      (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (budget : ℝ) := by
    exact_mod_cast hyCost
  have hBudgetUpper :
      (budget : ℝ) < (η + ε) * (r : ℝ) + 1 := by
    dsimp only [budget]
    exact Nat.ceil_lt_add_one
      (mul_nonneg (add_nonneg hη hε.le) hr)
  have hUpperQ :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (η + ε) * (r : ℝ) + c * L + c := by
    dsimp only [c]
    nlinarith only [hIncidentCost, hyCostReal, hBudgetUpper, hL]
  have hSearchCode :
      (oraclePrefixComplexityNat A y condition : ℝ) ≤
        cSearch := by
    simpa only [condition, X, center] using
      hsearchCost σ
        (linePointGridCode a b x r)
        (lineParameterMidpointCode a b m)
        r m budget y hfound
  have hCanonicalCode :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
        cSearch + cCanonical := by
    have hh := hcanonical y condition
    change
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) condition : ℝ) ≤
      (oraclePrefixComplexityNat A y condition : ℝ) +
        cCanonical at hh
    linarith only [hh, hSearchCode]
  have hSelectedRaw :=
    hrefine x σ condition y m r η ε
      (cSearch + cCanonical) hmr hε
  dsimp only at hSelectedRaw
  have hSelected :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
        (cSearch + cCanonical) +
          (4 * ε / δ) * (r : ℝ) +
          ((2 / δ) * c + cRefine) * L +
          ((2 / δ) * c + cRefine) := by
    simpa only [u, q, L] using
      (hSelectedRaw hLocal hNear hUpperQ hsep hCanonicalCode)
  have hCoeff : ((2 / δ) * c + cRefine) ≤ C := by
    dsimp only [C]
    linarith only [abs_nonneg cSearch, hcCanonical]
  have hConstant :
      cSearch + cCanonical +
        ((2 / δ) * c + cRefine) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cSearch]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 A
      (lineParameters a b) r condition : ℝ) ≤
      (4 * ε / δ) * (r : ℝ) + C * L + C
  linarith only [hSelected, hScaled, hConstant]

/-- The localized enumeration overhead is independent of all bounded
abscissas, finite advice, and rate parameters.
Stull (2022), Lemma 6, uniform high-dimensional form. -/
theorem boundedAbscissa_localized_enumeration
    (A : Set ℕ) (a b δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∀ (σ : BitString) (r m : ℕ) (η ε : ℝ),
        m ≤ r → 0 < ε → 0 ≤ η → η + ε ≤ M →
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ : ℝ) ≤
            (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤
            dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) <
            dyadicRadius m →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2
              (dist (lineParameters u v)
                (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ)) →
        (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        (4 * ε / δ) * (r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cTriple, hcTriple, htriple⟩ :=
    boundedAbscissa_triple_midpoint_conditional A a b
  obtain ⟨H, cLong, hcLong, hlong⟩ :=
    boundedAbscissa_long_gap_refinement A a b δ M hδ
  obtain ⟨cShort, hcShort, hshort⟩ :=
    boundedAbscissa_bounded_gap_refinement A a b H
  obtain ⟨cBudget, hcBudget, hbudgetLogarithmic⟩ :=
    localizedLine_budget_logarithmic M hM
  let C : ℝ := cTriple + cLong + cShort + cBudget
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hcTriple, hcLong, hcShort, hcBudget]
  refine ⟨C, hC, ?_⟩
  intro x hx0 hx1 σ r m η ε hmr hε hη hrate hcost hsep
  let budget : ℕ := Nat.ceil ((η + ε) * (r : ℝ))
  let condition : BitString :=
    lineMidpointBudgetContext σ
      (linePointGridCode a b x r)
      (lineParameterMidpointCode a b m) r m budget
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lbudget : ℝ := Real.logb 2 ((budget : ℝ) + 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    linarith only [hr]
  have hRateNonneg : 0 ≤ (4 * ε / δ) * (r : ℝ) := by
    apply mul_nonneg
    · exact div_nonneg (mul_nonneg (by norm_num) hε.le) hδ.le
    · exact hr
  have hBudgetUpper :
      (budget : ℝ) + 2 ≤ (M + 2) * ((r : ℝ) + 2) := by
    simpa only [budget] using
      (localizedLine_budget_bound
        A a b σ r η ε M hη hε hrate hcost).2
  have hLogBudget :
      2 * Lbudget ≤ cBudget * L + cBudget := by
    simpa only [Lbudget, L] using
      hbudgetLogarithmic r budget hBudgetUpper
  have hTripleBound :
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A
          (lineParameters a b) (linePoint a b x) m r : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) +
        cTriple * L + 2 * Lbudget + cTriple := by
    simpa only [condition, L, Lbudget] using
      htriple x σ m r budget hmr
  change
    (advisedPrecisionComplexityNat 3 A
      (lineTriplePoint a b x) r σ : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      A (linePoint a b x) (dyadicRadius r) : ℝ) +
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) A
      (lineParameters a b) (linePoint a b x) m r : ℝ) +
    (4 * ε / δ) * (r : ℝ) + C * L + C
  by_cases hgap : m + H ≤ r
  · have hParam :
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) ≤
          (4 * ε / δ) * (r : ℝ) +
            cLong * L + cLong := by
      simpa only [condition, budget, L] using
        hlong x hx0 hx1 σ r m η ε hgap hε hη hrate hcost hsep
    have hCoeff : cTriple + cLong + cBudget ≤ C := by
      dsimp only [C]
      linarith only [hcShort]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hTripleBound, hParam, hLogBudget,
      hCoeff, hScaled]
  · have hShortGap : r < m + H := by omega
    have hParam :
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r condition : ℝ) ≤
          cShort * L + cShort := by
      simpa only [condition, L] using
        hshort x σ m r budget hmr hShortGap
    have hCoeff : cTriple + cShort + cBudget ≤ C := by
      dsimp only [C]
      linarith only [hcLong]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    linarith only [hTripleBound, hParam, hLogBudget,
      hCoeff, hScaled, hRateNonneg]

end Kolmogorov.PointToSet
