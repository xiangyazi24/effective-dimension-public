/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.CoarseRefinement
import EffectiveDimension.Line.AdvisedPointChain
import EffectiveDimension.Line.AdvisedGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Enumeration and localization of finite-advice descriptions of lines

The line coordinates are always (slope, intercept), and the
point coordinates are always (abscissa, ordinate).
See Lutz–Stull (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private noncomputable def lineEnumerationPointWord
    (a b x : ℝ) (r : ℕ) : BitString :=
  pairCode (rationalEuclideanVectorCode 2
    (realDyadicGrid (linePoint a b x) r)) (natBits r)

/-- The rational dyadic grid code of the line point, paired with its
precision as a self-delimiting natural-number description.
Lutz–Stull (2020), Lemma 3.1; Stull (2022), Lemma 6. -/
noncomputable def linePointPrecisionWord
    (a b x : ℝ) (r : ℕ) : BitString :=
  pairCode (rationalEuclideanVectorCode 2
    (realDyadicGrid (linePoint a b x) r)) (natBits r)

/-- The line-point precision word is exactly the dyadic point-grid
code paired with its precision.
Lutz–Stull (2020), Lemma 3.1; Stull (2022), Lemma 6. -/
theorem linePointPrecisionWord_eq (a b x : ℝ) (r : ℕ) :
    linePointPrecisionWord a b x r =
      pairCode (rationalEuclideanVectorCode 2
        (realDyadicGrid (linePoint a b x) r)) (natBits r) := rfl

private theorem lineEnumerationPointWord_eq_linePointPrecisionWord
    (a b x : ℝ) (r : ℕ) :
    lineEnumerationPointWord a b x r =
      linePointPrecisionWord a b x r := rfl

private theorem lineEnumerationLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

/-- The bounded program search at the exact advised parameter
complexity always yields a passing rational line code at every
dyadic precision r ≥ 3. Its selected output has relative
complexity bounded by that budget.
Lutz–Stull (2020), Lemma 3.1, enumeration step. -/
theorem lineEnumeration_search_choice
    (A : Set ℕ) (a b x : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ),
      dist (rationalEuclideanPoint p₀)
        (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧
      ∀ (σ : BitString) (r : ℕ), 3 ≤ r →
        ∃ y : BitString,
          y ∈ budgetedSearchOutput A
            (lineEnumerationTest p₀ M)
            (lineEnumerationTest_computable p₀ M)
            σ (lineEnumerationPointWord a b x r)
            (advisedPrecisionComplexityNat 2 A
              (lineParameters a b) r σ) ∧
          lineEnumerationTest p₀ M
            (lineEnumerationPointWord a b x r) y = true ∧
          oraclePrefixComplexityNat A y σ ≤
            advisedPrecisionComplexityNat 2 A
              (lineParameters a b) r σ := by
  obtain ⟨p₀, M, hp₀, hM, hcomplete⟩ :=
    lineEnumerationTest_complete a b x
  refine ⟨p₀, M, hp₀, hM, ?_⟩
  intro σ r hr
  let w : BitString := lineEnumerationPointWord a b x r
  let budget : ℕ :=
    advisedPrecisionComplexityNat 2 A (lineParameters a b) r σ
  have haccepted (i : ℕ)
      (hi : dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius r) :
      lineEnumerationTest p₀ M w
        (natBits (euclideanCanonicalIndex 2 i)) = true := by
    simpa only [w, lineEnumerationPointWord] using
      hcomplete r hr i hi
  have hdom :=
    lineEnumeration_search_of_accepted_centers
      A p₀ M a b σ w r budget le_rfl haccepted
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  have hsound :=
    lineEnumeration_search_sound A p₀ M σ w budget y hy
  exact ⟨y, hy, hsound.1, hsound.2⟩

/-- Accepted rational slope/intercept enclosures provide a
uniform bound on the magnitude of the selected slope.
Lutz–Stull (2020), Lemma 3.1, enclosure step. -/
private theorem lineEnumeration_selected_slope_bound
    (p₀ z : Fin 2 → ℚ) (M : ℚ) (a b : ℝ)
    (r : ℕ) (y : BitString)
    (hp₀ : dist (rationalEuclideanPoint p₀)
      (lineParameters a b) < (1 / 8 : ℝ))
    (htest :
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r))
        y = true) :
    |(rationalEuclideanVectorDecode 2 y 0 : ℝ)| ≤ |a| + 1 := by
  let u := rationalEuclideanVectorDecode 2 y
  have hq : |u 0 - p₀ 0| ≤ (1 / 2 : ℚ) :=
    (lineEnumerationTest_enclosure p₀ z M r y htest).1
  have hreal : |(u 0 : ℝ) - (p₀ 0 : ℝ)| ≤ (1 / 2 : ℝ) := by
    have hcast :
        ((|u 0 - p₀ 0| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using hcast
  have hp : |(p₀ 0 : ℝ) - a| < (1 / 8 : ℝ) := by
    have hh := euclidean_coordinate_dist_le
      (rationalEuclideanPoint p₀) (lineParameters a b) (0 : Fin 2)
    have ht := hh.trans_lt hp₀
    simpa only [Real.dist_eq, rationalEuclideanPoint_apply,
      lineParameters_zero] using ht
  have hsum := abs_add_le
    ((u 0 : ℝ) - (p₀ 0 : ℝ)) ((p₀ 0 : ℝ) - a)
  have heq :
      (u 0 : ℝ) - a =
        ((u 0 : ℝ) - (p₀ 0 : ℝ)) + ((p₀ 0 : ℝ) - a) := by ring
  rw [← heq] at hsum
  have hdiff : |(u 0 : ℝ) - a| ≤ 1 := by
    linarith only [hsum, hreal, hp]
  have habs := abs_add_le ((u 0 : ℝ) - a) a
  have ha : ((u 0 : ℝ) - a) + a = (u 0 : ℝ) := by ring
  rw [ha] at habs
  change |(u 0 : ℝ)| ≤ |a| + 1
  linarith only [habs, hdiff]

/-- A rational incidence-test output describes the exact line
through the prescribed point with the output's conditional
complexity plus one uniform logarithmic overhead.
Lutz–Stull (2020), Lemma 3.1, coding step. -/
theorem lineEnumeration_incident_code_with_advice
    (A : Set ℕ) (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀)
      (lineParameters a b) < (1 / 8 : ℝ))
    (hM : 0 ≤ M) :
    ∃ c : ℝ, ∀ (σ : BitString) (r : ℕ) (y : BitString),
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2
          (realDyadicGrid (linePoint a b x) r)) (natBits r)) y = true →
      (advisedPrecisionComplexityNat 2 A
        (lineParameters
          (rationalEuclideanVectorDecode 2 y 0 : ℝ)
          (a * x + b - (rationalEuclideanVectorDecode 2 y 0 : ℝ) * x))
        r σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) + c := by
  have hMReal : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let B : ℝ := (M : ℝ) + |a| + 2
  have _hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨cMetric, hMetric⟩ :=
    advisedPrecisionComplexityNat_le_nearby_rationalCode
      2 (by decide) A B
  let F : BitString → BitString := fun s =>
    rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 s)
  have hF : Computable F := by
    have h := (rationalEuclideanVectorCode_computable 2).comp
      (rationalEuclideanVectorDecode_computable 2)
    exact h
  obtain ⟨cCanonical, hCanonical⟩ :=
    oracle_output_map_le A F hF
  let c : ℝ := |cMetric| + (cCanonical : ℝ) + 2
  refine ⟨c, ?_⟩
  intro σ r y htest
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint :=
    lineParameters (u 0 : ℝ) (a * x + b - (u 0 : ℝ) * x)
  have hSlope : |(u 0 : ℝ)| ≤ |a| + 1 :=
    lineEnumeration_selected_slope_bound p₀
      (realDyadicGrid (linePoint a b x) r) M a b r y hp₀ htest
  have hNear :
      dist (rationalEuclideanPoint u) q ≤
        B * dyadicRadius r := by
    have hh := lineEnumerationTest_near_incident_line
      p₀ M a b x r y htest
    change
      dist q (rationalEuclideanPoint u) ≤
        ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r at hh
    have hCoeff :
        (M : ℝ) + |(u 0 : ℝ)| + 1 ≤ B := by
      dsimp [B]
      linarith only [hSlope]
    have hmul :=
      mul_le_mul_of_nonneg_right hCoeff (dyadicRadius_pos r).le
    calc
      dist (rationalEuclideanPoint u) q =
          dist q (rationalEuclideanPoint u) := dist_comm _ _
      _ ≤ ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r := hh
      _ ≤ B * dyadicRadius r := hmul
  have hMetric' :
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode 2 u) σ : ℝ) +
          cMetric * Real.logb 2 ((r : ℝ) + 2) + cMetric :=
    hMetric σ q u r hNear
  have hCanonicalNat :
      oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) σ ≤
          oraclePrefixComplexityNat A y σ + cCanonical := by
    have hh := hCanonical y σ
    change
      oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) σ ≤
      oraclePrefixComplexityNat A y σ + cCanonical at hh
    exact hh
  have hCanonicalReal :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 u) σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ) +
        (cCanonical : ℝ) := by exact_mod_cast hCanonicalNat
  have hCoeff : cMetric ≤ c := by
    dsimp [c]
    linarith [le_abs_self cMetric,
      (Nat.cast_nonneg cCanonical : (0 : ℝ) ≤ (cCanonical : ℝ))]
  have hConst : cMetric + (cCanonical : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cMetric]
  have hScaled := mul_le_mul_of_nonneg_right
    hCoeff (lineEnumerationLog_nonneg r)
  change
    (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) + c
  linarith only [hMetric', hCanonicalReal, hScaled, hConst]

/-- At all sufficiently fine scales an accepted rational
line determines an incident line inside the unit parameter ball.
Lutz–Stull (2020), Lemma 3.1, geometric step. -/
theorem lineEnumeration_incident_enclosed
    (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀)
      (lineParameters a b) < (1 / 8 : ℝ))
    (hM : 0 ≤ M) :
    ∃ R₀ : ℕ, ∀ (r : ℕ), R₀ ≤ r →
      ∀ (y : BitString),
        lineEnumerationTest p₀ M
          (pairCode (rationalEuclideanVectorCode 2
            (realDyadicGrid (linePoint a b x) r)) (natBits r)) y = true →
      dist
        (lineParameters
          (rationalEuclideanVectorDecode 2 y 0 : ℝ)
          (a * x + b - (rationalEuclideanVectorDecode 2 y 0 : ℝ) * x))
        (lineParameters a b) < 1 := by
  have hMReal : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let B : ℝ := (M : ℝ) + |a| + 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hRadPos : (0 : ℝ) < 1 / (16 * B) := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_dyadicRadius_lt hRadPos
  refine ⟨R₀, ?_⟩
  intro r hr y htest
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint :=
    lineParameters (u 0 : ℝ) (a * x + b - (u 0 : ℝ) * x)
  let p : PlanePoint := lineParameters a b
  have hcoord :=
    lineEnumerationTest_enclosure p₀
      (realDyadicGrid (linePoint a b x) r) M r y htest
  have hu₀ :
      |(u 0 : ℝ) - (p₀ 0 : ℝ)| ≤ (1 / 2 : ℝ) := by
    have hrat : |u 0 - p₀ 0| ≤ (1 / 2 : ℚ) := hcoord.1
    have hcast :
        ((|u 0 - p₀ 0| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hrat
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using hcast
  have hu₁ :
      |(u 1 : ℝ) - (p₀ 1 : ℝ)| ≤ (1 / 2 : ℝ) := by
    have hrat : |u 1 - p₀ 1| ≤ (1 / 2 : ℚ) := hcoord.2
    have hcast :
        ((|u 1 - p₀ 1| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hrat
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using hcast
  have hsq₀ :
      ((u 0 : ℝ) - (p₀ 0 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hu₀
    simpa only [sq_abs] using hh
  have hsq₁ :
      ((u 1 : ℝ) - (p₀ 1 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hu₁
    simpa only [sq_abs] using hh
  have hsq :
      dist (rationalEuclideanPoint u) (rationalEuclideanPoint p₀) ^ 2 =
        ((u 0 : ℝ) - (p₀ 0 : ℝ)) ^ 2 +
        ((u 1 : ℝ) - (p₀ 1 : ℝ)) ^ 2 := by
    simpa only [lineEnumeration_rational_parameters] using
      lineParameters_dist_sq
        (u 0 : ℝ) (u 1 : ℝ)
        (p₀ 0 : ℝ) (p₀ 1 : ℝ)
  have hclose₀ :
      dist (rationalEuclideanPoint u)
        (rationalEuclideanPoint p₀) ≤ (3 / 4 : ℝ) := by
    have hnonneg :
        0 ≤ dist (rationalEuclideanPoint u)
          (rationalEuclideanPoint p₀) := dist_nonneg
    nlinarith only [hsq, hsq₀, hsq₁, hnonneg]
  have hSelected :
      dist (rationalEuclideanPoint u) p < (7 / 8 : ℝ) := by
    have htriangle :=
      dist_triangle (rationalEuclideanPoint u)
        (rationalEuclideanPoint p₀) p
    linarith only [htriangle, hclose₀, hp₀]
  have hSlope : |(u 0 : ℝ)| ≤ |a| + 1 :=
    lineEnumeration_selected_slope_bound p₀
      (realDyadicGrid (linePoint a b x) r) M a b r y hp₀ htest
  have hNear :
      dist q (rationalEuclideanPoint u) ≤ B * dyadicRadius r := by
    have hh := lineEnumerationTest_near_incident_line
      p₀ M a b x r y htest
    change
      dist q (rationalEuclideanPoint u) ≤
        ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r at hh
    have hCoeff :
        (M : ℝ) + |(u 0 : ℝ)| + 1 ≤ B := by
      dsimp [B]
      linarith only [hSlope]
    have hm := mul_le_mul_of_nonneg_right hCoeff (dyadicRadius_pos r).le
    exact hh.trans hm
  have hRadLe : dyadicRadius r ≤ dyadicRadius R₀ :=
    dyadicRadius_antitone hr
  have hRadMult : B * dyadicRadius r ≤ B * dyadicRadius R₀ :=
    mul_le_mul_of_nonneg_left hRadLe hB.le
  have hRadStrict :
      B * dyadicRadius R₀ < B * (1 / (16 * B)) :=
    mul_lt_mul_of_pos_left hR₀ hB
  have hRadEq : B * (1 / (16 * B)) = (1 / 16 : ℝ) := by
    field_simp [ne_of_gt hB]
  have hRadBound :
      B * dyadicRadius r < (1 / 16 : ℝ) := by
    linarith only [hRadMult, hRadStrict, hRadEq]
  have hTotal := dist_triangle q (rationalEuclideanPoint u) p
  change dist q p < 1
  linarith only [hTotal, hNear, hSelected, hRadBound]

/-- The selected rational code simultaneously determines
an exact incident line in the unit parameter ball and supplies
a uniform logarithmic upper bound on its advised precision
complexity. The dyadic threshold is independent of the selected
code and advice. Lutz–Stull (2020), Lemma 3.1, incidence step. -/
theorem lineEnumeration_incident_choice
    (A : Set ℕ) (a b x : ℝ)
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀)
      (lineParameters a b) < (1 / 8 : ℝ))
    (hM : 0 ≤ M) :
    ∃ c : ℝ, ∃ R₀ : ℕ, ∀ (σ : BitString) (r : ℕ)
      (y : BitString), R₀ ≤ r →
      lineEnumerationTest p₀ M (lineEnumerationPointWord a b x r) y = true →
      let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
      let q := lineParameters (u 0 : ℝ)
        (a * x + b - (u 0 : ℝ) * x)
      (u 0 : ℝ) * x + (a * x + b - (u 0 : ℝ) * x) =
        a * x + b ∧
      dist q (lineParameters a b) < 1 ∧
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ :=
    lineEnumeration_incident_code_with_advice A a b x p₀ M hp₀ hM
  obtain ⟨R₀, hR₀⟩ :=
    lineEnumeration_incident_enclosed a b x p₀ M hp₀ hM
  refine ⟨c, R₀, ?_⟩
  intro σ r y hR htest
  dsimp only
  refine ⟨lineEnumeration_line_incidence a b x
    ((rationalEuclideanVectorDecode 2 y) 0 : ℝ), ?_, ?_⟩
  · exact hR₀ r hR y (by
      simpa only [lineEnumerationPointWord] using htest)
  · exact hc σ r y (by
      simpa only [lineEnumerationPointWord] using htest)



private theorem lineEnumeration_dyadicScale
    (r : ℕ) (V d : ℝ)
    (hd : 0 < d) (hdOne : d < 1)
    (hbound : (r : ℝ) + Real.logb 2 d ≤ V) :
    let s := r - min r (Nat.ceil V)
    d ≤ dyadicRadius s := by
  let k := min r (Nat.ceil V)
  let s := r - k
  change d ≤ dyadicRadius s
  by_cases hlarge : r ≤ Nat.ceil V
  · have hk : k = r := min_eq_left hlarge
    have hs : s = 0 := by dsimp [s]; rw [hk]; omega
    rw [hs]
    have hrad : dyadicRadius 0 = (1 : ℝ) := by
      norm_num [dyadicRadius]
    linarith only [hdOne, hrad]
  · have hsmall : Nat.ceil V ≤ r := by omega
    have hk : k = Nat.ceil V := min_eq_right hsmall
    have hsr : s + k = r := by
      dsimp [s]
      omega
    have hcast : (s : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast hsr
    have hceil : V ≤ (k : ℝ) := by
      rw [hk]
      exact Nat.le_ceil V
    have hlog : Real.logb 2 d ≤ -(s : ℝ) := by
      linarith only [hbound, hceil, hcast]
    have hradlog :
        Real.logb 2 (dyadicRadius s) = -(s : ℝ) := by
      have h := neg_logb_dyadicRadius s
      linarith only [h]
    apply (Real.logb_le_logb
      (by norm_num : (1 : ℝ) < 2) hd (dyadicRadius_pos s)).mp
    linarith only [hlog, hradlog]

/-- A logarithmic complexity squeeze localizes the rational
enumerator's output to a coarse dyadic ball. The loss in scale
is bounded by the information-ratio term, uniformly in the
selected output and advice. Lutz–Stull (2020), Lemma 3.1,
localization step. -/
theorem lineEnumeration_localization
    (A : Set ℕ) (a b x δ : ℝ) (hδ : 0 < δ)
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀)
      (lineParameters a b) < (1 / 8 : ℝ))
    (hM : 0 ≤ M) (c : ℝ) (hc : 0 ≤ c) :
    ∀ (ε η : ℝ), 0 < ε → ∀ (σ : BitString)
      (r : ℕ) (y : BitString),
      lineEnumerationTest p₀ M (lineEnumerationPointWord a b x r) y = true →
      let u := rationalEuclideanVectorDecode 2 y
      let q := lineParameters (u 0 : ℝ)
        (a * x + b - (u 0 : ℝ) * x)
      dist q (lineParameters a b) < 1 →
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (η + ε) * (r : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c →
      (∀ v w : ℝ, v * x + w = a * x + b →
        0 < dist (lineParameters v w) (lineParameters a b) →
        dist (lineParameters v w) (lineParameters a b) < 1 →
        dyadicRadius r ≤ dist (lineParameters v w) (lineParameters a b) →
        (η - ε) * (r : ℝ) +
          δ * ((r : ℝ) +
            Real.logb 2 (dist (lineParameters v w)
              (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters v w) r σ : ℝ)) →
      let E := c * Real.logb 2 ((r : ℝ) + 2) + c
      let V := (2 * ε * (r : ℝ) + E) / δ
      let s := r - min r (Nat.ceil V)
      s ≤ r ∧
        dist (rationalEuclideanPoint u) (lineParameters a b) ≤
          ((M : ℝ) + |a| + 3) * dyadicRadius s ∧
        2 * ((r : ℝ) - (s : ℝ)) ≤
          (4 * ε / δ) * (r : ℝ) + (2 / δ) * E + 2 := by
  intro ε η hε σ r y htest
  dsimp only
  intro hOne hUpper hSep
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint := lineParameters (u 0 : ℝ)
    (a * x + b - (u 0 : ℝ) * x)
  let p : PlanePoint := lineParameters a b
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let E : ℝ := c * L + c
  let V : ℝ := (2 * ε * (r : ℝ) + E) / δ
  let k : ℕ := min r (Nat.ceil V)
  let s : ℕ := r - k
  change s ≤ r ∧
    dist (rationalEuclideanPoint u) p ≤
      ((M : ℝ) + |a| + 3) * dyadicRadius s ∧
    2 * ((r : ℝ) - (s : ℝ)) ≤
      (4 * ε / δ) * (r : ℝ) + (2 / δ) * E + 2
  have hL : 0 ≤ L := lineEnumerationLog_nonneg r
  have hE : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg (mul_nonneg hc hL) hc
  have hεR : 0 ≤ ε * (r : ℝ) :=
    mul_nonneg hε.le (Nat.cast_nonneg r)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact div_nonneg (by linarith only [hεR, hE]) hδ.le
  have hs : s ≤ r := Nat.sub_le r k
  have hradius : dyadicRadius r ≤ dyadicRadius s :=
    dyadicRadius_antitone hs
  have hSlope : |(u 0 : ℝ)| ≤ |a| + 1 :=
    lineEnumeration_selected_slope_bound p₀
      (realDyadicGrid (linePoint a b x) r) M a b r y hp₀
      (by simpa only [lineEnumerationPointWord] using htest)
  have hNear :
      dist (rationalEuclideanPoint u) q ≤
        ((M : ℝ) + |a| + 2) * dyadicRadius r := by
    have hh := lineEnumerationTest_near_incident_line p₀ M a b x r y
      (by simpa only [lineEnumerationPointWord] using htest)
    change dist q (rationalEuclideanPoint u) ≤
      ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r at hh
    have hcoeff :
        (M : ℝ) + |(u 0 : ℝ)| + 1 ≤
          (M : ℝ) + |a| + 2 := by
      linarith only [hSlope]
    have hscaled :=
      mul_le_mul_of_nonneg_right hcoeff (dyadicRadius_pos r).le
    calc
      dist (rationalEuclideanPoint u) q =
          dist q (rationalEuclideanPoint u) := dist_comm _ _
      _ ≤ ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r := hh
      _ ≤ ((M : ℝ) + |a| + 2) * dyadicRadius r := hscaled
  have hdistance : dist q p ≤ dyadicRadius s := by
    by_cases hclose : dist q p < dyadicRadius r
    · exact hclose.le.trans hradius
    · have haway : dyadicRadius r ≤ dist q p := le_of_not_gt hclose
      have hd : 0 < dist q p :=
        (dyadicRadius_pos r).trans_le haway
      have hseparation :
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2 (dist q p)) ≤
          (advisedPrecisionComplexityNat 2 A q r σ : ℝ) := by
        exact hSep (u 0 : ℝ)
          (a * x + b - (u 0 : ℝ) * x)
          (lineEnumeration_line_incidence a b x (u 0 : ℝ))
          (by simpa only [p, q] using hd)
          (by simpa only [p, q] using hOne)
          (by simpa only [p, q] using haway)
      have hupperQ :
          (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
            (η + ε) * (r : ℝ) + E := by
        show (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (η + ε) * (r : ℝ) + (c * Real.logb 2 ((r : ℝ) + 2) + c)
        rw [← add_assoc]
        exact hUpper
      have hlog :=
        lineEnumeration_complexity_squeeze
          η ε δ E
          (advisedPrecisionComplexityNat 2 A q r σ : ℝ)
          (dist q p) r hupperQ hseparation
      have hupperV :
          (r : ℝ) + Real.logb 2 (dist q p) ≤ V := by
        apply (le_div_iff₀ hδ).2
        change ((r : ℝ) + Real.logb 2 (dist q p)) * δ ≤
          2 * ε * (r : ℝ) + E
        nlinarith only [hlog]
      exact lineEnumeration_dyadicScale r V (dist q p)
        hd (by simpa only [p, q] using hOne) hupperV
  have hM : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMplus : 0 ≤ (M : ℝ) + |a| + 2 := by positivity
  have hNearCoarse :
      ((M : ℝ) + |a| + 2) * dyadicRadius r ≤
      ((M : ℝ) + |a| + 2) * dyadicRadius s :=
    mul_le_mul_of_nonneg_left hradius hMplus
  have hgeometric :
      dist (rationalEuclideanPoint u) p ≤
        ((M : ℝ) + |a| + 3) * dyadicRadius s := by
    have ht := dist_triangle (rationalEuclideanPoint u) q p
    have hsB := dyadicRadius_pos s
    nlinarith only [ht, hNear, hdistance, hNearCoarse, hsB]
  have hMin : k ≤ Nat.ceil V := min_le_right r (Nat.ceil V)
  have hMinReal : (k : ℝ) ≤ (Nat.ceil V : ℝ) := by
    exact_mod_cast hMin
  have hCeil : (Nat.ceil V : ℝ) ≤ V + 1 :=
    (Nat.ceil_lt_add_one hV).le
  have hsK : s + k = r := by
    dsimp [s]
    omega
  have hDiff : ((r : ℝ) - (s : ℝ)) = (k : ℝ) := by
    have hc : (s : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast hsK
    linarith only [hc]
  have hRatio :
      2 * V = (4 * ε / δ) * (r : ℝ) + (2 / δ) * E := by
    dsimp [V]
    field_simp [ne_of_gt hδ]
    ring
  refine ⟨hs, hgeometric, ?_⟩
  linarith only [hMinReal, hCeil, hDiff, hRatio]


private noncomputable def lineEnumeration_search_from_condition
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (sa : BitString × BitString) : Part BitString :=
  let condition := sa.2
  budgetedSearchOutput A
    (lineEnumerationTest p₀ M)
    (lineEnumerationTest_computable p₀ M)
    (decodeFirst condition)
    (decodeFirst (decodeSecond condition))
    (decodeBits (decodeSecond (decodeSecond condition)))

private theorem lineEnumeration_search_from_condition_partrec
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) :
    PartrecIn {charOracle A}
      (lineEnumeration_search_from_condition A p₀ M) := by
  let T := lineEnumerationTest p₀ M
  let hT := lineEnumerationTest_computable p₀ M
  have hsnd : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hcond : Computable (fun sa : BitString × BitString =>
      decodeFirst sa.2) := by
    have h := decodeFirst_computable.comp hsnd
    exact h
  have htail : Computable (fun sa : BitString × BitString =>
      decodeSecond sa.2) := by
    have h := decodeSecond_computable.comp hsnd
    exact h
  have hword : Computable (fun sa : BitString × BitString =>
      decodeFirst (decodeSecond sa.2)) := by
    have h := decodeFirst_computable.comp htail
    exact h
  have hbudget : Computable (fun sa : BitString × BitString =>
      decodeBits (decodeSecond (decodeSecond sa.2))) := by
    have h := decodeBits_computable.comp
      (decodeSecond_computable.comp htail)
    exact h
  have hpair : Computable (fun sa : BitString × BitString =>
      pairCode (decodeFirst sa.2)
        (decodeFirst (decodeSecond sa.2))) := by
    have h := pairCode_computable.comp (hcond.pair hword)
    exact h
  have hbits : Computable (fun sa : BitString × BitString =>
      natBits (decodeBits (decodeSecond (decodeSecond sa.2)))) := by
    have h := natBits_computable.comp hbudget
    exact h
  have hparameter : Computable (fun sa : BitString × BitString =>
      pairCode (pairCode (decodeFirst sa.2)
        (decodeFirst (decodeSecond sa.2)))
        (natBits (decodeBits (decodeSecond (decodeSecond sa.2))))) := by
    have h := pairCode_computable.comp (hpair.pair hbits)
    exact h
  have hargs : Computable (fun sa : BitString × BitString =>
      (pairCode (pairCode (decodeFirst sa.2)
        (decodeFirst (decodeSecond sa.2)))
        (natBits (decodeBits (decodeSecond (decodeSecond sa.2)))),
        (0 : ℕ))) := by
    have h := hparameter.pair (Computable.const 0)
    exact h
  have hEnum :
      PartrecIn {charOracle A}
        (fun q : BitString × ℕ =>
          enumRecord A (budgetedSearchRecord A T)
            (budgetedSearchRecord_uniformlyREIn A T hT) q.1 q.2) :=
    enumRecord_partrecIn A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
  have hstage :
      PartrecIn {charOracle A}
        (fun sa : BitString × BitString =>
          enumRecord A (budgetedSearchRecord A T)
            (budgetedSearchRecord_uniformlyREIn A T hT)
            (pairCode (pairCode (decodeFirst sa.2)
              (decodeFirst (decodeSecond sa.2)))
              (natBits (decodeBits (decodeSecond (decodeSecond sa.2))))) 0) := by
    have h := hEnum.comp hargs.computableIn
    exact h
  have hprojection :
      Computable (fun w : (BitString × BitString) × BitString =>
        decodeSecond w.2) := by
    have hsnd : Computable
      (@Prod.snd (BitString × BitString) BitString) :=
        Computable.snd
    have h := decodeSecond_computable.comp hsnd
    exact h
  have houtput :
      PartrecIn {charOracle A}
        (fun sa : BitString × BitString =>
          (enumRecord A (budgetedSearchRecord A T)
            (budgetedSearchRecord_uniformlyREIn A T hT)
            (pairCode (pairCode (decodeFirst sa.2)
              (decodeFirst (decodeSecond sa.2)))
              (natBits (decodeBits (decodeSecond (decodeSecond sa.2))))) 0).map decodeSecond) := by
    have h := hstage.map hprojection.computableIn.to₂
    exact h
  change PartrecIn {charOracle A}
    (fun sa : BitString × BitString =>
      (enumRecord A (budgetedSearchRecord A T)
        (budgetedSearchRecord_uniformlyREIn A T hT)
        (pairCode (pairCode (decodeFirst sa.2)
          (decodeFirst (decodeSecond sa.2)))
          (natBits (decodeBits (decodeSecond (decodeSecond sa.2))))) 0).map decodeSecond)
  exact houtput

/-- The selected output has uniformly bounded oracle-relative
complexity when the search condition is augmented by its point-grid
input and program-length budget. Lutz–Stull (2020), Lemma 3.1,
effective enumeration step. -/
theorem lineEnumeration_search_from_augmented_condition
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) :
    ∃ c : ℝ, ∀ (σ w : BitString) (budget : ℕ)
      (y : BitString),
      y ∈ budgetedSearchOutput A
        (lineEnumerationTest p₀ M)
        (lineEnumerationTest_computable p₀ M)
        σ w budget →
      (oraclePrefixComplexityNat A y
        (pairCode σ (pairCode w (natBits budget))) : ℝ) ≤ c := by
  obtain ⟨cmap, hmap⟩ := oracle_partial_map_le A
    (lineEnumeration_search_from_condition A p₀ M)
    (lineEnumeration_search_from_condition_partrec A p₀ M)
  obtain ⟨cLiteral, hLiteral⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cmap : ℝ) + cLiteral, ?_⟩
  intro σ w budget y hy
  let context := pairCode σ (pairCode w (natBits budget))
  have hmem :
      y ∈ lineEnumeration_search_from_condition A p₀ M
        ([], context) := by
    change y ∈ budgetedSearchOutput A
      (lineEnumerationTest p₀ M)
      (lineEnumerationTest_computable p₀ M)
      (decodeFirst context)
      (decodeFirst (decodeSecond context))
      (decodeBits (decodeSecond (decodeSecond context)))
    simpa only [context, decodeFirst_pairCode,
      decodeSecond_pairCode, natBits, decodeBits_natBits] using hy
  have hnat := hmap [] context y hmem
  have hcast :
      (oraclePrefixComplexityNat A y context : ℝ) ≤
        (oraclePrefixComplexityNat A [] context : ℝ) +
          (cmap : ℝ) := by
    exact_mod_cast hnat
  have hsmall :
      (oraclePrefixComplexityNat A [] context : ℝ) ≤ cLiteral := by
    simpa using hLiteral ([] : BitString) context
  change
    (oraclePrefixComplexityNat A y context : ℝ) ≤
      (cmap : ℝ) + cLiteral
  linarith only [hcast, hsmall]

/-- From an enumerated rational line code close to the original
line at a coarse scale s, the original parameters at fine scale r
have conditional precision complexity at most two bits per lost
scale, plus logarithmic overhead. The conditioning string contains
the original advice, the point grid, and the search budget.
Lutz–Stull (2020), Lemma 3.1, refinement step. -/
theorem lineEnumeration_parameters_from_augmented_condition
    (A : Set ℕ) (a b x : ℝ)
    (p₀ : Fin 2 → ℚ) (M : ℚ) (hM : 0 ≤ M) :
    ∃ c : ℝ, ∀ (σ : BitString) (r s budget : ℕ)
      (y : BitString), s ≤ r →
      dist (rationalEuclideanPoint
          (rationalEuclideanVectorDecode 2 y))
          (lineParameters a b) ≤
        ((M : ℝ) + |a| + 3) * dyadicRadius s →
      y ∈ budgetedSearchOutput A
        (lineEnumerationTest p₀ M)
        (lineEnumerationTest_computable p₀ M)
        σ (lineEnumerationPointWord a b x r) budget →
      (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (pairCode σ
            (pairCode (lineEnumerationPointWord a b x r)
              (natBits budget))) : ℝ) ≤
        2 * ((r : ℝ) - (s : ℝ)) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  let B : ℝ := (M : ℝ) + |a| + 3
  have hMReal : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have _hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨cRefine, hRefine⟩ :=
    advisedPrecisionComplexityNat_le_coarse_rationalCode
      2 (by decide) A B
  obtain ⟨cSearch, hSearch⟩ :=
    lineEnumeration_search_from_augmented_condition A p₀ M
  let canonical : BitString → BitString := fun y =>
    rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 y)
  have hCanonical : Computable canonical := by
    have h := (rationalEuclideanVectorCode_computable 2).comp
      (rationalEuclideanVectorDecode_computable 2)
    exact h
  obtain ⟨cCode, hCode⟩ :=
    oracle_output_map_le A canonical hCanonical
  let c : ℝ := |cRefine| + |cSearch| + (cCode : ℝ) + 2
  refine ⟨c, ?_⟩
  intro σ r s budget y hsr hnear hy
  let w := lineEnumerationPointWord a b x r
  let condition := pairCode σ (pairCode w (natBits budget))
  let q : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := lineEnumerationLog_nonneg r
  have hsearch :
      (oraclePrefixComplexityNat A y condition : ℝ) ≤ cSearch := by
    simpa only [condition, w] using hSearch σ w budget y hy
  have hcodeNat :
      oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 q) condition ≤
          oraclePrefixComplexityNat A y condition + cCode := by
    simpa only [canonical, q] using hCode y condition
  have hcode :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 q) condition : ℝ) ≤
          (oraclePrefixComplexityNat A y condition : ℝ) +
            (cCode : ℝ) := by exact_mod_cast hcodeNat
  have hrefine :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r condition : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 q) condition : ℝ) +
        2 * ((r : ℝ) - (s : ℝ)) + cRefine * L + cRefine := by
    have hh := hRefine condition (lineParameters a b) q r s
      hsr (by simpa only [B, q] using hnear)
    simpa only [Nat.cast_ofNat, L] using hh
  have hCoeff : cRefine ≤ c := by
    dsimp [c]
    linarith [le_abs_self cRefine, abs_nonneg cSearch,
      (Nat.cast_nonneg cCode : (0 : ℝ) ≤ (cCode : ℝ))]
  have hConst : cRefine + cSearch + (cCode : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cRefine, le_abs_self cSearch]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 A (lineParameters a b) r
      condition : ℝ) ≤
    2 * ((r : ℝ) - (s : ℝ)) + c * L + c
  linarith only [hsearch, hcode, hrefine, hScaled, hConst]


private def lineEnumerationTripleGridCode (z : BitString) : BitString :=
  pairCode (decodeSecond z)
    (rationalEuclideanVectorCode 1
      (fun _ : Fin 1 =>
        rationalEuclideanVectorDecode 2 (decodeFirst z) 0))

private theorem lineEnumerationTripleGridCode_computable :
    Computable lineEnumerationTripleGridCode := by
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

private def lineEnumerationReassociateCondition (z : BitString) : BitString :=
  let v := decodeFirst z
  let w := decodeSecond z
  pairCode (decodeFirst v)
    (pairCode (pairCode (decodeSecond v) (decodeFirst w))
      (decodeSecond w))

private theorem lineEnumerationReassociateCondition_computable :
    Computable lineEnumerationReassociateCondition := by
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

private def lineEnumerationPrecisionPairCode
    (z : BitString × ℕ) : BitString :=
  pairCode (natBits z.2) z.1

private theorem lineEnumerationPrecisionPairCode_computable :
    Computable lineEnumerationPrecisionPairCode := by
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

/-- The advised complexity of the triple (x,a,b) is bounded
by the advised complexity of the line point (x,ax+b) and the
parameter complexity conditioned on the point-grid word and
the search length budget. Precision and budget coding costs
are logarithmic, uniformly in the advice and both points.
Lutz–Stull (2020), Lemma 3.1, reconstruction step. -/
theorem lineEnumeration_triple_from_point_and_parameters
    (A : Set ℕ) (a b x : ℝ) :
    ∃ c : ℝ, ∀ (σ : BitString) (r budget : ℕ),
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r σ : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r
          (pairCode σ
            (pairCode (lineEnumerationPointWord a b x r)
              (natBits budget))) : ℝ) +
        c * Real.logb 2 ((r : ℝ) + 2) +
        2 * Real.logb 2 ((budget : ℝ) + 2) + c := by
  obtain ⟨cJoin, hJoin⟩ :=
    advisedEuclideanAppend_gridCode_equiv
      1 2 (by decide) (by decide) A
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cMap, hMap⟩ := oracle_output_map_le A
    lineEnumerationTripleGridCode
    lineEnumerationTripleGridCode_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cRemove, hRemove⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cAssoc, hAssoc⟩ := oracle_condition_map_le A
    lineEnumerationReassociateCondition
    lineEnumerationReassociateCondition_computable
  obtain ⟨cPrecision, hPrecision⟩ :=
    oracle_precision_parameter_conditional_cost A
      lineEnumerationPrecisionPairCode
      lineEnumerationPrecisionPairCode_computable
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  let c : ℝ := 20 + |cJoin| + 2 * |cGrid| +
    |cChain| + |cPrecision| + |cNat| +
    (cMap : ℝ) + (cRemove : ℝ) + (cAssoc : ℝ)
  refine ⟨c, ?_⟩
  intro σ r budget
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
    (pairCode (lineEnumerationPointWord a b x r)
      (natBits budget))
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lb : ℝ := Real.logb 2 ((budget : ℝ) + 2)
  have hL : 0 ≤ L := lineEnumerationLog_nonneg r
  have hLb : 0 ≤ Lb := lineEnumerationLog_nonneg budget
  have hgridPoint :
      realDyadicGrid P r =
        Fin.append (realDyadicGrid (euclideanOne x) r)
          (realDyadicGrid (euclideanOne (a * x + b)) r) := by
    change realDyadicGrid
      (euclideanAppend (euclideanOne x)
        (euclideanOne (a * x + b))) r = _
    exact realDyadicGrid_append _ _ r
  have hmapCode :
      lineEnumerationTripleGridCode (pairCode X E) =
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
    dsimp only [lineEnumerationTripleGridCode]
    simp only [decodeFirst_pairCode, decodeSecond_pairCode]
    rw [hcode]
  have hAssocCode :
      lineEnumerationReassociateCondition ext = context := by
    simp only [lineEnumerationReassociateCondition, ext, v, k,
      decodeFirst_pairCode, decodeSecond_pairCode,
      context, lineEnumerationPointWord, X, P]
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
    simpa only [lineEnumerationPrecisionPairCode,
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


/-- The finite-advice precision complexity of the line triple is bounded
by that of its point and its parameters conditioned on the public
line-point precision word and the integer search budget.
Lutz–Stull (2020), Lemma 3.1; Stull (2022), Lemma 6. -/
theorem lineTriple_pointPrecisionWord_bound
    (A : Set ℕ) (a b x : ℝ) :
    ∃ c : ℝ, ∀ (σ : BitString) (r budget : ℕ),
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
  obtain ⟨c, hc⟩ :=
    lineEnumeration_triple_from_point_and_parameters A a b x
  refine ⟨c, ?_⟩
  intro σ r budget
  simpa only [lineEnumerationPointWord_eq_linePointPrecisionWord] using
    (hc σ r budget)

/-- A finite-advice form of the line enumeration inequality:
if the original line has at most (η+ε)r bits at scale r and
all separated incident alternatives obey the δ-information
penalty, then the complexity of (x,a,b) is bounded by that
of (x,ax+b), plus (4ε/δ)r and logarithmic overhead.
The oracle is fixed and the constants are uniform in advice.
Lutz–Stull (2020), Lemma 3.1. -/
theorem lineEnumeration_with_advice
    (A : Set ℕ) (a b x δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ ε η : ℝ, 0 < ε → 0 ≤ η →
      ∃ D : ℝ, ∀ (σ : BitString) (r : ℕ),
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ : ℝ) ≤
            (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          0 < dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) < 1 →
          dyadicRadius r ≤ dist
            (lineParameters u v) (lineParameters a b) →
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) +
              Real.logb 2 (dist
                (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ)) →
        (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A
            (linePoint a b x) r σ : ℝ) +
          (4 * ε / δ) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + D := by
  classical
  obtain ⟨p₀, M, hp₀, hM, hSearch⟩ :=
    lineEnumeration_search_choice A a b x
  obtain ⟨cInc, R₀, hInc⟩ :=
    lineEnumeration_incident_choice A a b x p₀ M hp₀ hM
  obtain ⟨cRefine, hRefine⟩ :=
    lineEnumeration_parameters_from_augmented_condition
      A a b x p₀ M hM
  obtain ⟨cTriple, hTriple⟩ :=
    lineEnumeration_triple_from_point_and_parameters A a b x
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 3 A
  let R : ℕ := max 3 R₀
  let T : EuclideanSpace ℝ (Fin 3) := lineTriplePoint a b x
  let N : ℕ :=
    (∑ k ∈ Finset.range R,
      precisionComplexityNat (euclideanPresentation 3)
        A T (dyadicRadius k)) + cIgnore
  let cPositive : ℝ := |cInc| + 1
  have hPositive : 0 ≤ cPositive := by
    dsimp [cPositive]
    positivity
  have hPosRatio : 0 ≤ (2 / δ) * cPositive := by positivity
  let C : ℝ := 20 + |cRefine| + |cTriple| +
    (2 / δ) * cPositive
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, ?_⟩
  intro ε η hε hη
  let Θ : ℝ := η + ε + 1
  have hΘ : 0 < Θ := by
    dsimp [Θ]
    linarith only [hη, hε]
  let D : ℝ :=
    (N : ℝ) + 30 + |cRefine| + |cTriple| +
      (2 / δ) * cPositive + 2 * |Real.logb 2 Θ|
  have hDsmall : (N : ℝ) ≤ D := by
    dsimp [D]
    linarith [abs_nonneg cRefine, abs_nonneg cTriple,
      hPosRatio, abs_nonneg (Real.logb 2 Θ)]
  have hConst :
      cRefine + cTriple + (2 / δ) * cPositive +
        2 * |Real.logb 2 Θ| + 2 ≤ D := by
    dsimp [D]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith [le_abs_self cRefine, le_abs_self cTriple, hN]
  have hCoeff :
      cRefine + cTriple + (2 / δ) * cPositive + 2 ≤ C := by
    dsimp [C]
    linarith [le_abs_self cRefine, le_abs_self cTriple]
  refine ⟨D, ?_⟩
  intro σ r hBudget hAlternative
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := lineEnumerationLog_nonneg r
  by_cases hSmall : r < R
  · have hFin :
        precisionComplexityNat (euclideanPresentation 3)
          A T (dyadicRadius r) ≤
        ∑ k ∈ Finset.range R,
          precisionComplexityNat (euclideanPresentation 3)
            A T (dyadicRadius k) := by
      exact Finset.single_le_sum
        (fun j hj => Nat.zero_le
          (precisionComplexityNat (euclideanPresentation 3)
            A T (dyadicRadius j)))
        (Finset.mem_range.mpr hSmall)
    have hSmallNat :
        advisedPrecisionComplexityNat 3 A T r σ ≤ N := by
      have hh := hIgnore σ T r
      dsimp only [N]
      omega
    have hSmallReal :
        (advisedPrecisionComplexityNat 3 A T r σ : ℝ) ≤
          (N : ℝ) := by
      exact_mod_cast hSmallNat
    have hPnonneg :
        0 ≤ (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r σ : ℝ) := Nat.cast_nonneg _
    have hRatioNonneg :
        0 ≤ (4 * ε / δ) * (r : ℝ) := by positivity
    have hLogNonneg : 0 ≤ C * L := mul_nonneg hC hL
    change
      (advisedPrecisionComplexityNat 3 A T r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r σ : ℝ) +
          (4 * ε / δ) * (r : ℝ) + C * L + D
    linarith only [hSmallReal, hDsmall, hPnonneg,
      hRatioNonneg, hLogNonneg]
  · have hR : R ≤ r := by omega
    have hr3 : 3 ≤ r := (le_max_left 3 R₀).trans hR
    have hR₀ : R₀ ≤ r := (le_max_right 3 R₀).trans hR
    let budget : ℕ :=
      advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ
    let w : BitString := lineEnumerationPointWord a b x r
    obtain ⟨y, hy, htest, hcost⟩ := hSearch σ r hr3
    let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
    let q : PlanePoint :=
      lineParameters (u 0 : ℝ)
        (a * x + b - (u 0 : ℝ) * x)
    have hy' : y ∈ budgetedSearchOutput A
        (lineEnumerationTest p₀ M)
        (lineEnumerationTest_computable p₀ M)
        σ w budget := by
      simpa only [budget, w] using hy
    have htest' : lineEnumerationTest p₀ M w y = true := by
      simpa only [w] using htest
    have hcostNat : oraclePrefixComplexityNat A y σ ≤ budget := by
      simpa only [budget] using hcost
    have hcostReal :
        (oraclePrefixComplexityNat A y σ : ℝ) ≤
          (budget : ℝ) := by exact_mod_cast hcostNat
    have hbudgetReal :
        (budget : ℝ) ≤ (η + ε) * (r : ℝ) := by
      simpa only [budget] using hBudget
    obtain ⟨hEquation, hUnit, hIncCost⟩ :=
      hInc σ r y hR₀ htest'
    have hIncUpper :
        (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (oraclePrefixComplexityNat A y σ : ℝ) +
            cInc * L + cInc := by
      simpa only [q, L] using hIncCost
    have hScaledInc :=
      mul_le_mul_of_nonneg_right
        (le_abs_self cInc) hL
    have hUpper :
        (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (η + ε) * (r : ℝ) +
            cPositive * L + cPositive := by
      dsimp only [cPositive]
      linarith only [hIncUpper, hcostReal,
        hbudgetReal, hScaledInc, le_abs_self cInc, hL]
    obtain ⟨hs, hnear, hscale⟩ :=
      lineEnumeration_localization A a b x δ hδ
        p₀ M hp₀ hM cPositive hPositive
        ε η hε σ r y
        htest' (by simpa only [q] using hUnit)
        hUpper hAlternative
    let E : ℝ := cPositive * L + cPositive
    let V : ℝ := (2 * ε * (r : ℝ) + E) / δ
    let s : ℕ := r - min r (Nat.ceil V)
    have hs' : s ≤ r := by
      simpa only [s, E, V, L] using hs
    have hnear' :
        dist (rationalEuclideanPoint u)
          (lineParameters a b) ≤
          ((M : ℝ) + |a| + 3) * dyadicRadius s := by
      simpa only [u, s, E, V, L] using hnear
    have hscale' :
        2 * ((r : ℝ) - (s : ℝ)) ≤
          (4 * ε / δ) * (r : ℝ) +
            (2 / δ) * E + 2 := by
      simpa only [s, E, V, L] using hscale
    let context : BitString :=
      pairCode σ (pairCode w (natBits budget))
    have hParameter :
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r context : ℝ) ≤
        2 * ((r : ℝ) - (s : ℝ)) +
          cRefine * L + cRefine := by
      have hh := hRefine σ r s budget y hs' hnear' hy'
      simpa only [context, w, L] using hh
    have hTripleCost :
        (advisedPrecisionComplexityNat 3 A
          (lineTriplePoint a b x) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r σ : ℝ) +
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r context : ℝ) +
        cTriple * L + 2 * Real.logb 2 ((budget : ℝ) + 2) +
          cTriple := by
      simpa only [context, w, L] using hTriple σ r budget
    have hGrowth :
        (budget : ℝ) + 2 ≤ Θ * ((r : ℝ) + 2) := by
      dsimp [Θ]
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith only [hbudgetReal, hr, hη, hε]
    have hlogGrowth :
        Real.logb 2 ((budget : ℝ) + 2) ≤
          L + Real.logb 2 Θ := by
      have hmono :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2)
          (by positivity) hGrowth
      have hproduct :
          Real.logb 2 (Θ * ((r : ℝ) + 2)) =
            Real.logb 2 Θ + L := by
        rw [Real.logb_mul (ne_of_gt hΘ)
          (show (r : ℝ) + 2 ≠ 0 by positivity)]
      linarith only [hmono, hproduct]
    have hLogBudget :
        2 * Real.logb 2 ((budget : ℝ) + 2) ≤
          2 * L + 2 * |Real.logb 2 Θ| := by
      linarith only [hlogGrowth, le_abs_self (Real.logb 2 Θ)]
    have hScaleE :
        (2 / δ) * E =
          ((2 / δ) * cPositive) * L +
            (2 / δ) * cPositive := by
      dsimp only [E]
      ring
    have hScaledCoeff := mul_le_mul_of_nonneg_right hCoeff hL
    change
      (advisedPrecisionComplexityNat 3 A
        (lineTriplePoint a b x) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A
          (linePoint a b x) r σ : ℝ) +
        (4 * ε / δ) * (r : ℝ) + C * L + D
    linarith only [hTripleCost, hParameter, hscale',
      hLogBudget, hScaleE, hScaledCoeff, hConst]

end Kolmogorov.PointToSet
