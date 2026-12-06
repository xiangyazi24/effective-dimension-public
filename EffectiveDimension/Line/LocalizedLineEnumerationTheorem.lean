/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedLineEnumeration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Localized finite-advice enumeration of incident lines

The localization center is a finite rational description, not an
additional oracle. The Boolean incidence test is applied to descriptions
relative to the original oracle and finite advice. A midpoint of a
dyadic cell is an alternative to its finer signed floor when the local
center is charged to conditional point information.

Reference: D. M. Stull, The Dimension Spectrum Conjecture for Planar
Lines, ICALP 2022, Lemma 6; N. Lutz and D. M. Stull, Bounding the
Dimension of Points on a Line (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem localizedLine_radius_half (m : ℕ) :
    2 * dyadicRadius (m + 4) = dyadicRadius (m + 3) := by
  simp only [dyadicRadius, pow_add]
  ring

private theorem localizedLine_radius_quarter (m : ℕ) :
    dyadicRadius (m + 3) + dyadicRadius (m + 4) =
      (3 / 16 : ℝ) * dyadicRadius m := by
  simp only [dyadicRadius, pow_add]
  ring

private theorem localizedLine_rational_coordinate_bound
    (u c : Fin 2 → ℚ) (m : ℕ)
    (h₀ : c 0 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u 0)
    (h₁ : u 0 ≤ c 0 + ((2 : ℚ) ^ (m + 3))⁻¹)
    (h₂ : c 1 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u 1)
    (h₃ : u 1 ≤ c 1 + ((2 : ℚ) ^ (m + 3))⁻¹)
    (j : Fin 2) :
    |(u j : ℝ) - (c j : ℝ)| ≤ dyadicRadius (m + 3) := by
  have hpair :
      c j - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u j ∧
        u j ≤ c j + ((2 : ℚ) ^ (m + 3))⁻¹ := by
    fin_cases j
    · exact ⟨h₀, h₁⟩
    · exact ⟨h₂, h₃⟩
  have hrat :
      |u j - c j| ≤ ((2 : ℚ) ^ (m + 3))⁻¹ := by
    apply abs_le.mpr
    constructor <;> linarith only [hpair.1, hpair.2]
  have hreal :
      ((|u j - c j| : ℚ) : ℝ) ≤
        (((2 : ℚ) ^ (m + 3))⁻¹ : ℝ) := by
    exact_mod_cast hrat
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_inv,
    Rat.cast_pow, Rat.cast_ofNat, dyadicRadius, inv_pow] using hreal

private theorem localizedLine_center_coordinate_error
    (p : PlanePoint) (m : ℕ)
    (c : Fin 2 → ℚ)
    (hc : ∀ j : Fin 2,
      |(c j : ℝ) - p j| ≤ dyadicRadius (m + 4))
    (u : Fin 2 → ℚ)
    (hbox :
      c 0 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u 0 ∧
      u 0 ≤ c 0 + ((2 : ℚ) ^ (m + 3))⁻¹ ∧
      c 1 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u 1 ∧
      u 1 ≤ c 1 + ((2 : ℚ) ^ (m + 3))⁻¹) :
    ∀ j : Fin 2,
      |(u j : ℝ) - p j| ≤
        (3 / 16 : ℝ) * dyadicRadius m := by
  intro j
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hbox
  have hb := localizedLine_rational_coordinate_bound
    u c m h₀ h₁ h₂ h₃ j
  have ht := abs_add_le
    ((u j : ℝ) - (c j : ℝ)) ((c j : ℝ) - p j)
  have heq :
      (u j : ℝ) - p j =
        ((u j : ℝ) - (c j : ℝ)) + ((c j : ℝ) - p j) := by
    ring
  rw [← heq] at ht
  have hr := localizedLine_radius_quarter m
  linarith only [ht, hb, hc j, hr]

private theorem localizedLine_center_distance
    (p : PlanePoint) (m : ℕ)
    (u : Fin 2 → ℚ)
    (hu : ∀ j : Fin 2,
      |(u j : ℝ) - p j| ≤
        (3 / 16 : ℝ) * dyadicRadius m) :
    dist (rationalEuclideanPoint u) p ≤
      (1 / 2 : ℝ) * dyadicRadius m := by
  have hrad : 0 ≤ (1 / 2 : ℝ) * dyadicRadius m :=
    mul_nonneg (by norm_num) (dyadicRadius_pos m).le
  have hsquare (j : Fin 2) :
      ((u j : ℝ) - p j) ^ 2 ≤
        ((3 / 16 : ℝ) * dyadicRadius m) ^ 2 := by
    have hnn : 0 ≤ (3 / 16 : ℝ) * dyadicRadius m :=
      mul_nonneg (by norm_num) (dyadicRadius_pos m).le
    have hh := (sq_le_sq₀ (abs_nonneg _) hnn).mpr (hu j)
    simpa only [sq_abs] using hh
  have hsq :
      dist (rationalEuclideanPoint u) p ^ 2 =
        ((u 0 : ℝ) - p 0) ^ 2 +
          ((u 1 : ℝ) - p 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, rationalEuclideanPoint_apply, sq_abs]
  have hbound :
      dist (rationalEuclideanPoint u) p ^ 2 ≤
        ((1 / 2 : ℝ) * dyadicRadius m) ^ 2 := by
    nlinarith only [hsq, hsquare 0, hsquare 1,
      sq_nonneg (dyadicRadius m)]
  exact (sq_le_sq₀ dist_nonneg hrad).mp hbound

/-- A local test box, centered within one sixteenth of the
scale-m radius in each parameter coordinate, lies within
one half of that radius around the original line parameters.
Stull (2022), Lemma 6, local enclosure geometry. -/
theorem localizedLineTest_parameter_box
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (a b : ℝ) (m : ℕ)
    (center : Fin 2 → ℚ) (w y : BitString)
    (hcenter : ∀ j : Fin 2,
      |(center j : ℝ) - (lineParameters a b) j| ≤
        dyadicRadius (m + 4))
    (htest : localizedLineTest p₀ M
      (pairCode w
        (pairCode (rationalEuclideanVectorCode 2 center) (natBits m)))
      y = true) :
    dist (rationalEuclideanPoint
      (rationalEuclideanVectorDecode 2 y))
      (lineParameters a b) ≤
        (1 / 2 : ℝ) * dyadicRadius m := by
  obtain ⟨_, hbox⟩ := localizedLineTest_bounds
    p₀ M w (rationalEuclideanVectorCode 2 center) y m htest
  dsimp only at hbox
  simp only [rationalEuclideanVectorDecode_code] at hbox
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  change
    center 0 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u 0 ∧
    u 0 ≤ center 0 + ((2 : ℚ) ^ (m + 3))⁻¹ ∧
    center 1 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u 1 ∧
    u 1 ≤ center 1 + ((2 : ℚ) ^ (m + 3))⁻¹ at hbox
  exact localizedLine_center_distance (lineParameters a b) m u
    (localizedLine_center_coordinate_error
      (lineParameters a b) m center hcenter u hbox)

/-- The signed rational dyadic floor is within one fine-grid
spacing of each line-parameter coordinate.
Stull (2022), Lemma 6, signed dyadic localization. -/
theorem localizedLine_grid_center_error
    (a b : ℝ) (m : ℕ) (j : Fin 2) :
    |(realDyadicGrid (lineParameters a b) (m + 4) j : ℝ) -
      (lineParameters a b) j| ≤ dyadicRadius (m + 4) := by
  obtain ⟨hlo, hhi⟩ :=
    realDyadicFloor_error ((lineParameters a b) j) (m + 4)
  have habs :
      |(realDyadicFloor ((lineParameters a b) j) (m + 4) : ℝ) -
        (lineParameters a b) j| ≤ dyadicRadius (m + 4) := by
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  simpa only [realDyadicGrid] using habs

private theorem localizedLineTest_at_center
    (p₀ c : Fin 2 → ℚ) (M : ℚ) (w y : BitString) (m : ℕ) :
    localizedLineTest p₀ M
      (pairCode w (pairCode (rationalEuclideanVectorCode 2 c)
        (natBits m))) y = true ↔
      lineEnumerationTest p₀ M w y = true ∧
        (c 0 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤
          rationalEuclideanVectorDecode 2 y 0) ∧
        (rationalEuclideanVectorDecode 2 y 0 ≤
          c 0 + ((2 : ℚ) ^ (m + 3))⁻¹) ∧
        (c 1 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤
          rationalEuclideanVectorDecode 2 y 1) ∧
        (rationalEuclideanVectorDecode 2 y 1 ≤
          c 1 + ((2 : ℚ) ^ (m + 3))⁻¹) := by
  simp only [localizedLineTest, decodeFirst_pairCode,
    decodeSecond_pairCode, rationalEuclideanVectorDecode_code,
    natBits, decodeBits_natBits, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

private theorem localizedLine_accepts_rational_center
    (a b : ℝ) (p₀ c : Fin 2 → ℚ) (M : ℚ)
    (w y : BitString) (m r : ℕ)
    (hmr : m + 4 ≤ r)
    (hy : dist (rationalEuclideanPoint
      (rationalEuclideanVectorDecode 2 y))
        (lineParameters a b) < dyadicRadius r)
    (hc : ∀ j : Fin 2,
      |(c j : ℝ) - (lineParameters a b) j| ≤
        dyadicRadius (m + 4))
    (hglobal : lineEnumerationTest p₀ M w y = true) :
    localizedLineTest p₀ M
      (pairCode w (pairCode (rationalEuclideanVectorCode 2 c)
        (natBits m))) y = true := by
  apply (localizedLineTest_at_center p₀ c M w y m).2
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  have hcoord (j : Fin 2) :
      |(u j : ℝ) - (lineParameters a b) j| ≤
        dyadicRadius (m + 4) := by
    have h := euclidean_coordinate_dist_le
      (rationalEuclideanPoint u) (lineParameters a b) j
    have hlt : dist ((u j : ℝ)) ((lineParameters a b) j) <
        dyadicRadius r := h.trans_lt hy
    have hrad : dyadicRadius r ≤ dyadicRadius (m + 4) :=
      dyadicRadius_antitone hmr
    have habs :
        |(u j : ℝ) - (lineParameters a b) j| <
          dyadicRadius r := by
      simpa only [Real.dist_eq, rationalEuclideanPoint_apply] using hlt
    exact habs.le.trans hrad
  have hnear (j : Fin 2) :
      |(u j : ℝ) - (c j : ℝ)| ≤
        dyadicRadius (m + 3) := by
    have ht := abs_add_le
      ((u j : ℝ) - (lineParameters a b) j)
      ((lineParameters a b) j - (c j : ℝ))
    have heq :
        (u j : ℝ) - (c j : ℝ) =
          ((u j : ℝ) - (lineParameters a b) j) +
            ((lineParameters a b) j - (c j : ℝ)) := by ring
    rw [← heq] at ht
    have hreversed :
        |(lineParameters a b) j - (c j : ℝ)| ≤
          dyadicRadius (m + 4) := by
      simpa only [abs_sub_comm] using hc j
    have hrad := localizedLine_radius_half m
    linarith only [ht, hcoord j, hreversed, hrad]
  have hrat (j : Fin 2) :
      c j - ((2 : ℚ) ^ (m + 3))⁻¹ ≤ u j ∧
        u j ≤ c j + ((2 : ℚ) ^ (m + 3))⁻¹ := by
    have habs := abs_le.mp (hnear j)
    have hleftReal :
        (c j : ℝ) - dyadicRadius (m + 3) ≤ (u j : ℝ) := by
      linarith only [habs.1]
    have hrightReal :
        (u j : ℝ) ≤ (c j : ℝ) + dyadicRadius (m + 3) := by
      linarith only [habs.2]
    constructor
    · have h : ((c j - ((2 : ℚ) ^ (m + 3))⁻¹ : ℚ) : ℝ) ≤
          (u j : ℝ) := by
        simpa only [Rat.cast_sub, Rat.cast_inv,
          Rat.cast_pow, Rat.cast_ofNat, dyadicRadius, inv_pow]
          using hleftReal
      exact_mod_cast h
    · have h : (u j : ℝ) ≤
          ((c j + ((2 : ℚ) ^ (m + 3))⁻¹ : ℚ) : ℝ) := by
        simpa only [Rat.cast_add, Rat.cast_inv,
          Rat.cast_pow, Rat.cast_ofNat, dyadicRadius, inv_pow]
          using hrightReal
      exact_mod_cast h
  refine ⟨hglobal, (hrat 0).1, (hrat 0).2,
    (hrat 1).1, (hrat 1).2⟩

/-- A localized rational incidence test is equivalent to the global
incidence test together with four coordinate-box inequalities around
its supplied rational parameter center.
Stull (2022), Lemma 6, localized enumeration. -/
theorem localizedLineTest_center_coordinates
    (p₀ c : Fin 2 → ℚ) (M : ℚ) (w y : BitString) (m : ℕ) :
    localizedLineTest p₀ M
      (pairCode w (pairCode (rationalEuclideanVectorCode 2 c)
        (natBits m))) y = true ↔
      lineEnumerationTest p₀ M w y = true ∧
        (c 0 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤
          rationalEuclideanVectorDecode 2 y 0) ∧
        (rationalEuclideanVectorDecode 2 y 0 ≤
          c 0 + ((2 : ℚ) ^ (m + 3))⁻¹) ∧
        (c 1 - ((2 : ℚ) ^ (m + 3))⁻¹ ≤
          rationalEuclideanVectorDecode 2 y 1) ∧
        (rationalEuclideanVectorDecode 2 y 1 ≤
          c 1 + ((2 : ℚ) ^ (m + 3))⁻¹) :=
  localizedLineTest_at_center p₀ c M w y m

/-- A rational precision-r parameter center passes the localized line
test whenever r is at least m+4, its center is within dyadic
precision m+4 of the target line in each coordinate, and the
global incidence test accepts its code.
Stull (2022), Lemma 6, rational-center acceptance. -/
theorem localizedLineTest_accepts_nearby_center
    (a b : ℝ) (p₀ c : Fin 2 → ℚ) (M : ℚ)
    (w y : BitString) (m r : ℕ)
    (hmr : m + 4 ≤ r)
    (hy : dist (rationalEuclideanPoint
      (rationalEuclideanVectorDecode 2 y))
        (lineParameters a b) < dyadicRadius r)
    (hc : ∀ j : Fin 2,
      |(c j : ℝ) - (lineParameters a b) j| ≤
        dyadicRadius (m + 4))
    (hglobal : lineEnumerationTest p₀ M w y = true) :
    localizedLineTest p₀ M
      (pairCode w (pairCode (rationalEuclideanVectorCode 2 c)
        (natBits m))) y = true :=
  localizedLine_accepts_rational_center a b p₀ c M w y m r
    hmr hy hc hglobal

/-- Every rational precision-r center of the true line passes
the localized Boolean test when its localization input is the
signed precision-(m+4) parameter grid, for r at least m+4.
The test and its rational parameters are independent of the oracle.
Stull (2022), Lemma 6, localized search completeness. -/
theorem localizedLine_grid_test_complete (a b x : ℝ) :
    ∃ (p₀ : Fin 2 → ℚ) (M : ℚ),
      dist (rationalEuclideanPoint p₀)
        (lineParameters a b) < (1 / 8 : ℝ) ∧
      0 ≤ M ∧
      ∀ (m r i : ℕ), m + 4 ≤ r →
        dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius r →
        localizedLineTest p₀ M
          (pairCode
            (pairCode
              (rationalEuclideanVectorCode 2
                (realDyadicGrid (linePoint a b x) r))
              (natBits r))
            (pairCode
              (rationalEuclideanVectorCode 2
                (realDyadicGrid (lineParameters a b) (m + 4)))
              (natBits m)))
          (natBits (euclideanCanonicalIndex 2 i)) = true := by
  obtain ⟨p₀, M, hp₀, hM, hcomplete⟩ :=
    lineEnumerationTest_complete a b x
  refine ⟨p₀, M, hp₀, hM, ?_⟩
  intro m r i hmr hi
  let u : Fin 2 → ℚ :=
    rationalEuclideanVectorDecode 2
      (natBits (euclideanCanonicalIndex 2 i))
  have hu :
      rationalEuclideanPoint u = (euclideanPresentation 2).ι i := by
    rw [euclideanPresentation_center_rationalVector 2 i]
    congr 1
    simp [u, rationalEuclideanVectorDecode,
      euclideanCanonicalIndex, natBits, decodeBits_natBits]
  have hnear :
      dist (rationalEuclideanPoint u) (lineParameters a b) <
        dyadicRadius r := by
    rw [hu]
    exact hi
  have hglobal :
      lineEnumerationTest p₀ M
        (pairCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid (linePoint a b x) r))
          (natBits r))
        (natBits (euclideanCanonicalIndex 2 i)) = true :=
    hcomplete r (by omega) i hi
  exact localizedLine_accepts_rational_center a b p₀
    (realDyadicGrid (lineParameters a b) (m + 4)) M
    (pairCode
      (rationalEuclideanVectorCode 2
        (realDyadicGrid (linePoint a b x) r))
      (natBits r))
    (natBits (euclideanCanonicalIndex 2 i)) m r hmr
    (by simpa only [u] using hnear)
    (localizedLine_grid_center_error a b m) hglobal

/-- Passing the localized test gives an exact incident line
whose parameter distance from the original line is smaller than
the prescribed dyadic radius, provided that the point-grid scale
is sufficiently finer than the localization scale.
Stull (2022), Lemma 6, incident-line locality. -/
theorem localizedLine_test_incident_locality
    (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hM : 0 ≤ M) :
    ∃ H : ℕ, ∀ (m r : ℕ) (c : Fin 2 → ℚ)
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
  intro m r c y hmr hc htest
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

/-- A rational midpoint of the signed dyadic cell is computed
uniformly from the encoded lower endpoint and the precision.
Stull (2022), Lemma 6, localization-center descriptions. -/
def localizedLineMidpointCode (w : BitString) (m : ℕ) : BitString :=
  rationalEuclideanVectorCode 2
    (fun j : Fin 2 =>
      rationalEuclideanVectorDecode 2 w j +
        ((2 : ℚ) ^ (m + 4))⁻¹)

/-- The rational midpoint transformation is computable from
its rational-vector input code and one precision integer.
Stull (2022), Lemma 6, finite-description center coding. -/
theorem localizedLineMidpointCode_computable :
    Computable (fun z : BitString × ℕ =>
      localizedLineMidpointCode z.1 z.2) := by
  have hfst : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hdecoded : Computable (fun z : BitString × ℕ =>
      rationalEuclideanVectorDecode 2 z.1) :=
    (rationalEuclideanVectorDecode_computable 2).comp hfst
  have hshift : Computable (fun z : BitString × ℕ =>
      z.2 + 4) :=
    Primrec.nat_add.to_comp.to₂.comp hsnd (Computable.const 4)
  have hradius : Computable (fun z : BitString × ℕ =>
      ((2 : ℚ) ^ (z.2 + 4))⁻¹) :=
    computable_rational_dyadic_unit.comp hshift
  have hcoordinate (j : Fin 2) :
      Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode 2 z.1 j +
          ((2 : ℚ) ^ (z.2 + 4))⁻¹) := by
    have hleft :=
      Computable.fin_app.comp hdecoded (Computable.const j)
    exact computable₂_ratAdd.comp hleft hradius
  have hv : Computable (fun z : BitString × ℕ =>
      fun j : Fin 2 =>
        rationalEuclideanVectorDecode 2 z.1 j +
          ((2 : ℚ) ^ (z.2 + 4))⁻¹) :=
    computable_rational_coordinates _ hcoordinate
  exact (rationalEuclideanVectorCode_computable 2).comp hv

/-- The midpoint of each signed dyadic cell of scale m+3
lies within the scale-(m+4) radius of its real coordinate.
Stull (2022), Lemma 6, localization-center accuracy. -/
theorem localizedLineMidpointCode_center_error
    (p : PlanePoint) (m : ℕ) (j : Fin 2) :
    |(rationalEuclideanVectorDecode 2
        (localizedLineMidpointCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid p (m + 3))) m) j : ℝ) - p j| ≤
      dyadicRadius (m + 4) := by
  obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (p j) (m + 3)
  have hvalue :
      (rationalEuclideanVectorDecode 2
        (localizedLineMidpointCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid p (m + 3))) m) j : ℝ) =
      (realDyadicFloor (p j) (m + 3) : ℝ) +
        dyadicRadius (m + 4) := by
    simp [localizedLineMidpointCode,
      rationalEuclideanVectorDecode_code, realDyadicGrid,
      dyadicRadius, inv_pow]
  rw [hvalue]
  have hdouble := localizedLine_radius_half m
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi.le, hdouble]

/-- For every fixed oracle and line point, the midpoint center
at precision m+3 has conditional prefix information at most
the mixed-precision conditional information of the parameters
given the line point, plus logarithmic precision overhead.
The oracle remains fixed and the finite advice is not an oracle.
Stull (2022), Lemma 6, charging the localization center. -/
theorem localizedLine_midpoint_center_cost
    (A : Set ℕ) (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : BitString) (m r : ℕ), m ≤ r →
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
  intro σ m r hmr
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

/-- The first-record localized search can be decoded with a single
oracle program from its condition, its point-grid input, the
local-center code, the localization scale, and the integer budget.
Stull (2022), Lemma 6, conditioned finite search. -/
private noncomputable def localizedLine_search_from_condition
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (sa : BitString × BitString) : Part BitString :=
  let condition := sa.2
  budgetedSearchOutput A
    (localizedLineTest p₀ M)
    (localizedLineTest_computable p₀ M)
    (decodeFirst condition)
    (decodeFirst (decodeSecond condition))
    (decodeBits (decodeSecond (decodeSecond condition)))

private theorem localizedLine_search_from_condition_partrec
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) :
    PartrecIn {charOracle A}
      (localizedLine_search_from_condition A p₀ M) := by
  let T := localizedLineTest p₀ M
  let hT := localizedLineTest_computable p₀ M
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
    have h := decodeBits_computable.comp (decodeSecond_computable.comp htail)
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
            (budgetedSearchRecord_uniformlyREIn A T hT) q.1 q.2) := by
    have h := enumRecord_partrecIn A (budgetedSearchRecord A T)
      (budgetedSearchRecord_uniformlyREIn A T hT)
    exact h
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
    have hs : Computable
      (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have h := decodeSecond_computable.comp hs
    exact h
  have houtput :
      PartrecIn {charOracle A}
        (fun sa : BitString × BitString =>
          (enumRecord A (budgetedSearchRecord A T)
            (budgetedSearchRecord_uniformlyREIn A T hT)
            (pairCode (pairCode (decodeFirst sa.2)
              (decodeFirst (decodeSecond sa.2)))
              (natBits (decodeBits (decodeSecond (decodeSecond sa.2))))) 0).map
              decodeSecond) := by
    have h := hstage.map hprojection.computableIn.to₂
    exact h
  change PartrecIn {charOracle A}
    (fun sa : BitString × BitString =>
      (enumRecord A (budgetedSearchRecord A T)
        (budgetedSearchRecord_uniformlyREIn A T hT)
        (pairCode (pairCode (decodeFirst sa.2)
          (decodeFirst (decodeSecond sa.2)))
          (natBits (decodeBits (decodeSecond (decodeSecond sa.2))))) 0).map
          decodeSecond)
  exact houtput

/-- The selected output of a localized bounded search has uniformly
bounded conditional oracle-prefix complexity when the condition
contains the original advice, the point-grid input, the rational
local-center code (including its scale), and the integer budget.
The program continues to run relative to the original oracle A.
Stull (2022), Lemma 6, conditional search cost. -/
theorem localizedLine_search_from_augmented_condition
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) :
    ∃ c : ℝ, ∀ (σ w : BitString) (budget : ℕ)
      (y : BitString),
      y ∈ budgetedSearchOutput A
        (localizedLineTest p₀ M)
        (localizedLineTest_computable p₀ M)
        σ w budget →
      (oraclePrefixComplexityNat A y
        (pairCode σ (pairCode w (natBits budget))) : ℝ) ≤ c := by
  obtain ⟨cmap, hmap⟩ :=
    oracle_partial_map_le A
      (localizedLine_search_from_condition A p₀ M)
      (localizedLine_search_from_condition_partrec A p₀ M)
  obtain ⟨cLiteral, hLiteral⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cmap : ℝ) + cLiteral, ?_⟩
  intro σ w budget y hy
  let context : BitString :=
    pairCode σ (pairCode w (natBits budget))
  have hmem :
      y ∈ localizedLine_search_from_condition A p₀ M
        ([], context) := by
    change y ∈ budgetedSearchOutput A
      (localizedLineTest p₀ M)
      (localizedLineTest_computable p₀ M)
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

end Kolmogorov.PointToSet
