/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.RationalTranslation
import EffectiveDimension.Kakeya.PlaneKakeya
import Mathlib.Tactic.FinCases

/-!
# Normalized Kakeya segments in the Euclidean plane

A unit segment of slope in the unit interval contains, after a
rational translation of both coordinates, the graph of an affine
function over the horizontal half-unit interval. The argument
uses the Euclidean unit vector in the direction (1,m), the
horizontal span of the segment, density of rational numbers,
and normalization of the intercept by an integer translation.

Reference: J. H. Lutz and N. Lutz (2018), proof of Theorem 5.
-/

namespace Kolmogorov.PointToSet

open scoped Topology

/-- The first coordinate of the plane vector is its first argument.
See Lutz–Lutz (2018), proof of Theorem 5, planar coordinates. -/
@[simp] theorem kakeyaPlanePoint_zero (x y : ℝ) :
    kakeyaPlanePoint x y (0 : Fin 2) = x := by
  simpa [kakeyaPlanePoint, euclideanOne] using
    (euclideanAppend_castAdd (euclideanOne x) (euclideanOne y)
      (0 : Fin 1))

/-- The second coordinate of the plane vector is its second argument.
See Lutz–Lutz (2018), proof of Theorem 5, planar coordinates. -/
@[simp] theorem kakeyaPlanePoint_one (x y : ℝ) :
    kakeyaPlanePoint x y (1 : Fin 2) = y := by
  simpa [kakeyaPlanePoint, euclideanOne] using
    (euclideanAppend_natAdd (euclideanOne x) (euclideanOne y)
      (0 : Fin 1))

/-- The first coordinate of a plane rational translation is q.
See Lutz–Lutz (2018), proof of Theorem 5, rational translates. -/
@[simp] theorem rationalTranslationVector_planeRationalShift_zero
    (q : ℚ) (k : ℤ) :
    rationalTranslationVector (planeRationalShift q k) (0 : Fin 2) =
      (q : ℝ) := by
  simp [rationalTranslationVector, planeRationalShift]

/-- The second coordinate of a plane rational translation is k.
See Lutz–Lutz (2018), proof of Theorem 5, rational translates. -/
@[simp] theorem rationalTranslationVector_planeRationalShift_one
    (q : ℚ) (k : ℤ) :
    rationalTranslationVector (planeRationalShift q k) (1 : Fin 2) =
      (k : ℝ) := by
  simp [rationalTranslationVector, planeRationalShift]

private theorem euclideanOne_norm_sq (x : ℝ) :
    ‖euclideanOne x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclideanOne, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm in the plane is the sum of squared
coordinates. See Lutz–Lutz (2018), proof of Theorem 5. -/
theorem kakeyaPlanePoint_norm_sq (x y : ℝ) :
    ‖kakeyaPlanePoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simpa [kakeyaPlanePoint, euclideanOne_norm_sq] using
    (euclideanAppend_norm_sq (euclideanOne x) (euclideanOne y))

/-- The positively oriented unit vector of slope m in the plane.
See Lutz–Lutz (2018), proof of Theorem 5. -/
noncomputable def kakeyaDirection (m : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + m ^ 2))⁻¹ • kakeyaPlanePoint 1 m

/-- The horizontal component of the normalized direction is the
reciprocal Euclidean length of (1,m).
See Lutz–Lutz (2018), proof of Theorem 5. -/
@[simp] theorem kakeyaDirection_zero (m : ℝ) :
    kakeyaDirection m (0 : Fin 2) =
      (Real.sqrt (1 + m ^ 2))⁻¹ := by
  simp [kakeyaDirection, smul_eq_mul]

/-- The vertical component of the normalized direction is m times
its horizontal component. See Lutz–Lutz (2018), proof of Theorem 5. -/
@[simp] theorem kakeyaDirection_one (m : ℝ) :
    kakeyaDirection m (1 : Fin 2) =
      (Real.sqrt (1 + m ^ 2))⁻¹ * m := by
  simp [kakeyaDirection, smul_eq_mul]

/-- The direction of slope m has Euclidean norm one for every real m.
See Lutz–Lutz (2018), proof of Theorem 5, unit segments. -/
theorem kakeyaDirection_norm (m : ℝ) :
    ‖kakeyaDirection m‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + m ^ 2) := by
    apply Real.sqrt_pos.2
    positivity
  have hsquared :
      ‖kakeyaPlanePoint 1 m‖ ^ 2 = 1 + m ^ 2 := by
    simpa using kakeyaPlanePoint_norm_sq 1 m
  have hnorm :
      ‖kakeyaPlanePoint 1 m‖ = Real.sqrt (1 + m ^ 2) := by
    calc
      ‖kakeyaPlanePoint 1 m‖ =
          Real.sqrt (‖kakeyaPlanePoint 1 m‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt (1 + m ^ 2) := by rw [hsquared]
  unfold kakeyaDirection
  rw [norm_smul, hnorm, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp [ne_of_gt hpos]

/-- For slopes between zero and one, a unit segment has horizontal
span strictly greater than five eighths.
See Lutz–Lutz (2018), proof of Theorem 5, segment normalization. -/
theorem kakeyaDirection_horizontal_span_gt
    (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    (5 / 8 : ℝ) < kakeyaDirection m (0 : Fin 2) := by
  obtain ⟨hm0, hm1⟩ := Set.mem_Icc.mp hm
  let D : ℝ := Real.sqrt (1 + m ^ 2)
  have hDpos : 0 < D := by
    dsimp [D]
    apply Real.sqrt_pos.2
    positivity
  have hDsq : D ^ 2 = 1 + m ^ 2 := by
    dsimp [D]
    exact Real.sq_sqrt (by positivity)
  have hmsq : m ^ 2 ≤ 1 := by
    have h := mul_nonneg hm0 (sub_nonneg.mpr hm1)
    nlinarith
  have hDsmall : D < (8 / 5 : ℝ) := by
    have hs : D ^ 2 < (8 / 5 : ℝ) ^ 2 := by
      rw [hDsq]
      nlinarith [hmsq]
    exact (sq_lt_sq₀ hDpos.le (by norm_num : (0 : ℝ) ≤ 8 / 5)).mp hs
  have hproduct : D⁻¹ * D = 1 := by
    field_simp [ne_of_gt hDpos]
  have hsmall : (5 / 8 : ℝ) * D < 1 := by
    nlinarith [hDsmall]
  have hinv : (5 / 8 : ℝ) < D⁻¹ := by
    by_contra hn
    have hle : D⁻¹ ≤ (5 / 8 : ℝ) := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_right hle hDpos.le
    linarith
  rw [kakeyaDirection_zero]
  exact hinv

/-- Every planar Kakeya set has, in every slope m in the unit
interval, a rationally translated graph segment
(x, m*x+b) for x in the horizontal half-unit interval and
an intercept b in the unit interval.
See Lutz–Lutz (2018), proof of Theorem 5. -/
theorem exists_normalized_kakeya_segment
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hE : IsPlaneKakeya E)
    (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : ℚ, ∃ k : ℤ, ∃ b : ℝ,
      b ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) →
        kakeyaPlanePoint x (m * x + b) +
          rationalTranslationVector (planeRationalShift q k) ∈ E := by
  obtain ⟨p, hp⟩ := hE (kakeyaDirection m) (kakeyaDirection_norm m)
  let L : ℝ := (Real.sqrt (1 + m ^ 2))⁻¹
  have hL : (5 / 8 : ℝ) < L := by
    dsimp [L]
    simpa only [kakeyaDirection_zero] using
      kakeyaDirection_horizontal_span_gt m hm
  have hLpos : 0 < L :=
    lt_trans (by norm_num : (0 : ℝ) < 5 / 8) hL
  have hLne : L ≠ 0 := ne_of_gt hLpos
  obtain ⟨q, hqa, hqb⟩ :=
    exists_rat_btwn
      (show p (0 : Fin 2) < p (0 : Fin 2) + (1 / 8 : ℝ) by norm_num)
  let raw : ℝ := p (1 : Fin 2) + m * ((q : ℝ) - p (0 : Fin 2))
  let k : ℤ := ⌊raw⌋
  let b : ℝ := raw - (k : ℝ)
  have hb0 : 0 ≤ b := by
    change 0 ≤ raw - (⌊raw⌋ : ℝ)
    linarith [Int.floor_le raw]
  have hb1 : b ≤ 1 := by
    change raw - (⌊raw⌋ : ℝ) ≤ 1
    linarith [Int.lt_floor_add_one raw]
  refine ⟨q, k, b, Set.mem_Icc.mpr ⟨hb0, hb1⟩, ?_⟩
  intro x hx
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  let t : ℝ := (x + (q : ℝ) - p (0 : Fin 2)) / L
  have hnum0 : 0 ≤ x + (q : ℝ) - p (0 : Fin 2) := by
    linarith
  have hnumSmall :
      x + (q : ℝ) - p (0 : Fin 2) < (5 / 8 : ℝ) := by
    linarith
  have hnumL : x + (q : ℝ) - p (0 : Fin 2) < L :=
    hnumSmall.trans hL
  have ht0 : 0 ≤ t := div_nonneg hnum0 hLpos.le
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_iff₀ hLpos).mpr (by simpa using hnumL.le)
  have htL : t * L = x + (q : ℝ) - p (0 : Fin 2) := by
    dsimp [t]
    field_simp [hLne]
  have hpoint :
      kakeyaPlanePoint x (m * x + b) +
        rationalTranslationVector (planeRationalShift q k) =
      p + t • kakeyaDirection m := by
    apply PiLp.ext
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply,
        kakeyaPlanePoint_zero,
        rationalTranslationVector_planeRationalShift_zero,
        kakeyaDirection_zero, smul_eq_mul]
      change x + (q : ℝ) = p (0 : Fin 2) + t * L
      rw [htL]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        kakeyaPlanePoint_one,
        rationalTranslationVector_planeRationalShift_one,
        kakeyaDirection_one, smul_eq_mul]
      change m * x + b + (k : ℝ) =
        p (1 : Fin 2) + t * (L * m)
      have hmul : t * (L * m) = (t * L) * m := by ring
      rw [hmul, htL]
      dsimp [b, raw]
      ring
  rw [hpoint]
  exact hp t (Set.mem_Icc.mpr ⟨ht0, ht1⟩)

end Kolmogorov.PointToSet
