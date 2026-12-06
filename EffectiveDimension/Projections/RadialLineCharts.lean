/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Geometry.DyadicNonconcentration
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Projections.NormalizedDisplacement
import EffectiveDimension.Projections.RationalLineCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joining-line charts and dyadic incidence
Csörnyei–Stull, "Improved bounds for radial projections in the plane",
arXiv:2508.18228v4, §§3–5. Two coordinate charts and both orientations
cover all directions. Bounded pins give bounded intercepts; numerical
chart evaluation uses a positive denominator margin.
-/

namespace Kolmogorov.PointToSet
noncomputable section

/-- Coordinate interchange gives the two bounded joining-line charts.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
def radialChartPoint (t : Bool) (p : PlanePoint) : PlanePoint :=
  if t then lineParameters (p 1) (p 0) else p

/-- Coordinate interchange on dyadic-square addresses.
Csörnyei–Stull, §§3–5, joining-line charts. -/
def radialChartAddress (t : Bool) (Q : DyadicCellAddress) :
    DyadicCellAddress := if t then Q.swap else Q

/-- Each coordinate chart is its own inverse.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem radialChartPoint_involutive (t : Bool) :
    Function.Involutive (radialChartPoint t) := by
  intro p
  cases t with
  | false => rfl
  | true =>
      ext i
      fin_cases i <;> simp [radialChartPoint]

/-- The address change is its own inverse.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem radialChartAddress_involutive (t : Bool) :
    Function.Involutive (radialChartAddress t) := by
  intro Q
  cases t <;> cases Q <;> rfl

/-- Coordinate interchange preserves the Euclidean norm.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem radialChartPoint_norm (t : Bool) (p : PlanePoint) :
    ‖radialChartPoint t p‖ = ‖p‖ := by
  cases t <;> simp [radialChartPoint, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, add_comm]

/-- Coordinate interchange commutes with vector subtraction.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem radialChartPoint_sub (t : Bool) (p x : PlanePoint) :
    radialChartPoint t (x - p) = radialChartPoint t x - radialChartPoint t p := by
  cases t <;> ext i <;> fin_cases i <;> simp [radialChartPoint]

/-- Coordinate interchange commutes with scalar multiplication.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem radialChartPoint_smul (t : Bool) (a : ℝ) (p : PlanePoint) :
    radialChartPoint t (a • p) = a • radialChartPoint t p := by
  cases t <;> ext i <;> fin_cases i <;> simp [radialChartPoint]

/-- Coordinate interchange preserves distances.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem radialChartPoint_dist (t : Bool) (p x : PlanePoint) :
    dist (radialChartPoint t x) (radialChartPoint t p) = dist x p := by
  rw [dist_eq_norm, ← radialChartPoint_sub, radialChartPoint_norm, dist_eq_norm]

/-- The slope in a supplied coordinate chart.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
def radialChartSlope (t : Bool) (p x : PlanePoint) : ℝ :=
  ((radialChartPoint t x) 1 - (radialChartPoint t p) 1) /
    ((radialChartPoint t x) 0 - (radialChartPoint t p) 0)

/-- The intercept of the chart line of slope a through the pin.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
def radialChartIntercept (t : Bool) (p : PlanePoint) (a : ℝ) : ℝ :=
  (radialChartPoint t p) 1 - a * (radialChartPoint t p) 0

/-- The slope/intercept point of a joining line in a supplied chart.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
def radialJoiningParameters (t : Bool) (p x : PlanePoint) : PlanePoint :=
  lineParameters (radialChartSlope t p x)
    (radialChartIntercept t p (radialChartSlope t p x))

/-- The chart parameters describe the joining line when its horizontal
displacement is nonzero. Csörnyei–Stull, §§3–5. -/
theorem radialChart_joining (t : Bool) (p x : PlanePoint)
    (h : (radialChartPoint t x) 0 ≠ (radialChartPoint t p) 0) :
    (radialChartPoint t x) 1 =
      radialChartSlope t p x * (radialChartPoint t x) 0 +
        radialChartIntercept t p (radialChartSlope t p x) := by
  have hm : radialChartSlope t p x *
      ((radialChartPoint t x) 0 - (radialChartPoint t p) 0) =
      (radialChartPoint t x) 1 - (radialChartPoint t p) 1 := by
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  unfold radialChartIntercept
  nlinarith only [hm]

/-- Two transposed charts of slopes in [-1,1] cover every joining line.
Csörnyei–Stull, §§3–5, all-direction line parametrisation. -/
theorem radialChartSlope_cover (p x : PlanePoint) (hx : x ≠ p) :
    ∃ t : Bool, (radialChartPoint t x) 0 ≠ (radialChartPoint t p) 0 ∧
      |radialChartSlope t p x| ≤ 1 := by
  by_cases h : |x 1 - p 1| ≤ |x 0 - p 0|
  · have h0 : x 0 ≠ p 0 := by
      intro he
      have h1 : x 1 = p 1 := by
        have hz : |x 1 - p 1| = 0 :=
          le_antisymm (by simpa [he] using h) (abs_nonneg _)
        exact sub_eq_zero.mp (abs_eq_zero.mp hz)
      apply hx
      ext i
      fin_cases i <;> assumption
    refine ⟨false, by simpa [radialChartPoint] using h0, ?_⟩
    simpa [radialChartSlope, radialChartPoint, abs_div] using
      (div_le_one (abs_pos.mpr (sub_ne_zero.mpr h0))).mpr h
  · have hlt : |x 0 - p 0| < |x 1 - p 1| := lt_of_not_ge h
    have h1 : x 1 ≠ p 1 :=
      sub_ne_zero.mp (abs_pos.mp ((abs_nonneg _).trans_lt hlt))
    refine ⟨true, by simpa [radialChartPoint] using h1, ?_⟩
    simpa [radialChartSlope, radialChartPoint, abs_div] using
      (div_le_one (abs_pos.mpr (sub_ne_zero.mpr h1))).mpr hlt.le

/-- A bounded pin and bounded slope give an intercept bound of 2R.
Csörnyei–Stull, §§3–5, bounded joining-line charts. -/
theorem radialChartIntercept_bound (R : ℝ) (t : Bool) (p : PlanePoint)
    (hp : |(radialChartPoint t p) 0| ≤ R ∧
      |(radialChartPoint t p) 1| ≤ R) (a : ℝ) (ha : |a| ≤ 1) :
    |radialChartIntercept t p a| ≤ 2 * R := by
  have hm : |a * (radialChartPoint t p) 0| ≤ R := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
      (by simpa only [one_mul] using hp.1)
  unfold radialChartIntercept
  calc
    _ ≤ |(radialChartPoint t p) 1| + |a * (radialChartPoint t p) 0| :=
      abs_sub _ _
    _ ≤ R + R := add_le_add hp.2 hm
    _ = 2 * R := by ring

/-- The joining parameter lies in the fixed rectangle [-1,1] × [-2R,2R].
Csörnyei–Stull, §§3–5, bounded line parametrisation. -/
theorem radialJoiningParameters_cover (R : ℝ) (p : PlanePoint)
    (hp : |p 0| ≤ R ∧ |p 1| ≤ R) (x : PlanePoint) (hx : x ≠ p) :
    ∃ t : Bool, (radialChartPoint t x) 0 ≠ (radialChartPoint t p) 0 ∧
      |radialJoiningParameters t p x 0| ≤ 1 ∧
      |radialJoiningParameters t p x 1| ≤ 2 * R := by
  obtain ⟨t, ht, ha⟩ := radialChartSlope_cover p x hx
  have hp' : |(radialChartPoint t p) 0| ≤ R ∧
      |(radialChartPoint t p) 1| ≤ R := by
    cases t <;> simpa [radialChartPoint, and_comm] using hp
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [radialJoiningParameters, lineParameters_zero] using ha
  · simpa only [radialJoiningParameters, lineParameters_one] using
      radialChartIntercept_bound R t p hp' (radialChartSlope t p x) ha

private theorem radialSlopeVector_norm_ge (a : ℝ) :
    1 ≤ ‖lineParameters 1 a‖ := by
  simpa only [lineParameters_zero, norm_one] using
    (PiLp.norm_apply_le (lineParameters 1 a) (0 : Fin 2))

private theorem radialSlopeVector_ne_zero (a : ℝ) :
    lineParameters 1 a ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (radialSlopeVector_norm_ge a))

private theorem radialSlopeVector_norm_sub (a b : ℝ) :
    ‖lineParameters 1 a - lineParameters 1 b‖ = |a - b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- The unit direction oriented toward increasing first coordinate.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
def radialSlopeDirection (a : ℝ) : PlanePoint :=
  ‖lineParameters 1 a‖⁻¹ • lineParameters 1 a

/-- The first coordinate of the slope direction.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
@[simp] theorem radialSlopeDirection_zero (a : ℝ) :
    radialSlopeDirection a 0 = ‖lineParameters 1 a‖⁻¹ := by
  simp only [radialSlopeDirection, PiLp.smul_apply, smul_eq_mul,
    lineParameters_zero, mul_one]

/-- The second coordinate of the slope direction.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
@[simp] theorem radialSlopeDirection_one (a : ℝ) :
    radialSlopeDirection a 1 = ‖lineParameters 1 a‖⁻¹ * a := by
  simp only [radialSlopeDirection, PiLp.smul_apply, smul_eq_mul, lineParameters_one]

/-- The slope direction has Euclidean norm one.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_unit (a : ℝ) : ‖radialSlopeDirection a‖ = 1 := by
  rw [radialSlopeDirection, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg (lineParameters 1 a))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (radialSlopeVector_ne_zero a))

/-- Slope-to-direction conversion is globally two-Lipschitz.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_lipschitz :
    LipschitzWith 2 radialSlopeDirection := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, Real.dist_eq]
  have h := normalize_sub_le
    (radialSlopeVector_ne_zero a) (radialSlopeVector_ne_zero b)
  rw [radialSlopeVector_norm_sub] at h
  change ‖radialSlopeDirection a - radialSlopeDirection b‖ ≤ 2 * |a - b|
  refine h.trans ?_
  simpa only [div_one] using
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * |a - b|)
      (by norm_num : (0 : ℝ) < 1) (radialSlopeVector_norm_ge b))

/-- Taking the coordinate ratio recovers the slope.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_slope (a : ℝ) :
    radialSlopeDirection a 1 / radialSlopeDirection a 0 = a := by
  rw [radialSlopeDirection_zero, radialSlopeDirection_one]
  have hn := norm_ne_zero_iff.mpr (radialSlopeVector_ne_zero a)
  field_simp [hn]

private theorem radialSlopeDirection_zero_ge {a : ℝ} (ha : |a| ≤ 1) :
    (1 / 2 : ℝ) ≤ radialSlopeDirection a 0 := by
  have hs : ‖lineParameters 1 a‖ ^ 2 = 1 + a ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hsq : a ^ 2 ≤ 1 := by
    have h := mul_le_mul ha ha (abs_nonneg a) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [h, sq_abs a]
  have hnorm : ‖lineParameters 1 a‖ ≤ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    nlinarith only [hs, hsq]
  have hn := norm_ne_zero_iff.mpr (radialSlopeVector_ne_zero a)
  have h := mul_le_mul_of_nonneg_right hnorm
    (inv_nonneg.mpr (norm_nonneg (lineParameters 1 a)))
  rw [mul_inv_cancel₀ hn] at h
  rw [radialSlopeDirection_zero]
  linarith only [h]

/-- On slopes in [-1,1], direction distance controls slope distance with
constant four. Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_inverse_bound {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 4 * dist (radialSlopeDirection a) (radialSlopeDirection b) := by
  have hcoord (j : Fin 2) :
      |radialSlopeDirection a j - radialSlopeDirection b j| ≤
        dist (radialSlopeDirection a) (radialSlopeDirection b) := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (radialSlopeDirection a - radialSlopeDirection b) j)
  have hratio (t : ℝ) :
      radialSlopeDirection t 1 = t * radialSlopeDirection t 0 := by
    rw [radialSlopeDirection_zero, radialSlopeDirection_one]
    ring
  have hz := radialSlopeDirection_zero_ge ha
  have hp : 0 ≤ radialSlopeDirection a 0 := by linarith only [hz]
  have hid : (a - b) * radialSlopeDirection a 0 =
      (radialSlopeDirection a 1 - radialSlopeDirection b 1) +
        b * (radialSlopeDirection b 0 - radialSlopeDirection a 0) := by
    rw [hratio a, hratio b]
    ring
  have hmul : |b| * |radialSlopeDirection a 0 - radialSlopeDirection b 0| ≤
      dist (radialSlopeDirection a) (radialSlopeDirection b) := by
    calc
      _ ≤ 1 * |radialSlopeDirection a 0 - radialSlopeDirection b 0| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hcoord 0
  have hstep : |a - b| * radialSlopeDirection a 0 ≤
      2 * dist (radialSlopeDirection a) (radialSlopeDirection b) := by
    calc
      _ = |(a - b) * radialSlopeDirection a 0| := by
        rw [abs_mul, abs_of_nonneg hp]
      _ = |(radialSlopeDirection a 1 - radialSlopeDirection b 1) +
          b * (radialSlopeDirection b 0 - radialSlopeDirection a 0)| :=
        congrArg abs hid
      _ ≤ |radialSlopeDirection a 1 - radialSlopeDirection b 1| +
          |b * (radialSlopeDirection b 0 - radialSlopeDirection a 0)| :=
        abs_add_le _ _
      _ = |radialSlopeDirection a 1 - radialSlopeDirection b 1| +
          |b| * |radialSlopeDirection a 0 - radialSlopeDirection b 0| := by
        rw [abs_mul, abs_sub_comm (radialSlopeDirection b 0)
          (radialSlopeDirection a 0)]
      _ ≤ _ := by linarith only [hcoord 1, hmul]
  have hlower := mul_le_mul_of_nonneg_left hz (abs_nonneg (a - b))
  linarith only [hlower, hstep]

/-- The inverse coordinate ratio is four-Lipschitz on the compact slope
arc. Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_inverse_lipschitz :
    LipschitzOnWith 4 (fun v : PlanePoint => v 1 / v 0)
      (radialSlopeDirection '' Set.Icc (-1) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
  rw [Real.dist_eq, radialSlopeDirection_slope, radialSlopeDirection_slope]
  simpa using radialSlopeDirection_inverse_bound (abs_le.mpr ha) (abs_le.mpr hb)

/-- The bounded slope arc is compact.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_isCompact :
    IsCompact (radialSlopeDirection '' Set.Icc (-1) 1) :=
  isCompact_Icc.image radialSlopeDirection_lipschitz.continuous

/-- Slope/intercept parameters map two-Lipschitzly to directions.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialLineDirection_lipschitz :
    LipschitzWith 2 (fun z : PlanePoint => radialSlopeDirection (z 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hcoord : dist (z 0) (w 0) ≤ dist z w := by
    simpa only [Real.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (z - w) (0 : Fin 2))
  exact (radialSlopeDirection_lipschitz.dist_le_mul (z 0) (w 0)).trans
    (mul_le_mul_of_nonneg_left hcoord (by norm_num))

/-- Positive horizontal displacement has the positive slope-chart direction.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_normalize_pos (v : PlanePoint) (hv : 0 < v 0) :
    ‖v‖⁻¹ • v = radialSlopeDirection (v 1 / v 0) := by
  have hfactor : v = (v 0) • lineParameters 1 (v 1 / v 0) := by
    have hzero :
        (lineParameters 1 (v 1 / v 0)).ofLp (0 : Fin 2) = 1 := by
      simp
    have hone :
        (lineParameters 1 (v 1 / v 0)).ofLp (1 : Fin 2) =
          v 1 / v 0 := by
      simp
    apply PiLp.ext
    intro j
    fin_cases j
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change v 0 = v 0 * (lineParameters 1 (v 1 / v 0)).ofLp (0 : Fin 2)
      rw [hzero]
      ring
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change v 1 = v 0 * (lineParameters 1 (v 1 / v 0)).ofLp (1 : Fin 2)
      rw [hone]
      field_simp [hv.ne']
  calc
    ‖v‖⁻¹ • v =
        ‖(v 0) • lineParameters 1 (v 1 / v 0)‖⁻¹ •
          ((v 0) • lineParameters 1 (v 1 / v 0)) :=
      congrArg (fun w : PlanePoint => ‖w‖⁻¹ • w) hfactor
    _ = radialSlopeDirection (v 1 / v 0) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv, smul_smul]
      unfold radialSlopeDirection
      congr 1
      have hn := norm_ne_zero_iff.mpr (radialSlopeVector_ne_zero (v 1 / v 0))
      field_simp [hv.ne', hn]

/-- Negative horizontal displacement has the opposite slope-chart direction.
Csörnyei–Stull, §§3–5, joining-line parametrisation. -/
theorem radialSlopeDirection_normalize_neg (v : PlanePoint) (hv : v 0 < 0) :
    ‖v‖⁻¹ • v = -radialSlopeDirection (v 1 / v 0) := by
  have h := radialSlopeDirection_normalize_pos (-v)
    (by simpa only [PiLp.neg_apply] using neg_pos.mpr hv)
  simpa only [norm_neg, smul_neg, neg_neg, PiLp.neg_apply, neg_div_neg_eq] using
    congrArg (fun w : PlanePoint => -w) h

/-- Both orientations of both coordinate charts are two-Lipschitz.
Csörnyei–Stull, §§3–5, all-direction joining-line charts. -/
theorem radialChartDirection_lipschitz (t neg : Bool) :
    LipschitzWith 2 (fun a : ℝ =>
      radialChartPoint t (if neg then -radialSlopeDirection a else radialSlopeDirection a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  cases neg <;> simpa [radialChartPoint_dist] using
    radialSlopeDirection_lipschitz.dist_le_mul a b

/-- The two charts and their two orientations cover every radial direction,
using the existing pinned-direction convention. Csörnyei–Stull, §§3–5. -/
theorem pinnedRadialDirection_chart_cover (p x : PlanePoint) (hx : x ≠ p) :
    ∃ t : Bool, |radialChartSlope t p x| ≤ 1 ∧
      (radialChartPoint t (pinnedRadialDirection p x) =
        radialSlopeDirection (radialChartSlope t p x) ∨
       radialChartPoint t (pinnedRadialDirection p x) =
        -radialSlopeDirection (radialChartSlope t p x)) := by
  obtain ⟨t, ht, ha⟩ := radialChartSlope_cover p x hx
  have hn : ‖radialChartPoint t x - radialChartPoint t p‖ = ‖x - p‖ := by
    rw [← radialChartPoint_sub, radialChartPoint_norm]
  have he : radialChartPoint t (pinnedRadialDirection p x) =
      ‖radialChartPoint t x - radialChartPoint t p‖⁻¹ •
        (radialChartPoint t x - radialChartPoint t p) := by
    simp only [pinnedRadialDirection, radialChartPoint_smul, radialChartPoint_sub, hn]
  have h0 : (radialChartPoint t x - radialChartPoint t p) 0 ≠ 0 :=
    sub_ne_zero.mpr ht
  refine ⟨t, ha, ?_⟩
  rw [he]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right
    simpa only [radialChartSlope, PiLp.sub_apply] using
      radialSlopeDirection_normalize_neg
        (radialChartPoint t x - radialChartPoint t p) hneg
  · left
    simpa only [radialChartSlope, PiLp.sub_apply] using
      radialSlopeDirection_normalize_pos
        (radialChartPoint t x - radialChartPoint t p) hpos

/-- Coordinate interchange preserves the dyadic scale exactly.
Csörnyei–Stull, §§3–5, joining-line charts. -/
theorem dyadicPointLabel_radialChartPoint (t : Bool) (k : ℕ) (p : PlanePoint) :
    dyadicPointLabel k (radialChartPoint t p) =
      radialChartAddress t (dyadicPointLabel k p) := by
  cases t <;>
    simp [radialChartPoint, radialChartAddress, dyadicPointLabel,
      FrostmanDyadic.label, FrostmanDyadic.coord]

/-- Each half-open square maps to exactly one same-scale square.
Csörnyei–Stull, §§3–5, chart comparison with multiplicity one. -/
theorem radialChartPoint_mem_dyadicPointCell_iff (t : Bool) (k : ℕ)
    (Q : DyadicCellAddress) (p : PlanePoint) :
    radialChartPoint t p ∈ dyadicPointCell k (radialChartAddress t Q) ↔
      p ∈ dyadicPointCell k Q := by
  change dyadicPointLabel k (radialChartPoint t p) =
    radialChartAddress t Q ↔ dyadicPointLabel k p = Q
  rw [dyadicPointLabel_radialChartPoint]
  exact (radialChartAddress_involutive t).injective.eq_iff

/-- Coordinate interchange has no dyadic cardinality loss.
Csörnyei–Stull, §§3–5, bounded chart comparison. -/
theorem card_radialChartAddress_image (t : Bool) (P : Finset DyadicCellAddress) :
    (P.image (radialChartAddress t)).card = P.card :=
  Finset.card_image_of_injective P (radialChartAddress_involutive t).injective

/-- Coordinate interchange preserves the bounding box of whole cells.
Csörnyei–Stull, §§3–5, bounded joining-line charts. -/
theorem boundedDyadicPointFamily_radialChart (R : ℝ) (t : Bool)
    (k : ℕ) (P : Finset DyadicCellAddress)
    (hP : IsBoundedDyadicPointFamily k R P) :
    IsBoundedDyadicPointFamily k R (P.image (radialChartAddress t)) := by
  intro Q hQ p hp
  obtain ⟨S, hS, hSQ⟩ := Finset.mem_image.mp hQ
  have hp' : radialChartPoint t p ∈ dyadicPointCell k S := by
    apply (radialChartPoint_mem_dyadicPointCell_iff t k S
      (radialChartPoint t p)).mp
    simpa only [(radialChartPoint_involutive t) p, hSQ] using hp
  have hb := hP S hS (radialChartPoint t p) hp'
  cases t <;> simpa [radialChartPoint, and_comm] using hb

/-- A cell meeting a chart line lies in its vertical strip of half-width
2 times the dyadic side; transposition incurs no additional loss.
Csörnyei–Stull, §§3–5, joining-line dyadic coverage. -/
theorem dyadicPointCell_subset_radialSlopeStrip (t : Bool)
    (a b : ℝ) (ha : |a| ≤ 1) (k : ℕ) (Q : DyadicCellAddress)
    (hmeet : ∃ p ∈ dyadicPointCell k Q,
      (radialChartPoint t p) 1 = a * (radialChartPoint t p) 0 + b) :
    dyadicPointCell k Q ⊆ (radialChartPoint t) ⁻¹'
      dyadicSlopeStrip a b (2 * FrostmanDyadic.side k) := by
  obtain ⟨p, hp, hline⟩ := hmeet
  have h := dyadicPointCell_subset_slopeStrip k (radialChartAddress t Q)
    a b ha ⟨radialChartPoint t p,
      (radialChartPoint_mem_dyadicPointCell_iff t k Q p).mpr hp, hline⟩
  intro z hz
  exact h ((radialChartPoint_mem_dyadicPointCell_iff t k Q z).mpr hz)

/-- Cells meeting a vertical line are covered in the transposed chart.
Csörnyei–Stull, §§3–5, vertical-line coverage. -/
theorem dyadicPointCell_subset_verticalStrip (b : ℝ) (k : ℕ)
    (Q : DyadicCellAddress)
    (hmeet : ∃ p ∈ dyadicPointCell k Q, p 0 = b) :
    dyadicPointCell k Q ⊆
      {p : PlanePoint | |p 0 - b| ≤ 2 * FrostmanDyadic.side k} := by
  have hm : ∃ p ∈ dyadicPointCell k Q,
      (radialChartPoint true p) 1 =
        (0 : ℝ) * (radialChartPoint true p) 0 + b := by
    simpa [radialChartPoint] using hmeet
  have h := dyadicPointCell_subset_radialSlopeStrip true 0 b
    (by norm_num) k Q hm
  simpa [Set.preimage, radialChartPoint, dyadicSlopeStrip] using h

/-- The rational-rectangle preimage of the joining parameters, on the
nonvertical domain of the chosen chart. Csörnyei–Stull, §§3–5. -/
def radialChartRectangleTargets (t : Bool) (p : PlanePoint)
    (l u b0 b1 : ℚ) : Set PlanePoint :=
  {x | (radialChartPoint t x) 0 ≠ (radialChartPoint t p) 0 ∧
    (l : ℝ) ≤ radialChartSlope t p x ∧ radialChartSlope t p x ≤ (u : ℝ) ∧
    (b0 : ℝ) ≤ radialChartIntercept t p (radialChartSlope t p x) ∧
    radialChartIntercept t p (radialChartSlope t p x) ≤ (b1 : ℝ)}

/-- Target cells met by a chart line through the pin with slope in a
rational interval. Csörnyei–Stull, §§3–5, incident cell families. -/
def radialChartIncidentCells (t : Bool) (p : PlanePoint)
    (l u : ℚ) (k : ℕ) (P : Finset DyadicCellAddress) :
    Finset DyadicCellAddress := by
  classical
  exact P.filter (fun Q => ∃ x ∈ dyadicPointCell k Q, ∃ a : ℝ,
    (l : ℝ) ≤ a ∧ a ≤ (u : ℝ) ∧
    (radialChartPoint t x) 1 =
      a * (radialChartPoint t x) 0 + radialChartIntercept t p a)

/-- A target cover restricts to an incident-cell cover of its joining-line
rectangle preimage. Csörnyei–Stull, §§3–5, joining-line coverage. -/
theorem radialChartRectangleTargets_cover (t : Bool) (p : PlanePoint)
    (l u b0 b1 : ℚ) (k : ℕ) (P : Finset DyadicCellAddress)
    (E : Set PlanePoint) (hE : E ⊆ ⋃ Q ∈ P, dyadicPointCell k Q) :
    E ∩ radialChartRectangleTargets t p l u b0 b1 ⊆
      ⋃ Q ∈ radialChartIncidentCells t p l u k P, dyadicPointCell k Q := by
  classical
  rintro x ⟨hxE, ht, hal, hau, _, _⟩
  obtain ⟨Q, hQ⟩ := Set.mem_iUnion.mp (hE hxE)
  obtain ⟨hQP, hxQ⟩ := Set.mem_iUnion.mp hQ
  refine Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨?_, hxQ⟩⟩
  exact Finset.mem_filter.mpr
    ⟨hQP, x, hxQ, radialChartSlope t p x, hal, hau, radialChart_joining t p x ht⟩

/-- Restricting to incident cells preserves the bound on whole cells.
Csörnyei–Stull, §§3–5, normalized incident families. -/
theorem boundedDyadicPointFamily_radialIncident (R : ℝ) (t : Bool)
    (p : PlanePoint) (l u : ℚ) (k : ℕ) (P : Finset DyadicCellAddress)
    (hP : IsBoundedDyadicPointFamily k R P) :
    IsBoundedDyadicPointFamily k R (radialChartIncidentCells t p l u k P) := by
  classical
  intro Q hQ x hx
  exact hP Q (Finset.mem_filter.mp hQ).1 x hx

/-- Bounded incident families have intercept bound 2R and strip half-width
twice the dyadic side, with constants fixed before scale and family.
Csörnyei–Stull, §§3–5, bounded incident configurations. -/
theorem radialChartIncidentCells_spec (R : ℝ) (t : Bool)
    (p : PlanePoint) (l u : ℚ)
    (hp : |(radialChartPoint t p) 0| ≤ R ∧
      |(radialChartPoint t p) 1| ≤ R)
    (hl : (-1 : ℝ) ≤ (l : ℝ)) (hu : (u : ℝ) ≤ 1)
    (k : ℕ) (P : Finset DyadicCellAddress)
    (hP : IsBoundedDyadicPointFamily k R P) :
    IsBoundedDyadicPointFamily k R (radialChartIncidentCells t p l u k P) ∧
    ∀ Q ∈ radialChartIncidentCells t p l u k P,
      ∃ a : ℝ, (l : ℝ) ≤ a ∧ a ≤ (u : ℝ) ∧
        |radialChartIntercept t p a| ≤ 2 * R ∧
        dyadicPointCell k Q ⊆ (radialChartPoint t) ⁻¹'
          dyadicSlopeStrip a (radialChartIntercept t p a)
            (2 * FrostmanDyadic.side k) := by
  classical
  refine ⟨boundedDyadicPointFamily_radialIncident R t p l u k P hP, ?_⟩
  intro Q hQ
  obtain ⟨_, x, hx, a, hal, hau, hline⟩ := Finset.mem_filter.mp hQ
  have ha : |a| ≤ 1 := abs_le.mpr ⟨hl.trans hal, hau.trans hu⟩
  exact ⟨a, hal, hau, radialChartIntercept_bound R t p hp a ha,
    dyadicPointCell_subset_radialSlopeStrip t a (radialChartIntercept t p a)
      ha k Q ⟨x, hx, hline⟩⟩

/-- Rational slope and intercept in a supplied coordinate chart.
Csörnyei–Stull, §§3–5, joining-line parameters. -/
def rationalRadialLineParameters (z : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ × ℚ :=
  ((z.2.2 - z.1.2) / (z.2.1 - z.1.1),
    z.1.2 - ((z.2.2 - z.1.2) / (z.2.1 - z.1.1)) * z.1.1)

/-- The rational joining-line chart is computable on finite rational data.
Csörnyei–Stull, §§3–5, joining-line parameters. -/
theorem rationalRadialLineParameters_computable :
    Computable rationalRadialLineParameters := by
  have hp := (Computable.fst : Computable
    (fun z : (ℚ × ℚ) × (ℚ × ℚ) => z.1))
  have hx := (Computable.snd : Computable
    (fun z : (ℚ × ℚ) × (ℚ × ℚ) => z.2))
  have hp0 := (Computable.fst : Computable (fun z : ℚ × ℚ => z.1)).comp hp
  have hp1 := (Computable.snd : Computable (fun z : ℚ × ℚ => z.2)).comp hp
  have hx0 := (Computable.fst : Computable (fun z : ℚ × ℚ => z.1)).comp hx
  have hx1 := (Computable.snd : Computable (fun z : ℚ × ℚ => z.2)).comp hx
  have hd := computable₂_ratSub.comp hx0 hp0
  have hn := computable₂_ratSub.comp hx1 hp1
  have hi := positiveRatRecip_computable.comp (computable₂_ratMul.comp hd hd)
  have ha := computable₂_ratMul.comp (computable₂_ratMul.comp hn hd) hi
  have hb := computable₂_ratSub.comp hp1 (computable₂_ratMul.comp ha hp0)
  have h := ha.pair hb
  exact h.of_eq fun z => by
    have heq : (z.2.2 - z.1.2) * (z.2.1 - z.1.1) *
        positiveRatRecip ((z.2.1 - z.1.1) * (z.2.1 - z.1.1)) =
        (z.2.2 - z.1.2) / (z.2.1 - z.1.1) := by
      by_cases hd0 : z.2.1 - z.1.1 = 0
      · simp [hd0]
      · rw [positiveRatRecip_eq_inv (mul_self_pos.mpr hd0)]
        field_simp [hd0]
    simp only [rationalRadialLineParameters, heq]

/-- Casting the rational chart gives the real slope and intercept.
Csörnyei–Stull, §§3–5, joining-line parameters. -/
theorem rationalRadialLineParameters_cast (p x : ℚ × ℚ) :
    ((rationalRadialLineParameters (p, x)).1 : ℝ) =
        radialChartSlope false (lineParameters (p.1 : ℝ) (p.2 : ℝ))
          (lineParameters (x.1 : ℝ) (x.2 : ℝ)) ∧
      ((rationalRadialLineParameters (p, x)).2 : ℝ) =
        radialChartIntercept false (lineParameters (p.1 : ℝ) (p.2 : ℝ))
          (radialChartSlope false (lineParameters (p.1 : ℝ) (p.2 : ℝ))
            (lineParameters (x.1 : ℝ) (x.2 : ℝ))) := by
  simp [rationalRadialLineParameters, radialChartSlope,
    radialChartIntercept, radialChartPoint]

/-- A small denominator error preserves half of a fixed positive margin.
Csörnyei–Stull, §§3–5, computable joining-line charts. -/
theorem radialChartDenominator_error (ρ : ℝ) (hρ : 0 < ρ) {v v' ε : ℝ}
    (hv : ρ ≤ |v|) (hε : ε ≤ ρ / 2) (he : |v' - v| ≤ ε) :
    ρ / 2 ≤ |v'| ∧ v' ≠ 0 := by
  have ht : |v| ≤ |v'| + |v' - v| := by
    calc
      |v| = |v' - (v' - v)| := by congr 1; ring
      _ ≤ |v'| + |v' - v| := abs_sub _ _
  have hm : ρ / 2 ≤ |v'| := by linarith only [hv, hε, he, ht]
  exact ⟨hm, abs_pos.mp ((half_pos hρ).trans_le hm)⟩

/-- A joining quotient has an explicit modulus on a denominator-separated
bounded slope chart. Csörnyei–Stull, §§3–5, joining-line parameters. -/
theorem radialChartQuotient_error (ρ M : ℝ) (hρ : 0 < ρ)
    {u v u' v' ε : ℝ} (hv : ρ ≤ |v|) (hv' : v' ≠ 0)
    (hM : |u' / v'| ≤ M) (hu : |u - u'| ≤ ε)
    (hvv : |v - v'| ≤ ε) :
    |u / v - u' / v'| ≤ (1 + M) / ρ * ε := by
  have hv0 : v ≠ 0 := abs_pos.mp (hρ.trans_le hv)
  have hε : 0 ≤ ε := (abs_nonneg _).trans hu
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have heq : u / v - u' / v' =
      ((u - u') - (u' / v') * (v - v')) / v := by
    field_simp [hv0, hv']; ring
  have hnum : |(u - u') - (u' / v') * (v - v')| ≤ (1 + M) * ε := by
    calc
      _ ≤ |u - u'| + |(u' / v') * (v - v')| := abs_sub _ _
      _ = |u - u'| + |u' / v'| * |v - v'| := by rw [abs_mul]
      _ ≤ ε + M * ε :=
        add_le_add hu (mul_le_mul hM hvv (abs_nonneg _) hM0)
      _ = (1 + M) * ε := by ring
  rw [heq, abs_div]
  calc
    _ ≤ ((1 + M) * ε) / |v| :=
      div_le_div_of_nonneg_right hnum (abs_nonneg v)
    _ ≤ ((1 + M) * ε) / ρ :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by linarith only [hM0]) hε) hρ hv
    _ = (1 + M) / ρ * ε := by ring

/-- The intercept error is controlled by coordinate and slope errors.
Csörnyei–Stull, §§3–5, computable joining-line charts. -/
theorem radialLineIntercept_error (R M : ℝ) {s t s' t' a a' ε η : ℝ}
    (hs' : |s'| ≤ R) (ha : |a| ≤ M)
    (hs : |s - s'| ≤ ε) (ht : |t - t'| ≤ ε) (haa : |a - a'| ≤ η) :
    |(t - a * s) - (t' - a' * s')| ≤ (1 + M) * ε + R * η := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have hη : 0 ≤ η := (abs_nonneg (a - a')).trans haa
  calc
    _ = |((t - t') - a * (s - s')) - (a - a') * s'| := by
      congr 1
      ring
    _ ≤ |(t - t') - a * (s - s')| + |(a - a') * s'| := abs_sub _ _
    _ ≤ (|t - t'| + |a * (s - s')|) + |(a - a') * s'| :=
      add_le_add (abs_sub _ _) le_rfl
    _ = |t - t'| + |a| * |s - s'| + |a - a'| * |s'| := by
      simp only [abs_mul]
    _ ≤ ε + M * ε + η * R :=
      add_le_add
        (add_le_add ht (mul_le_mul ha hs (abs_nonneg _) hM))
        (mul_le_mul haa hs' (abs_nonneg _) hη)
    _ = (1 + M) * ε + R * η := by ring

end

end Kolmogorov.PointToSet

