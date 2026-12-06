/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Plane

/-!
# Bounded coordinates for Csörnyei–Stull (arXiv:2508.18228), Theorem 2.1

A rational affine change of physical coordinates induces a rational affine
change on the slope and intercept of each line. Both maps are globally
bi-Lipschitz and preserve incidences. For each bounded chart, the scale
can be chosen so the physical box maps into the half-open unit square
and the dual slopes lie in the half-open interval `[-1,1)`.
-/

namespace Kolmogorov.PointToSet

open scoped NNReal

noncomputable section

private def triangularAffine (A B C D E : ℝ) (p : PlanePoint) : PlanePoint :=
  pt2 (A * p 0 + B) (C * p 0 + D * p 1 + E)

private theorem triangularAffine_zero (A B C D E : ℝ) (p : PlanePoint) :
    triangularAffine A B C D E p 0 = A * p 0 + B := rfl

private theorem triangularAffine_one (A B C D E : ℝ) (p : PlanePoint) :
    triangularAffine A B C D E p 1 = C * p 0 + D * p 1 + E := rfl

private theorem norm_le_sum_abs (p : PlanePoint) : ‖p‖ ≤ |p 0| + |p 1| := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [plane_norm_sq]
  change p 0 ^ 2 + p 1 ^ 2 ≤ _
  nlinarith only [sq_abs (p 0), sq_abs (p 1), mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

private theorem triangularAffine_lipschitz (A B C D E : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (triangularAffine A B C D E) := by
  let F := triangularAffine A B C D E
  refine ⟨⟨|A| + |C| + |D|, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  change dist (F p) (F q) ≤ (|A| + |C| + |D|) * dist p q
  have hcoord (j : Fin 2) : |p j - q j| ≤ dist p q := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p - q) j)
  have hzero : F p 0 - F q 0 = A * (p 0 - q 0) := by
    simp only [F, triangularAffine_zero]
    ring
  have hone : F p 1 - F q 1 = C * (p 0 - q 0) + D * (p 1 - q 1) := by
    simp only [F, triangularAffine_one]
    ring
  have h₀ : |F p 0 - F q 0| ≤ |A| * dist p q := by
    rw [hzero, abs_mul]
    exact mul_le_mul_of_nonneg_left (hcoord 0) (abs_nonneg _)
  have h₁ : |F p 1 - F q 1| ≤ |C| * dist p q + |D| * dist p q := by
    rw [hone]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcoord 0) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg _))
  calc
    dist (F p) (F q) = ‖F p - F q‖ := dist_eq_norm _ _
    _ ≤ |F p 0 - F q 0| + |F p 1 - F q 1| := by
      simpa only [PiLp.sub_apply] using norm_le_sum_abs (F p - F q)
    _ ≤ (|A| + |C| + |D|) * dist p q := by
      simpa only [add_mul, add_assoc] using add_le_add h₀ h₁

private def triangularAffineInv (A B C D E : ℝ) : PlanePoint → PlanePoint :=
  triangularAffine (1 / A) (-B / A) (-C / (D * A)) (1 / D) ((C * B / A - E) / D)

private theorem triangularAffine_inverse (A B C D E : ℝ) (hA : A ≠ 0) (hD : D ≠ 0) :
    Function.LeftInverse (triangularAffineInv A B C D E) (triangularAffine A B C D E) ∧
      Function.RightInverse (triangularAffineInv A B C D E) (triangularAffine A B C D E) := by
  constructor
  · intro p
    apply WithLp.ofLp_injective
    funext j
    fin_cases j
    · change triangularAffineInv A B C D E (triangularAffine A B C D E p) 0 = p 0
      simp only [triangularAffineInv, triangularAffine_zero]
      field_simp [hA]
      ring
    · change triangularAffineInv A B C D E (triangularAffine A B C D E p) 1 = p 1
      simp only [triangularAffineInv, triangularAffine_zero, triangularAffine_one]
      field_simp [hA, hD]
      ring
  · intro p
    apply WithLp.ofLp_injective
    funext j
    fin_cases j
    · change triangularAffine A B C D E (triangularAffineInv A B C D E p) 0 = p 0
      simp only [triangularAffineInv, triangularAffine_zero]
      field_simp [hA]
      ring
    · change triangularAffine A B C D E (triangularAffineInv A B C D E p) 1 = p 1
      simp only [triangularAffineInv, triangularAffine_zero, triangularAffine_one]
      field_simp [hA, hD]
      ring

private theorem triangularAffine_bilipschitz (A B C D E : ℝ)
    (hA : A ≠ 0) (hD : D ≠ 0) :
    ∃ L M : ℝ≥0, LipschitzWith L (triangularAffine A B C D E) ∧
      AntilipschitzWith M (triangularAffine A B C D E) := by
  obtain ⟨L, hL⟩ := triangularAffine_lipschitz A B C D E
  obtain ⟨M, hM⟩ := triangularAffine_lipschitz
    (1 / A) (-B / A) (-C / (D * A)) (1 / D) ((C * B / A - E) / D)
  have hInv := (triangularAffine_inverse A B C D E hA hD).1
  refine ⟨L, M, hL, AntilipschitzWith.of_le_mul_dist ?_⟩
  intro p q
  change LipschitzWith M (triangularAffineInv A B C D E) at hM
  simpa only [hInv p, hInv q] using
    hM.dist_le_mul (triangularAffine A B C D E p) (triangularAffine A B C D E q)

/-- The physical normalization `(x,y) ↦ (u*x+1/2,u²*y+1/2)`. -/
def incidencePhysical (u : ℚ) : PlanePoint → PlanePoint :=
  triangularAffine (u : ℝ) (1 / 2) 0 ((u : ℝ)^2) (1 / 2)

/-- The normalized abscissa uses linear scale `u` and translation `1/2`. -/
@[simp] theorem incidencePhysical_zero (u : ℚ) (p : PlanePoint) :
    incidencePhysical u p 0 = (u : ℝ) * p 0 + 1 / 2 := rfl

/-- The normalized ordinate uses scale `u²` and translation `1/2`. -/
@[simp] theorem incidencePhysical_one (u : ℚ) (p : PlanePoint) :
    incidencePhysical u p 1 = (u : ℝ)^2 * p 1 + 1 / 2 := by
  simp only [incidencePhysical, triangularAffine_one, zero_mul, zero_add]

/-- The induced normalization `(a,b) ↦ (u*a,u²*b+1/2-u*a/2)` on slope and intercept. -/
def incidenceDual (u : ℚ) : PlanePoint → PlanePoint :=
  triangularAffine (u : ℝ) 0 (-(u : ℝ) / 2) ((u : ℝ)^2) (1 / 2)

/-- The normalization multiplies the slope by `u`. -/
@[simp] theorem incidenceDual_zero (u : ℚ) (l : PlanePoint) :
    incidenceDual u l 0 = (u : ℝ) * l 0 := by
  simp only [incidenceDual, triangularAffine_zero, add_zero]

/-- The new intercept includes the correction for the horizontal translation. -/
@[simp] theorem incidenceDual_one (u : ℚ) (l : PlanePoint) :
    incidenceDual u l 1 = (u : ℝ)^2 * l 1 + 1 / 2 - (u : ℝ) * l 0 / 2 := by
  simp only [incidenceDual, triangularAffine_one]
  ring

/-- The physical normalization is globally invertible at every nonzero scale. -/
theorem incidencePhysical_bijective {u : ℚ} (hu : u ≠ 0) :
    Function.Bijective (incidencePhysical u) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  obtain ⟨hLeft, hRight⟩ :=
    triangularAffine_inverse (u : ℝ) (1 / 2) 0 ((u : ℝ)^2) (1 / 2) hu' (pow_ne_zero 2 hu')
  exact ⟨hLeft.injective, hRight.surjective⟩

/-- The slope-intercept normalization is globally invertible at every nonzero scale. -/
theorem incidenceDual_bijective {u : ℚ} (hu : u ≠ 0) :
    Function.Bijective (incidenceDual u) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  obtain ⟨hLeft, hRight⟩ := triangularAffine_inverse
    (u : ℝ) 0 (-(u : ℝ) / 2) ((u : ℝ)^2) (1 / 2) hu' (pow_ne_zero 2 hu')
  exact ⟨hLeft.injective, hRight.surjective⟩

/-- A point lies on a line exactly when their normalized images are incident. -/
theorem incidencePhysical_dual_incidence {u : ℚ} (hu : u ≠ 0) (p l : PlanePoint) :
    incidencePhysical u p 1 = incidenceDual u l 0 * incidencePhysical u p 0 + incidenceDual u l 1
      ↔ p 1 = l 0 * p 0 + l 1 := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  simp only [incidencePhysical_zero, incidencePhysical_one, incidenceDual_zero, incidenceDual_one]
  constructor
  · intro h
    have hprod : (u : ℝ)^2 * (p 1 - (l 0 * p 0 + l 1)) = 0 := by
      calc
        _ = ((u : ℝ)^2 * p 1 + 1 / 2) -
            ((u : ℝ) * l 0 * ((u : ℝ) * p 0 + 1 / 2) +
              ((u : ℝ)^2 * l 1 + 1 / 2 - (u : ℝ) * l 0 / 2)) := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hu'))
  · intro h
    rw [h]
    ring

/-- Every fixed bounded chart admits globally bi-Lipschitz physical and dual
normalizations into the unit physical box and the permitted slope range. -/
theorem incidenceBoundedCoordinates (R : ℝ) (hR : 0 < R) :
    ∃ u : ℚ, 0 < u ∧ ∃ Lf Lfi Lg Lgi : ℝ≥0,
      LipschitzWith Lf (incidencePhysical u) ∧ AntilipschitzWith Lfi (incidencePhysical u) ∧
      LipschitzWith Lg (incidenceDual u) ∧ AntilipschitzWith Lgi (incidenceDual u) ∧
      (∀ p : PlanePoint, (∀ j, |p j| ≤ R) → ∀ j,
        0 ≤ incidencePhysical u p j ∧ incidencePhysical u p j < 1) ∧
      (∀ l : PlanePoint, (∀ j, |l j| ≤ R) →
        -1 ≤ incidenceDual u l 0 ∧ incidenceDual u l 0 < 1) := by
  obtain ⟨u, hu, hsmall⟩ := exists_rat_btwn
    (show (0 : ℝ) < min 1 ((1 / 4) / R) from lt_min (by norm_num) (by positivity))
  have hu' : (u : ℝ) ≠ 0 := hu.ne'
  have huq : 0 < u := by exact_mod_cast hu
  have huone : (u : ℝ) ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hUR : (u : ℝ) * R < 1 / 4 :=
    (lt_div_iff₀ hR).mp (hsmall.trans_le (min_le_right _ _))
  have hUUR : (u : ℝ)^2 * R < 1 / 4 := by
    calc
      (u : ℝ)^2 * R ≤ (u : ℝ) * R := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le huone) hR.le
      _ < 1 / 4 := hUR
  obtain ⟨Lf, Lfi, hLf, hLfi⟩ :=
    triangularAffine_bilipschitz (u : ℝ) (1 / 2) 0 ((u : ℝ)^2) (1 / 2) hu' (pow_ne_zero 2 hu')
  obtain ⟨Lg, Lgi, hLg, hLgi⟩ := triangularAffine_bilipschitz
    (u : ℝ) 0 (-(u : ℝ) / 2) ((u : ℝ)^2) (1 / 2) hu' (pow_ne_zero 2 hu')
  refine ⟨u, huq, Lf, Lfi, Lg, Lgi, hLf, hLfi, hLg, hLgi, ?_, ?_⟩
  · intro p hp j
    have h₀ : |(u : ℝ) * p 0| < 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hu.le]
      exact (mul_le_mul_of_nonneg_left (hp 0) hu.le).trans_lt hUR
    have h₁ : |(u : ℝ)^2 * p 1| < 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u : ℝ))]
      exact (mul_le_mul_of_nonneg_left (hp 1) (sq_nonneg (u : ℝ))).trans_lt hUUR
    fin_cases j
    · change 0 ≤ incidencePhysical u p 0 ∧ incidencePhysical u p 0 < 1
      rw [incidencePhysical_zero]
      obtain ⟨hlo, hhi⟩ := abs_lt.mp h₀
      exact ⟨by linarith, by linarith⟩
    · change 0 ≤ incidencePhysical u p 1 ∧ incidencePhysical u p 1 < 1
      rw [incidencePhysical_one]
      obtain ⟨hlo, hhi⟩ := abs_lt.mp h₁
      exact ⟨by linarith, by linarith⟩
  · intro l hl
    rw [incidenceDual_zero]
    have h : |(u : ℝ) * l 0| < 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hu.le]
      exact (mul_le_mul_of_nonneg_left (hl 0) hu.le).trans_lt hUR
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    exact ⟨by linarith, by linarith⟩

end

end Kolmogorov.PointToSet
