/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialSeparatedSupport

/-!
# Transport of finite radial weights

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 5.3. The fixed similarity into the interior
and the signed slope chart transport the weights and preserve the
radial direction up to a signed coordinate permutation.
-/

namespace Kolmogorov.PointToSet

open Finset
open scoped Classical

/-- Shrink the closed unit square into the interior of the same square. -/
noncomputable def radialInteriorEquiv : PlanePoint ≃ PlanePoint where
  toFun x := lineParameters (x 0 / 2 + 1 / 4) (x 1 / 2 + 1 / 4)
  invFun z := lineParameters (2 * (z 0 - 1 / 4)) (2 * (z 1 - 1 / 4))
  left_inv := by
    intro x
    ext i
    fin_cases i
    · change 2 * (x 0 / 2 + 1 / 4 - 1 / 4) = x 0
      ring
    · change 2 * (x 1 / 2 + 1 / 4 - 1 / 4) = x 1
      ring
  right_inv := by
    intro x
    ext i
    fin_cases i
    · change 2 * (x 0 - 1 / 4) / 2 + 1 / 4 = x 0
      ring
    · change 2 * (x 1 - 1 / 4) / 2 + 1 / 4 = x 1
      ring

theorem radialInteriorEquiv_mem_interior {x : PlanePoint}
    (h : 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) :
    0 < radialInteriorEquiv x 0 ∧ radialInteriorEquiv x 0 < 1 ∧
      0 < radialInteriorEquiv x 1 ∧ radialInteriorEquiv x 1 < 1 := by
  obtain ⟨h0, h0', h1, h1'⟩ := h
  change 0 < x 0 / 2 + 1 / 4 ∧ x 0 / 2 + 1 / 4 < 1 ∧
    0 < x 1 / 2 + 1 / 4 ∧ x 1 / 2 + 1 / 4 < 1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem radialInteriorEquiv_sub (x y : PlanePoint) :
    radialInteriorEquiv y - radialInteriorEquiv x = (1 / 2 : ℝ) • (y - x) := by
  ext i
  fin_cases i
  · change y 0 / 2 + 1 / 4 - (x 0 / 2 + 1 / 4) = (1 / 2 : ℝ) * (y 0 - x 0)
    ring
  · change y 1 / 2 + 1 / 4 - (x 1 / 2 + 1 / 4) = (1 / 2 : ℝ) * (y 1 - x 1)
    ring

theorem radialInteriorEquiv_dist (x y : PlanePoint) :
    dist (radialInteriorEquiv x) (radialInteriorEquiv y) = (1 / 2) * dist x y := by
  rw [dist_eq_norm, radialInteriorEquiv_sub, norm_smul, dist_eq_norm]
  norm_num

theorem radialInteriorEquiv_direction (x y : PlanePoint) :
    pinnedRadialDirection (radialInteriorEquiv x) (radialInteriorEquiv y) = pinnedRadialDirection x y := by
  unfold pinnedRadialDirection
  rw [radialInteriorEquiv_sub, norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, smul_smul]
  congr 1
  by_cases h : ‖y - x‖ = 0
  · simp [h]
  · field_simp [h]

/-- The linear part of the normalized chart acts on directions. -/
noncomputable def radialUnitDirectionEquiv (swap mirror : Bool) : PlanePoint ≃ PlanePoint where
  toFun z := radialUnitChartEquiv swap mirror z - radialUnitChartEquiv swap mirror 0
  invFun z := (radialUnitChartEquiv swap mirror).symm (z + radialUnitChartEquiv swap mirror 0)
  left_inv := by
    intro z
    let e := radialUnitChartEquiv swap mirror
    change e.symm ((e z - e 0) + e 0) = z
    rw [sub_add_cancel, Equiv.symm_apply_apply]
  right_inv := by
    intro z
    let e := radialUnitChartEquiv swap mirror
    change e (e.symm (z + e 0)) - e 0 = z
    rw [Equiv.apply_symm_apply, add_sub_cancel_right]

private theorem radialUnitChartEquiv_zero (swap mirror : Bool) (x : PlanePoint) :
    radialUnitChartEquiv swap mirror x 0 = radialChartPoint swap x 0 :=
  radialUnitChartPoint_zero swap mirror x

private theorem radialUnitChartEquiv_one (swap mirror : Bool) (x : PlanePoint) :
    radialUnitChartEquiv swap mirror x 1 =
      if mirror then 1 - radialChartPoint swap x 1 else radialChartPoint swap x 1 := by
  rw [radialUnitChartEquiv_apply]
  cases mirror <;> simp [radialUnitChartPoint]

private theorem radialUnitDirectionEquiv_zero (swap mirror : Bool) (x : PlanePoint) :
    radialUnitDirectionEquiv swap mirror x 0 = radialChartPoint swap x 0 := by
  have h0 : radialChartPoint swap (0 : PlanePoint) 0 = 0 := by
    cases swap <;> simp [radialChartPoint]
  change (radialUnitChartEquiv swap mirror x - radialUnitChartEquiv swap mirror 0) 0 = _
  simp only [PiLp.sub_apply, radialUnitChartEquiv_zero, h0, sub_zero]

private theorem radialUnitDirectionEquiv_one (swap mirror : Bool) (x : PlanePoint) :
    radialUnitDirectionEquiv swap mirror x 1 =
      (if mirror then (-1 : ℝ) else 1) * radialChartPoint swap x 1 := by
  have h0 : radialChartPoint swap (0 : PlanePoint) 1 = 0 := by
    cases swap <;> simp [radialChartPoint]
  change (radialUnitChartEquiv swap mirror x - radialUnitChartEquiv swap mirror 0) 1 = _
  simp only [PiLp.sub_apply, radialUnitChartEquiv_one, h0]
  cases mirror with
  | false =>
    change radialChartPoint swap x 1 - 0 = 1 * radialChartPoint swap x 1
    rw [sub_zero, one_mul]
  | true =>
    change (1 - radialChartPoint swap x 1) - (1 - 0) = (-1 : ℝ) * radialChartPoint swap x 1
    ring

theorem radialUnitDirectionEquiv_sub (swap mirror : Bool) (x y : PlanePoint) :
    radialUnitDirectionEquiv swap mirror (y - x) =
      radialUnitChartEquiv swap mirror y - radialUnitChartEquiv swap mirror x := by
  ext i
  fin_cases i
  · change radialUnitDirectionEquiv swap mirror (y - x) (0 : Fin 2) =
      (radialUnitChartEquiv swap mirror y - radialUnitChartEquiv swap mirror x) (0 : Fin 2)
    simp only [radialUnitDirectionEquiv_zero, radialChartPoint_sub, PiLp.sub_apply,
      radialUnitChartEquiv_zero]
  · change radialUnitDirectionEquiv swap mirror (y - x) (1 : Fin 2) =
      (radialUnitChartEquiv swap mirror y - radialUnitChartEquiv swap mirror x) (1 : Fin 2)
    simp only [radialUnitDirectionEquiv_one, radialChartPoint_sub, PiLp.sub_apply,
      radialUnitChartEquiv_one]
    cases mirror with
    | false => exact one_mul _
    | true =>
      change (-1 : ℝ) * (radialChartPoint swap y 1 - radialChartPoint swap x 1) =
        (1 - radialChartPoint swap y 1) - (1 - radialChartPoint swap x 1)
      ring

theorem radialUnitDirectionEquiv_smul (swap mirror : Bool) (r : ℝ) (x : PlanePoint) :
    radialUnitDirectionEquiv swap mirror (r • x) = r • radialUnitDirectionEquiv swap mirror x := by
  ext i
  fin_cases i
  · change radialUnitDirectionEquiv swap mirror (r • x) (0 : Fin 2) =
      (r • radialUnitDirectionEquiv swap mirror x) (0 : Fin 2)
    simp only [radialUnitDirectionEquiv_zero, radialChartPoint_smul, PiLp.smul_apply]
  · change radialUnitDirectionEquiv swap mirror (r • x) (1 : Fin 2) =
      (r • radialUnitDirectionEquiv swap mirror x) (1 : Fin 2)
    simp only [radialUnitDirectionEquiv_one, radialChartPoint_smul, PiLp.smul_apply, smul_eq_mul]
    ring

theorem radialUnitDirectionEquiv_norm (swap mirror : Bool) (x : PlanePoint) :
    ‖radialUnitDirectionEquiv swap mirror x‖ = ‖x‖ := by
  change ‖radialUnitChartPoint swap mirror x - radialUnitChartPoint swap mirror 0‖ = ‖x‖
  rw [← dist_eq_norm, (radialUnitChartPoint_isometry swap mirror).dist_eq, dist_zero_right]

private theorem radialUnitDirectionEquiv_add (swap mirror : Bool) (x y : PlanePoint) :
    radialUnitDirectionEquiv swap mirror (x + y) =
      radialUnitDirectionEquiv swap mirror x + radialUnitDirectionEquiv swap mirror y := by
  have h := radialUnitDirectionEquiv_sub swap mirror y (x + y)
  rw [add_sub_cancel_right] at h
  apply sub_eq_iff_eq_add.mp
  change (radialUnitChartEquiv swap mirror (x + y) - radialUnitChartEquiv swap mirror 0) -
    (radialUnitChartEquiv swap mirror y - radialUnitChartEquiv swap mirror 0) = _
  rw [h]
  abel

/-- The signed coordinate change is linear and isometric on direction vectors. -/
noncomputable def radialUnitDirectionLinearIsometryEquiv (swap mirror : Bool) :
    PlanePoint ≃ₗᵢ[ℝ] PlanePoint where
  toLinearEquiv :=
    { toEquiv := radialUnitDirectionEquiv swap mirror
      map_add' := radialUnitDirectionEquiv_add swap mirror
      map_smul' := radialUnitDirectionEquiv_smul swap mirror }
  norm_map' := radialUnitDirectionEquiv_norm swap mirror

@[simp] theorem radialUnitDirectionLinearIsometryEquiv_apply (swap mirror : Bool) (x : PlanePoint) :
    radialUnitDirectionLinearIsometryEquiv swap mirror x = radialUnitDirectionEquiv swap mirror x := rfl

@[simp] theorem radialUnitDirectionLinearIsometryEquiv_symm_apply (swap mirror : Bool) (x : PlanePoint) :
    (radialUnitDirectionLinearIsometryEquiv swap mirror).symm x =
      (radialUnitDirectionEquiv swap mirror).symm x := rfl

/-- The signed permutation of directions preserves distances between unit vectors. -/
theorem radialUnitDirectionEquiv_isometry (swap mirror : Bool) :
    Isometry (radialUnitDirectionEquiv swap mirror) :=
  (radialUnitDirectionLinearIsometryEquiv swap mirror).isometry

theorem radialUnitChartEquiv_direction (swap mirror : Bool) (x y : PlanePoint) :
    pinnedRadialDirection (radialUnitChartEquiv swap mirror x) (radialUnitChartEquiv swap mirror y) =
      radialUnitDirectionEquiv swap mirror (pinnedRadialDirection x y) := by
  unfold pinnedRadialDirection
  rw [← radialUnitDirectionEquiv_sub, radialUnitDirectionEquiv_norm, radialUnitDirectionEquiv_smul]

theorem radialUnitDirectionEquiv_cross (swap mirror : Bool) (x y : PlanePoint) :
    |planeCross (radialUnitDirectionEquiv swap mirror x) (radialUnitDirectionEquiv swap mirror y)| =
      |planeCross x y| := by
  have h : planeCross (radialUnitDirectionEquiv swap mirror x) (radialUnitDirectionEquiv swap mirror y) =
      ((if swap then -1 else 1) * (if mirror then -1 else 1)) * planeCross x y := by
    let b : ℝ := if mirror then -1 else 1
    change radialUnitDirectionEquiv swap mirror x 0 * radialUnitDirectionEquiv swap mirror y 1 -
      radialUnitDirectionEquiv swap mirror x 1 * radialUnitDirectionEquiv swap mirror y 0 =
        ((if swap then -1 else 1) * b) * (x 0 * y 1 - x 1 * y 0)
    simp only [radialUnitDirectionEquiv_zero, radialUnitDirectionEquiv_one]
    cases swap with
    | false =>
      change x 0 * (b * y 1) - (b * x 1) * y 0 = (1 * b) * (x 0 * y 1 - x 1 * y 0)
      ring
    | true =>
      change x 1 * (b * y 0) - (b * x 0) * y 1 = ((-1) * b) * (x 0 * y 1 - x 1 * y 0)
      ring
  rw [h]
  cases swap <;> cases mirror <;> simp

theorem radialInteriorEquiv_cross (x y v : PlanePoint) :
    |planeCross (radialInteriorEquiv y - radialInteriorEquiv x) v| = (1 / 2) * |planeCross (y - x) v| := by
  rw [radialInteriorEquiv_sub]
  have h : planeCross ((1 / 2 : ℝ) • (y - x)) v = (1 / 2) * planeCross (y - x) v := by
    simp only [planeCross, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Weighted open ball counts pull back exactly along a similarity. -/
theorem radial_ball_weight_map_similarity (e : PlanePoint ≃ PlanePoint) {a : ℝ} (ha : 0 < a)
    (hdist : ∀ x y, dist (e x) (e y) = a * dist x y)
    (Xs : Finset PlanePoint) (μ : PlanePoint → ℝ) (v : PlanePoint) (r : ℝ) :
    (∑ x ∈ (Xs.map e.toEmbedding).filter (fun x => x ∈ Metric.ball v r), μ (e.symm x)) =
      ∑ x ∈ Xs.filter (fun x => x ∈ Metric.ball (e.symm v) (r / a)), μ x := by
  rw [sum_filter, sum_filter, sum_map]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Metric.mem_ball]
  have h : dist (e x) v = a * dist x (e.symm v) := by simpa only [Equiv.apply_symm_apply] using hdist x (e.symm v)
  have hmem : dist (e x) v < r ↔ dist x (e.symm v) < r / a := by
    rw [h, lt_div_iff₀ ha, mul_comm a]
  by_cases hx : dist (e x) v < r
  · simp only [ite_eq_left hx, ite_eq_left (hmem.mp hx)]
  · simp only [ite_eq_right hx, ite_eq_right (hx ∘ hmem.mpr)]

/-- The pushforward of a weighted relation counts strip fibres in the corresponding
original strip. The direction map only acts on vectors, without translation. -/
theorem radial_strip_weight_map_similarity (e u : PlanePoint ≃ PlanePoint) {a : ℝ} (ha : 0 < a)
    (hcross : ∀ x y v, |planeCross (e y - e x) (u v)| = a * |planeCross (y - x) v|)
    (Ys : Finset PlanePoint) (ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (x v : PlanePoint) (r : ℝ) :
    (∑ y ∈ (Ys.map e.toEmbedding).filter (fun y => |planeCross (y - e x) v| ≤ r),
      ν (e.symm y) * f x (e.symm y)) =
      ∑ y ∈ Ys.filter (fun y => |planeCross (y - x) (u.symm v)| ≤ r / a), ν y * f x y := by
  rw [sum_filter, sum_filter, sum_map]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  have h : |planeCross (e y - e x) v| = a * |planeCross (y - x) (u.symm v)| := by
    simpa only [Equiv.apply_symm_apply] using hcross x y (u.symm v)
  have hmem : |planeCross (e y - e x) v| ≤ r ↔ |planeCross (y - x) (u.symm v)| ≤ r / a := by
    rw [h, le_div_iff₀ ha, mul_comm a]
  by_cases hy : |planeCross (e y - e x) v| ≤ r
  · simp only [ite_eq_left hy, ite_eq_left (hmem.mp hy)]
  · simp only [ite_eq_right hy, ite_eq_right (hy ∘ hmem.mpr)]

end Kolmogorov.PointToSet
