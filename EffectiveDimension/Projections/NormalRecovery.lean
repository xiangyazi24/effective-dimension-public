/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineSupported
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Normal recovery and exact scalar-projection fibres in the plane

The geometry behind Lutz–Stull (2018), Lemmas 8–9, and
the expanded Observation 3.2 and Lemma 3.3.
-/

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace

/-- Counterclockwise rotation by a right angle in the Euclidean plane.
Lutz–Stull (2018), Lemma 9, planar perpendicular directions. -/
noncomputable def planarRotation
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(v 1), v 0]

/-- Right-angle rotation preserves Euclidean norm.
Lutz–Stull (2018), Lemma 9, planar normal geometry. -/
theorem planarRotation_norm
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarRotation v‖ = ‖v‖ := by
  have hsq : ‖planarRotation v‖ ^ 2 = ‖v‖ ^ 2 := by
    calc
      ‖planarRotation v‖ ^ 2 =
          (-(v 1)) ^ 2 + (v 0) ^ 2 := by
        simpa [planarRotation, Fin.sum_univ_two] using
          (EuclideanSpace.real_norm_sq_eq (planarRotation v))
      _ = (v 0) ^ 2 + (v 1) ^ 2 := by ring
      _ = ‖v‖ ^ 2 := by
        simpa only [Fin.sum_univ_two] using
          (EuclideanSpace.real_norm_sq_eq v).symm
  apply le_antisymm
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm.le

/-- Right-angle rotation is perpendicular to its input.
Lutz–Stull (2018), Lemma 9, planar normal geometry. -/
theorem planarRotation_inner_self
    (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (planarRotation v) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  simp [planarRotation]
  ring

/-- Right-angle rotation commutes with real scalar multiplication.
Lutz–Stull (2018), Lemma 9, linear normal geometry. -/
theorem planarRotation_smul
    (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRotation (t • v) = t • planarRotation v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planarRotation, smul_eq_mul]

/-- Right-angle rotation preserves differences.
Lutz–Stull (2018), Lemma 9, linear normal geometry. -/
theorem planarRotation_sub
    (v w : EuclideanSpace ℝ (Fin 2)) :
    planarRotation (v - w) = planarRotation v - planarRotation w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planarRotation]; ring

private theorem planar_unit_normal_sign
    (u e : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hperp : inner ℝ e u = 0) :
    e = planarRotation u ∨ e = -planarRotation u := by
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = (1 : ℝ) := by
    simpa only [hu, one_pow, Fin.sum_univ_two] using
      (EuclideanSpace.real_norm_sq_eq u).symm
  have he_sq : (e 0) ^ 2 + (e 1) ^ 2 = (1 : ℝ) := by
    simpa only [he, one_pow, Fin.sum_univ_two] using
      (EuclideanSpace.real_norm_sq_eq e).symm
  have hdot : e 0 * u 0 + e 1 * u 1 = 0 := by
    simpa only [PiLp.inner_apply, Fin.sum_univ_two,
      Real.inner_apply] using hperp
  let c : ℝ := u 0 * e 1 - u 1 * e 0
  have hc_sq : c ^ 2 = 1 := by
    calc
      c ^ 2 =
          ((u 0) ^ 2 + (u 1) ^ 2) *
            ((e 0) ^ 2 + (e 1) ^ 2) -
              (e 0 * u 0 + e 1 * u 1) ^ 2 := by
                dsimp only [c]
                ring
      _ = 1 := by simp [hu_sq, he_sq, hdot]
  have he0 : e 0 = -(u 1) * c := by
    calc
      e 0 = ((u 0) ^ 2 + (u 1) ^ 2) * e 0 := by
        simp only [hu_sq, one_mul]
      _ = -(u 1) * c +
          (u 0) * (e 0 * u 0 + e 1 * u 1) := by
            dsimp only [c]
            ring
      _ = -(u 1) * c := by simp only [hdot, mul_zero, add_zero]
  have he1 : e 1 = (u 0) * c := by
    calc
      e 1 = ((u 0) ^ 2 + (u 1) ^ 2) * e 1 := by
        simp only [hu_sq, one_mul]
      _ = (u 0) * c +
          (u 1) * (e 0 * u 0 + e 1 * u 1) := by
            dsimp only [c]
            ring
      _ = (u 0) * c := by simp only [hdot, mul_zero, add_zero]
  rcases (sq_eq_one_iff).mp hc_sq with hc | hc
  · left
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [planarRotation, hc] using he0
    · simpa [planarRotation, hc] using he1
  · right
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [planarRotation, hc] using he0
    · simpa [planarRotation, hc] using he1

/-- A unit vector annihilating the displacement between distinct
planar points is one of the two normalized right-angle rotations.
Lutz–Stull (2018), Lemma 9, exact planar normal recovery. -/
theorem planar_exact_normal
    (z w e : EuclideanSpace ℝ (Fin 2))
    (hzw : z ≠ w) (he : ‖e‖ = 1)
    (hprojection : projectionScalar e z = projectionScalar e w) :
    e = (‖z - w‖)⁻¹ • planarRotation (z - w) ∨
      e = -((‖z - w‖)⁻¹ • planarRotation (z - w)) := by
  let v : EuclideanSpace ℝ (Fin 2) := z - w
  have hv : v ≠ 0 := sub_ne_zero.mpr hzw
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin 2) := (‖v‖)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    change ‖(‖v‖)⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg v)]
    exact inv_mul_cancel₀ hvnorm
  have horth : inner ℝ e v = 0 := by
    change inner ℝ e z = inner ℝ e w at hprojection
    change inner ℝ e (z - w) = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr hprojection
  have horthu : inner ℝ e u = 0 := by
    change inner ℝ e ((‖v‖)⁻¹ • v) = 0
    rw [real_inner_smul_right, horth, mul_zero]
  have hrot : planarRotation u =
      (‖v‖)⁻¹ • planarRotation v := by
    exact planarRotation_smul (‖v‖)⁻¹ v
  rcases planar_unit_normal_sign u e hu he horthu with h | h
  · left
    simpa only [v, hrot] using h
  · right
    simpa only [v, hrot] using h

/-- Normalization is locally stable with a denominator involving the
reference vector, independent of the norm of the perturbed vector.
Lutz–Stull (2018), Lemma 9, normalized direction estimate. -/
theorem planar_normalization_dist_le
    (a b : EuclideanSpace ℝ (Fin 2))
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b‖ ≤
      2 * ‖a - b‖ / ‖b‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have habs : |‖a‖ - ‖b‖| ≤ ‖a - b‖ :=
    abs_norm_sub_norm_le a b
  have hdecomp :
      (‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b =
        ((‖a‖)⁻¹ - (‖b‖)⁻¹) • a +
          (‖b‖)⁻¹ • (a - b) := by
    rw [sub_smul, smul_sub]
    abel
  have hinv :
      (‖a‖)⁻¹ - (‖b‖)⁻¹ =
        (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
    field_simp [ne_of_gt hna, ne_of_gt hnb]
  have hfirst :
      ‖((‖a‖)⁻¹ - (‖b‖)⁻¹) • a‖ =
        |‖a‖ - ‖b‖| / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, hinv,
      abs_div, abs_mul, abs_of_pos hna, abs_of_pos hnb]
    calc
      |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖a‖ =
          |‖b‖ - ‖a‖| / ‖b‖ := by
            field_simp [ne_of_gt hna, ne_of_gt hnb]
      _ = |‖a‖ - ‖b‖| / ‖b‖ := by rw [abs_sub_comm]
  have hsecond :
      ‖(‖b‖)⁻¹ • (a - b)‖ = ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hnb]
    ring
  calc
    ‖(‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b‖ =
        ‖((‖a‖)⁻¹ - (‖b‖)⁻¹) • a +
          (‖b‖)⁻¹ • (a - b)‖ := by rw [hdecomp]
    _ ≤ ‖((‖a‖)⁻¹ - (‖b‖)⁻¹) • a‖ +
        ‖(‖b‖)⁻¹ • (a - b)‖ := norm_add_le _ _
    _ = (|‖a‖ - ‖b‖| + ‖a - b‖) / ‖b‖ := by
      rw [hfirst, hsecond]
      ring
    _ ≤ (‖a - b‖ + ‖a - b‖) / ‖b‖ := by
      exact div_le_div_of_nonneg_right
        (by linarith only [habs]) hnb.le
    _ = 2 * ‖a - b‖ / ‖b‖ := by ring

/-- A normal to the line through separated points can be recovered,
up to one sign, from nearby points with dyadic error at most
\`2^(k+3)/2^r\`. The upper annulus constraint is recorded as in
Lutz–Stull (2018), Lemma 9; the estimate only needs its lower bound.
The output directions are exact real unit normals, not rational codes.
Lutz–Stull (2018), Lemmas 8–9, planar stability. -/
theorem planar_normal_stability
    (z w e q p : EuclideanSpace ℝ (Fin 2))
    (he : ‖e‖ = 1)
    (hprojection : projectionScalar e z = projectionScalar e w)
    (k r : ℕ)
    (hq : ‖q - z‖ ≤ ((2 : ℝ) ^ r)⁻¹)
    (hp : ‖p - w‖ ≤ ((2 : ℝ) ^ r)⁻¹)
    (hlow : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖z - w‖)
    (_hhigh : ‖z - w‖ < ((2 : ℝ) ^ k)⁻¹)
    (hkr : k + 3 ≤ r) :
    q - p ≠ 0 ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ‖σ • ((‖q - p‖)⁻¹ • planarRotation (q - p)) - e‖ ≤
          (2 : ℝ) ^ (k + 3) / (2 : ℝ) ^ r := by
  let v : EuclideanSpace ℝ (Fin 2) := z - w
  let vp : EuclideanSpace ℝ (Fin 2) := q - p
  have hrpos : 0 < (2 : ℝ) ^ r := pow_pos (by norm_num) _
  have hkpos : 0 < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ r :=
    pow_le_pow_right₀ (by norm_num) hkr
  have hpowid :
      (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
    norm_num
    ring
  have hsmall :
      2 / ((2 : ℝ) ^ r) < 1 / ((2 : ℝ) ^ (k + 1)) := by
    apply (div_lt_div_iff₀ hrpos hkpos).2
    have hh := hpow
    rw [hpowid] at hh
    nlinarith only [hh, hkpos]
  have hlow' : 1 / ((2 : ℝ) ^ (k + 1)) ≤ ‖v‖ := by
    simpa only [v, one_div] using hlow
  have hvpos : 0 < ‖v‖ :=
    lt_of_lt_of_le (one_div_pos.mpr hkpos) hlow'
  have hv : v ≠ 0 := norm_pos_iff.mp hvpos
  have hdiff :
      ‖vp - v‖ ≤ 2 / ((2 : ℝ) ^ r) := by
    have hidentity : vp - v = (q - z) - (p - w) := by
      dsimp only [vp, v]
      abel
    calc
      ‖vp - v‖ = ‖(q - z) - (p - w)‖ := by rw [hidentity]
      _ ≤ ‖q - z‖ + ‖p - w‖ := norm_sub_le _ _
      _ ≤ ((2 : ℝ) ^ r)⁻¹ + ((2 : ℝ) ^ r)⁻¹ :=
        add_le_add hq hp
      _ = 2 / ((2 : ℝ) ^ r) := by ring
  have hvp : vp ≠ 0 := by
    intro hzero
    have hcomp : ‖v‖ ≤ 2 / ((2 : ℝ) ^ r) := by
      calc
        ‖v‖ = ‖vp - v‖ := by rw [hzero, zero_sub, norm_neg]
        _ ≤ 2 / ((2 : ℝ) ^ r) := hdiff
    linarith only [hcomp, hsmall, hlow']
  have hzneq : z ≠ w :=
    sub_ne_zero.mp (show z - w ≠ 0 from hv)
  have hprod : 1 ≤ (2 : ℝ) ^ (k + 1) * ‖v‖ := by
    have hh := (div_le_iff₀ hkpos).mp hlow'
    nlinarith only [hh]
  have hinv : ‖v‖⁻¹ ≤ (2 : ℝ) ^ (k + 1) := by
    have hne : ‖v‖ ≠ 0 := ne_of_gt hvpos
    calc ‖v‖⁻¹ = ‖v‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ ‖v‖⁻¹ * ((2 : ℝ) ^ (k + 1) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hvpos.le)
      _ = (2 : ℝ) ^ (k + 1) := by field_simp
  have hdiffscaled :
      2 * ‖vp - v‖ ≤ 4 / ((2 : ℝ) ^ r) := by
    have h4 : (4 : ℝ) / (2 : ℝ) ^ r = 2 * (2 / (2 : ℝ) ^ r) := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left hdiff (by norm_num)
  have hratio :
      2 * ‖vp - v‖ / ‖v‖ ≤
        (2 : ℝ) ^ (k + 3) / (2 : ℝ) ^ r := by
    calc
      2 * ‖vp - v‖ / ‖v‖ =
          (2 * ‖vp - v‖) * ‖v‖⁻¹ := by ring
      _ ≤ (2 * ‖vp - v‖) * (2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ (4 / ((2 : ℝ) ^ r)) * (2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hdiffscaled
          (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (k + 3) / (2 : ℝ) ^ r := by
        rw [hpowid]
        ring
  have hrvp : planarRotation vp ≠ 0 := by
    intro hzero
    have hn : ‖vp‖ = 0 := by
      rw [← planarRotation_norm, hzero, norm_zero]
    exact hvp (norm_eq_zero.mp hn)
  have hrv : planarRotation v ≠ 0 := by
    intro hzero
    have hn : ‖v‖ = 0 := by
      rw [← planarRotation_norm, hzero, norm_zero]
    exact hv (norm_eq_zero.mp hn)
  have hnormalized :
      ‖(‖vp‖)⁻¹ • planarRotation vp -
          (‖v‖)⁻¹ • planarRotation v‖ ≤
        2 * ‖vp - v‖ / ‖v‖ := by
    have hh := planar_normalization_dist_le
      (planarRotation vp) (planarRotation v) hrvp hrv
    simpa only [planarRotation_norm, ← planarRotation_sub] using hh
  let unp : EuclideanSpace ℝ (Fin 2) :=
    (‖vp‖)⁻¹ • planarRotation vp
  let un : EuclideanSpace ℝ (Fin 2) :=
    (‖v‖)⁻¹ • planarRotation v
  have hnormal : ‖unp - un‖ ≤
      (2 : ℝ) ^ (k + 3) / (2 : ℝ) ^ r :=
    hnormalized.trans hratio
  have hsign : e = un ∨ e = -un := by
    simpa only [un, v] using
      (planar_exact_normal z w e hzneq he hprojection)
  constructor
  · exact hvp
  · rcases hsign with hs | hs
    · refine ⟨1, Or.inl rfl, ?_⟩
      change ‖(1 : ℝ) • unp - e‖ ≤ _
      simpa only [one_smul, hs] using hnormal
    · refine ⟨-1, Or.inr rfl, ?_⟩
      change ‖(-1 : ℝ) • unp - e‖ ≤ _
      have hh : (-1 : ℝ) • unp - e = -(unp - un) := by
        rw [hs, neg_one_smul]
        abel
      rw [hh, norm_neg]
      exact hnormal

/-- Moving a point in the direction of a unit normal realizes an
exact prescribed scalar projection, with displacement equal to
the scalar projection error.
Lutz–Stull (2018), expanded Observation 3.2. -/
theorem planar_exact_fibre_adjustment
    (e q : EuclideanSpace ℝ (Fin 2))
    (he : ‖e‖ = 1) (ξ : ℝ) :
    projectionScalar e
        (q + (ξ - projectionScalar e q) • e) = ξ ∧
      ‖(q + (ξ - projectionScalar e q) • e) - q‖ =
        |ξ - projectionScalar e q| := by
  have heinner : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  constructor
  · change inner ℝ e
        (q + (ξ - inner ℝ e q) • e) = ξ
    rw [inner_add_right, real_inner_smul_right, heinner]
    ring
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he]
    ring

example :
    planarRotation
        ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) -
         (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) =
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [planarRotation]

example :
    projectionScalar
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
        (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) =
      projectionScalar
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  norm_num [projectionScalar, PiLp.inner_apply,
    Fin.sum_univ_two, Real.inner_apply]

end Kolmogorov.PointToSet
