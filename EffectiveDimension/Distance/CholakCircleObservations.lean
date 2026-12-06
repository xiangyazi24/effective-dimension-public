/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry

/-!
# Chords and exact radii in Cholak et al., arXiv:2509.05211v2

Observation 6 uses directions to an endpoint and to the midpoint. Its
strict bound requires distinct endpoints and a noncentral midpoint.
Observation 7 also holds for real reference points and radius zero.
-/

namespace Kolmogorov.PointToSet

open scoped InnerProductSpace RealInnerProductSpace

/-- The projection identity in Cholak et al., Observation 6(1). It
also applies when the endpoints coincide or are antipodal. -/
theorem cholak_observation6_projection (x y z : PlanePoint) (heq : dist x y = dist x z) :
    abs (⟪pinnedRadialDirection x y, y⟫_ℝ - ⟪pinnedRadialDirection x y, z⟫_ℝ) =
      dist y z ^ 2 / (2 * dist x y) := by
  have hz : ‖(y - x) - (y - z)‖ = ‖y - x‖ := by
    rw [show (y - x) - (y - z) = z - x by abel, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm z x, dist_comm y x]
    exact heq.symm
  have h := norm_sub_sq_real (y - x) (y - z)
  rw [hz] at h
  have hid : ⟪y - x, y - z⟫_ℝ = ‖y - z‖ ^ 2 / 2 := by linarith only [h]
  rw [← inner_sub_right, pinnedRadialDirection, real_inner_smul_left, hid,
    abs_of_nonneg (by positivity), dist_eq_norm y z, dist_comm x y, dist_eq_norm]
  ring

/-- Cholak et al., Observation 6, for a nonzero chord whose midpoint
has a radial direction. -/
theorem cholak_observation6 (x y z : PlanePoint) (hxy : x ≠ y) (hyz : y ≠ z)
    (hm : x ≠ (1 / 2 : ℝ) • (y + z)) (heq : dist x y = dist x z) :
    abs (⟪pinnedRadialDirection x y, y⟫_ℝ - ⟪pinnedRadialDirection x y, z⟫_ℝ) =
        dist y z ^ 2 / (2 * dist x y) ∧
    ‖pinnedRadialDirection x y -
        pinnedRadialDirection x ((1 / 2 : ℝ) • (y + z))‖ < dist y z / dist x y := by
  let m := (1 / 2 : ℝ) • (y + z)
  let u := y - x
  let v := m - x
  let c := y - z
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hm.symm)
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have hdist : dist x y = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have hmid : (2 : ℝ) • v = u + u - c := by
    dsimp [v, m, u, c]
    rw [smul_sub, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul]
    abel
  have hort : ⟪c, v⟫_ℝ = 0 := by
    change ⟪y - z, m - x⟫_ℝ = 0
    rw [← neg_sub x m, inner_neg_right, equidistant_chord_midpoint x y z heq, neg_zero]
  have huv : ⟪u, v⟫_ℝ = ‖v‖ ^ 2 := by
    have h := congrArg (fun w : PlanePoint => ⟪w, v⟫_ℝ) hmid
    simp only [real_inner_smul_left, inner_sub_left, inner_add_left, hort,
      real_inner_self_eq_norm_sq] at h
    linarith
  have huc : ⟪u, c⟫_ℝ = ‖c‖ ^ 2 / 2 := by
    have h := congrArg (fun w : PlanePoint => ⟪c, w⟫_ℝ) hmid
    simp only [real_inner_smul_right, inner_sub_right, inner_add_right, hort,
      real_inner_self_eq_norm_sq] at h
    calc ⟪u, c⟫_ℝ = ⟪c, u⟫_ℝ := real_inner_comm _ _
         _ = ‖c‖ ^ 2 / 2 := by linarith only [h]
  have hpyth : ‖c‖ ^ 2 = 4 * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    have h := congrArg (fun w : PlanePoint => ⟪u, w⟫_ℝ) hmid
    simp only [real_inner_smul_right, inner_sub_right, inner_add_right, huv, huc,
      real_inner_self_eq_norm_sq] at h
    linarith
  constructor
  · exact cholak_observation6_projection x y z heq
  · rw [hdist]
    change ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ < ‖c‖ / ‖u‖
    have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := pinnedRadialDirection_unit x y hxy
    have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := pinnedRadialDirection_unit x m hm
    have hs := norm_sub_sq_real (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    rw [hu1, hv1, real_inner_smul_left, real_inner_smul_right, huv] at hs
    have hj : ‖u‖⁻¹ * (‖v‖⁻¹ * ‖v‖ ^ 2) = ‖v‖ / ‖u‖ := by
      field_simp
    rw [hj] at hs
    field_simp [ha.ne'] at hs
    simp only [one_div] at hs
    have hba : ‖v‖ < ‖u‖ := by nlinarith [sq_pos_of_pos hc]
    have hsq : (‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ * ‖u‖) ^ 2 < ‖c‖ ^ 2 := by
      have hnorm : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 * ‖u‖ = 2 * (‖u‖ - ‖v‖) := by
        nlinarith only [hs]
      nlinarith only [congrArg (fun q : ℝ => q * ‖u‖) hnorm, hpyth,
        mul_pos (sub_pos.mpr hba) (show 0 < 2 * ‖u‖ + 4 * ‖v‖ by positivity)]
    apply (lt_div_iff₀ ha).mpr
    exact (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) ha.le) hc.le).mp hsq

/-- A zero chord refutes the strict inequality in Observation 6(2),
even for a positive-radius circle. -/
theorem cholak_observation6_zero_chord (x y : PlanePoint) :
    ¬ ‖pinnedRadialDirection x y -
        pinnedRadialDirection x ((1 / 2 : ℝ) • (y + y))‖ < dist y y / dist x y := by
  have hmid : (1 / 2 : ℝ) • (y + y) = y := by
    rw [← two_smul ℝ y, smul_smul]
    norm_num
  simp only [hmid, sub_self, norm_zero, dist_self, zero_div, lt_self_iff_false, not_false_eq_true]

/-- Cholak et al., Observation 7, for any real planar reference point. -/
theorem cholak_observation7 (x p : PlanePoint) (d : ℝ) (r : ℕ) (hd : 0 ≤ d)
    (h : |d - dist x p| < (2 : ℝ)⁻¹ ^ r) :
    ∃ y : PlanePoint, dist p y < (2 : ℝ)⁻¹ ^ r ∧ d = dist x y := by
  obtain ⟨y, heq, hnear⟩ := pinned_exact_radius_nearby x p d _ hd h
  exact ⟨y, hnear, heq.symm⟩

end Kolmogorov.PointToSet
