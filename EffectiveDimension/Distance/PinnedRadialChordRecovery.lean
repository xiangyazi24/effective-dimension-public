/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28ChordSign
import EffectiveDimension.Distance.PinnedLemma29Decoder
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

noncomputable section

private theorem rotate_neg (v : PlanePoint) :
    planarRotation (-v) = -planarRotation v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planarRotation]

private theorem rotate_rotate (v : PlanePoint) :
    planarRotation (planarRotation v) = -v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planarRotation]

/-- A radial direction is close to one signed chord normal on its own
circle. This is the rotated form of the exact signed chord estimate. -/
theorem pinnedRadialDirection_near_signedChordNormal
    (x y z : PlanePoint) (hxy : x ≠ y) (hyz : y ≠ z)
    (heq : dist x y = dist x z) :
    let e := pinnedRadialDirection x y
    let n := pinnedChordPerpendicular y z
    ‖n - e‖ ≤ dist y z / dist x y ∨
      ‖-n - e‖ ≤ dist y z / dist x y := by
  intro e n
  let v := pinnedChordDirection y z
  have hn : n = planarRotation v := rfl
  rcases pinnedChordDirection_signedQuarterTurn x y z hxy hyz heq with h | h
  · right
    change dist v (planarRotation e) ≤ _ at h
    rw [dist_eq_norm, ← planarRotation_norm (v - planarRotation e),
      planarRotation_sub, rotate_rotate, ← hn] at h
    rw [show -n - e = -(n - -e) by abel, norm_neg]
    exact h
  · left
    change dist v (-planarRotation e) ≤ _ at h
    rw [dist_eq_norm, ← planarRotation_norm (v - -planarRotation e),
      planarRotation_sub, rotate_neg, rotate_rotate, neg_neg, ← hn] at h
    exact h

private theorem rational_normal_flip (qy qz : Fin 2 → ℚ) (r : ℕ) (s : Bool) :
    rationalEuclideanPoint (rationalNormalFromCenters qy qz r (!s)) =
      -rationalEuclideanPoint (rationalNormalFromCenters qy qz r s) := by
  apply PiLp.ext
  intro i
  cases s <;> simp [rationalNormalFromCenters, rationalEuclideanPoint]

/-- From arbitrary rational fine centres for an equal-radius chord,
one sign bit selects a rational normal within the sum of the annular
decoding error and the signed geometric error of the radial direction. -/
theorem pinnedRadialDirection_from_chord_centers
    (x y z : PlanePoint) (hxy : x ≠ y) (hyz : y ≠ z)
    (heq : dist x y = dist x z)
    (qy qz : Fin 2 → ℚ) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hlow : dyadicRadius k ≤ dist y z)
    (hhigh : dist y z < dyadicRadius (k - 1))
    (hy : dist (rationalEuclideanPoint qy) y ≤ dyadicRadius r)
    (hz : dist (rationalEuclideanPoint qz) z ≤ dyadicRadius r) :
    ∃ sign : Bool,
      ‖rationalEuclideanPoint (rationalNormalFromCenters qy qz r sign) -
        pinnedRadialDirection x y‖ ≤
      32 * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ r + dist y z / dist x y := by
  let e := pinnedRadialDirection x y
  let n := pinnedChordPerpendicular y z
  obtain ⟨s, hs⟩ := pinnedChordPerpendicular_from_centers y z hyz qy qz r k
    hk hkr hlow hhigh hy hz
  rcases pinnedRadialDirection_near_signedChordNormal x y z hxy hyz heq with he | he
  · refine ⟨s, ?_⟩
    let p := rationalEuclideanPoint (rationalNormalFromCenters qy qz r s)
    change ‖p - e‖ ≤ _
    rw [show p - e = (p - n) + (n - e) by abel]
    exact (norm_add_le _ _).trans (add_le_add hs he)
  · refine ⟨!s, ?_⟩
    rw [rational_normal_flip]
    let p := rationalEuclideanPoint (rationalNormalFromCenters qy qz r s)
    change ‖-p - e‖ ≤ _
    rw [show -p - e = -(p - n) + (-n - e) by abel]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hs) he)

/-- For a comparable-scale chord, the error from both rational input
centres is bounded by a fixed constant times the radius at precision
r-k. The constant is independent of the competitor and both centres. -/
theorem pinnedRadialDirection_from_comparable_chord_centers
    (x y z : PlanePoint) (hxy : x ≠ y) (hyz : y ≠ z)
    (heq : dist x y = dist x z)
    (qy qz : Fin 2 → ℚ) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k + 3 ≤ r) (hrk : r ≤ 2 * k)
    (hlow : dyadicRadius k ≤ dist y z)
    (hhigh : dist y z < dyadicRadius (k - 1))
    (hy : dist (rationalEuclideanPoint qy) y ≤ dyadicRadius r)
    (hz : dist (rationalEuclideanPoint qz) z ≤ dyadicRadius r) :
    ∃ sign : Bool,
      ‖rationalEuclideanPoint (rationalNormalFromCenters qy qz r sign) -
        pinnedRadialDirection x y‖ ≤
      (32 + 2 / dist x y) * dyadicRadius (r-k) := by
  obtain ⟨s, hs⟩ := pinnedRadialDirection_from_chord_centers x y z hxy hyz heq
    qy qz r k hk hkr hlow hhigh hy hz
  refine ⟨s, hs.trans ?_⟩
  have hk_le : k ≤ r := by omega
  have hh : dyadicRadius (k - 1) = 2 * dyadicRadius k := by
    unfold dyadicRadius
    rw [inv_pow, inv_pow]
    rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by
      nth_rw 1 [← Nat.sub_add_cancel hk]
      simp only [pow_succ]]
    rw [mul_inv_rev]
    ring
  have hscale : dyadicRadius k ≤ dyadicRadius (r-k) :=
    dyadicRadius_antitone (by omega)
  have hgeom : dist y z / dist x y ≤
      (2 / dist x y) * dyadicRadius (r-k) := by
    have hp : 0 < dist x y := dist_pos.mpr hxy
    have hl : dist y z ≤ 2 * dyadicRadius (r-k) := by linarith only [hhigh, hh, hscale]
    calc
      _ ≤ (2 * dyadicRadius (r-k)) / dist x y :=
        div_le_div_of_nonneg_right hl hp.le
      _ = _ := by ring
  have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ k * (2 : ℝ) ^ (r-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hdiv : 32 * (2 : ℝ) ^ (k-1) / (2 : ℝ) ^ r ≤
      32 * dyadicRadius (r-k) := by
    have hs : (2 : ℝ) ^ (k-1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc
      _ ≤ 32 * (2 : ℝ) ^ k / (2 : ℝ) ^ r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
      _ = _ := by rw [hpow]; unfold dyadicRadius; rw [inv_pow]; field_simp
  rw [add_mul]
  exact add_le_add hdiv hgeom

end

end Kolmogorov.PointToSet

