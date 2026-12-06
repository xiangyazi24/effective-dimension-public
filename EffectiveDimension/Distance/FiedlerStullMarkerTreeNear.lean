/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeCoding
import EffectiveDimension.Projections.StullOptimalOracleLemma12

/-!
# Nodes whose balls meet a dyadic cell are near its index

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

At precision `r` the tree is read at depth `nOf r`, where the stage scale is at least `r`, so the
balls of the nodes have radius at most `2^(-r)`. A node whose ball meets the open ball of radius
`2^(1-r)` around the corner with index `a` has its fine centre in a cell within three cells of the
cell `a`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

namespace MarkerTree

/-- The open ball of radius `2^(1-r)` around the corner of the dyadic cell with index `a`. -/
def cellBall (r : ℕ) (a : Fin 2 → ℤ) : Set PlanePoint :=
  Metric.ball (rationalEuclideanPoint (stullCornerVec r a)) (2 * dyadicRadius r)

theorem le_stageScale_nOf (r : ℕ) : r ≤ stageScale (nOf r) := by
  unfold nOf
  have h1 : r + 2 ≤ 2 ^ Nat.clog 2 (r + 2) := Nat.le_pow_clog (by norm_num) _
  have h2 : Nat.clog 2 (r + 2) ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (r + 2)) :=
    Nat.le_pow_clog (by norm_num) _
  have h3 : 2 ^ Nat.clog 2 (Nat.clog 2 (r + 2)) ≤
      2 ^ (Nat.clog 2 (Nat.clog 2 (r + 2)) + 1 + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [stageScale_eq]
  unfold stageLog
  have h4 : 2 ^ Nat.clog 2 (r + 2) ≤
      2 ^ 2 ^ (Nat.clog 2 (Nat.clog 2 (r + 2)) + 1 + 10) :=
    Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
  omega

theorem rad_le {A : Set ℕ} {r : ℕ} {u : List RawStage} (hu : u ∈ treeNodes A (nOf r)) :
    (tree A).rad u ≤ dyadicRadius r := by
  have hlen := length_of_mem_treeNodes hu
  cases u with
  | nil => simp [nOf] at hlen
  | cons t l =>
    have hl : l.length + 1 = nOf r := by simpa using hlen
    show dyadicRadius ((chainState (t :: l)).2 + 2) ≤ dyadicRadius r
    apply dyadicRadius_anti
    have h1 := le_stageScale_nOf r
    rw [← hl] at h1
    show r ≤ stageCeiling (levelOf (l.length + 1) t.2.2.1) + 2
    have hp : 0 < 2 ^ (stageLog (l.length + 1) - 7) := by positivity
    unfold stageCeiling levelOf
    omega

/-- The rational comparison of a cell index with the cell of a rational number. -/
theorem cell_near_aux (N H r : ℕ) (a : ℤ) (R : ℚ) (hR : R = (N : ℚ) / 2 ^ H)
    (h : |(R : ℝ) - (((a : ℚ) * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ)| < 3 * dyadicRadius r) :
    (a : ℚ) - 3 ≤ ((N * 2 ^ r / 2 ^ H : ℕ) : ℚ) ∧ ((N * 2 ^ r / 2 ^ H : ℕ) : ℚ) ≤ a + 3 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = N * 2 ^ r / 2 ^ H := ⟨_, rfl⟩
  rw [← hc]
  have h' : |R - (a : ℚ) * ((2 : ℚ) ^ r)⁻¹| < 3 * ((2 : ℚ)⁻¹) ^ r := by
    unfold dyadicRadius at h
    have h2 : |((R - (a : ℚ) * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ)| < ((3 * ((2 : ℚ)⁻¹) ^ r : ℚ) : ℝ) := by
      push_cast at h ⊢
      exact h
    exact_mod_cast h2
  have hpow : (0 : ℚ) < 2 ^ r := by positivity
  have hX : |(N : ℚ) * 2 ^ r / 2 ^ H - a| < 3 := by
    have e : (N : ℚ) * 2 ^ r / 2 ^ H - a = (R - (a : ℚ) * ((2 : ℚ) ^ r)⁻¹) * 2 ^ r := by
      rw [hR]; field_simp
    rw [e, abs_mul, abs_of_pos hpow]
    calc |R - (a : ℚ) * ((2 : ℚ) ^ r)⁻¹| * 2 ^ r < 3 * ((2 : ℚ)⁻¹) ^ r * 2 ^ r :=
          mul_lt_mul_of_pos_right h' hpow
      _ = 3 := by rw [inv_pow, mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one]
  have hc1 : (c : ℚ) ≤ (N : ℚ) * 2 ^ r / 2 ^ H := by
    have := Nat.cast_div_le (α := ℚ) (m := N * 2 ^ r) (n := 2 ^ H)
    rw [← hc] at this
    push_cast at this
    exact this
  have hc2 : (N : ℚ) * 2 ^ r / 2 ^ H < (c : ℚ) + 1 := by
    have hlt := Nat.lt_mul_div_succ (N * 2 ^ r) (show 0 < 2 ^ H by positivity)
    rw [← hc] at hlt
    have : ((N * 2 ^ r : ℕ) : ℚ) < ((2 ^ H * (c + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
    push_cast at this
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp hX
  refine ⟨?_, by linarith⟩
  have hint : (a : ℤ) - 4 < (c : ℤ) := by
    have : ((a - 4 : ℤ) : ℚ) < ((c : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  have h3 : (a : ℤ) - 3 ≤ (c : ℤ) := by omega
  have h4 : ((a - 3 : ℤ) : ℚ) ≤ ((c : ℤ) : ℚ) := by exact_mod_cast h3
  push_cast at h4
  exact h4

/-- A node of depth `nOf r` whose ball meets the cell ball of `a` is near `a`. -/
theorem near_of_ball_meets {A : Set ℕ} {r : ℕ} {a : Fin 2 → ℤ} {u : List RawStage}
    (hu : u ∈ treeNodes A (nOf r)) (hne : ((tree A).ball u ∩ cellBall r a).Nonempty) :
    candNearB u r a = true := by
  obtain ⟨hok, -⟩ := listWeight_le A _ u hu
  have hlen := length_of_mem_treeNodes hu
  obtain ⟨⟨h0, h1⟩, -⟩ := candState_coords u hok
  obtain ⟨x, hx1, hx2⟩ := hne
  have hrad := rad_le hu
  have hd : dist ((euclideanPresentation 2).ι (ratVecCode (chainState u).1))
      (rationalEuclideanPoint (stullCornerVec r a)) < 3 * dyadicRadius r := by
    have e1 : dist x ((euclideanPresentation 2).ι (ratVecCode (chainState u).1)) ≤
        dyadicRadius ((chainState u).2 + 2) := Metric.mem_closedBall.mp hx1
    have e2 : dist x (rationalEuclideanPoint (stullCornerVec r a)) < 2 * dyadicRadius r :=
      Metric.mem_ball.mp hx2
    have e3 : dyadicRadius ((chainState u).2 + 2) ≤ dyadicRadius r := hrad
    calc _ ≤ dist ((euclideanPresentation 2).ι (ratVecCode (chainState u).1)) x +
          dist x (rationalEuclideanPoint (stullCornerVec r a)) := dist_triangle _ _ _
      _ < 3 * dyadicRadius r := by rw [dist_comm]; linarith
  have hcoord : ∀ j : Fin 2, |(((chainState u).1 j : ℚ) : ℝ) -
      (((stullCornerVec r a j : ℚ)) : ℝ)| < 3 * dyadicRadius r := by
    intro j
    have := abs_coord_sub_le_dist ((euclideanPresentation 2).ι (ratVecCode (chainState u).1))
      (rationalEuclideanPoint (stullCornerVec r a)) j
    rw [ι_ratVecCode_apply, rationalEuclideanPoint_apply] at this
    exact this.trans_lt hd
  have c0 := cell_near_aux (candState u).1 (candState u).2.2.1 r (a 0) ((chainState u).1 0) h0
    (by simpa [stullCornerVec] using hcoord 0)
  have c1 := cell_near_aux (candState u).2.1 (candState u).2.2.1 r (a 1) ((chainState u).1 1) h1
    (by simpa [stullCornerVec] using hcoord 1)
  unfold candNearB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hlen, hok⟩, c0.1⟩, c0.2⟩, c1.1⟩, c1.2⟩

end MarkerTree

end

end Kolmogorov.PointToSet
