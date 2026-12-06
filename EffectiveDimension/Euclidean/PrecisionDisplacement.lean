/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Dyadic displacements refine rational approximants

A rational point q within dyadic radius a of a point z is moved by a signed dyadic displacement.
Its integer digits b j sit at scale 2^-(a+h+s), where s is the dyadic grid shift of the
dimension d, and satisfy -2^(h+s) ≤ b j < 2^(h+s). The translated rational point lies within
dyadic radius a+h of z.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, supporting estimates for Lemmas A.5 and A.6.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem displacement_sqrt_lt (d : ℕ) :
    Real.sqrt d < (2 : ℝ) ^ dyadicGridShift d := by
  let P : ℝ := (2 : ℝ) ^ Nat.clog 2 d
  have hP : (1 : ℝ) ≤ P := by
    dsimp [P]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hd : (d : ℝ) ≤ P := by
    dsimp [P]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) d
  have hPnonneg : (0 : ℝ) ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hP hPnonneg
    nlinarith
  have hroot : Real.sqrt d ≤ P :=
    (Real.sqrt_le_iff).2 ⟨hPnonneg, hd.trans hP2⟩
  calc
    Real.sqrt d ≤ P := hroot
    _ < P * 4 := by nlinarith
    _ = (2 : ℝ) ^ dyadicGridShift d := by
      dsimp [P, dyadicGridShift]
      rw [pow_add]
      norm_num

/-- A signed dyadic displacement based at an arbitrary rational point. -/
def rationalDyadicTranslate {d : ℕ} (q : Fin d → ℚ) (k : ℕ)
    (b : Fin d → ℤ) : Fin d → ℚ :=
  fun j => q j + (b j : ℚ) * (2 : ℚ)⁻¹ ^ k

/-- An open coarse ball admits a fine rational translate of its rational
center. Each signed displacement digit fits exactly
`h + dyadicGridShift d + 1` bits after adding the common offset. -/
theorem exists_rationalDyadicTranslate_refinement
    {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℚ)
    (a h : ℕ) (hq : dist (rationalEuclideanPoint q) z < dyadicRadius a) :
    ∃ b : Fin d → ℤ,
      (∀ j, -(2 : ℤ) ^ (h + dyadicGridShift d) ≤ b j ∧
        b j < (2 : ℤ) ^ (h + dyadicGridShift d)) ∧
      dist (rationalEuclideanPoint
        (rationalDyadicTranslate q (a + h + dyadicGridShift d) b)) z <
        dyadicRadius (a + h) := by
  let k := a + h + dyadicGridShift d
  let P : ℝ := (2 : ℝ) ^ k
  have hP : 0 < P := by dsimp [P]; positivity
  let b : Fin d → ℤ := fun j => ⌊(z j - (q j : ℝ)) * P⌋
  refine ⟨b, ?_, ?_⟩
  · intro j
    have hcoord : |z j - (q j : ℝ)| < dyadicRadius a := by
      have hi := PiLp.norm_apply_le (z - rationalEuclideanPoint q) j
      rw [← dist_eq_norm, dist_comm] at hi
      simp only [PiLp.sub_apply, rationalEuclideanPoint_apply, Real.norm_eq_abs] at hi
      exact hi.trans_lt hq
    have hmul : dyadicRadius a * P = (2 : ℝ) ^ (h + dyadicGridShift d) := by
      dsimp [dyadicRadius, P, k]
      rw [inv_pow]
      rw [Nat.add_assoc, pow_add]
      field_simp
    have hb : |(z j - (q j : ℝ)) * P| < (2 : ℝ) ^ (h + dyadicGridShift d) := by
      rw [abs_mul, abs_of_pos hP, ← hmul]
      exact mul_lt_mul_of_pos_right hcoord hP
    refine ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩
    · push_cast
      exact (abs_lt.mp hb).1.le
    · push_cast
      exact (abs_lt.mp hb).2
  · have hcoord (j : Fin d) :
        dist ((rationalDyadicTranslate q k b j : ℚ) : ℝ) (z j) ≤
          dyadicRadius k := by
      have h₁ := Int.floor_le ((z j - (q j : ℝ)) * P)
      have h₂ := Int.lt_floor_add_one ((z j - (q j : ℝ)) * P)
      change (b j : ℝ) ≤ (z j - (q j : ℝ)) * P at h₁
      change (z j - (q j : ℝ)) * P < (b j : ℝ) + 1 at h₂
      have hlow := (div_le_iff₀ hP).mpr h₁
      have hhigh := (lt_div_iff₀ hP).mpr h₂
      rw [add_div] at hhigh
      rw [Real.dist_eq, abs_le]
      simp only [rationalDyadicTranslate, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      rw [dyadicRadius, inv_pow]
      change -(P⁻¹) ≤ (q j : ℝ) + (b j : ℝ) * P⁻¹ - z j ∧
        (q j : ℝ) + (b j : ℝ) * P⁻¹ - z j ≤ P⁻¹
      rw [div_eq_mul_inv] at hlow
      simp only [div_eq_mul_inv, one_mul] at hhigh
      have hnonneg : 0 ≤ P⁻¹ := inv_nonneg.mpr hP.le
      constructor <;> linarith
    have hdist : dist (rationalEuclideanPoint (rationalDyadicTranslate q k b)) z ≤
        Real.sqrt d * dyadicRadius k := by
      rw [EuclideanSpace.dist_eq]
      simp only [rationalEuclideanPoint_apply]
      calc
        Real.sqrt (∑ j : Fin d, dist ((rationalDyadicTranslate q k b j : ℚ) : ℝ)
            (z j) ^ 2) ≤ Real.sqrt (∑ _j : Fin d, dyadicRadius k ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro j _
          have hp : 0 ≤ dist ((rationalDyadicTranslate q k b j : ℚ) : ℝ)
              (z j) := dist_nonneg
          nlinarith [hcoord j]
        _ = Real.sqrt d * dyadicRadius k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq]
          unfold dyadicRadius
          positivity
    have hshift :
        (2 : ℝ) ^ dyadicGridShift d * dyadicRadius k = dyadicRadius (a + h) := by
      dsimp [k, dyadicRadius]
      rw [pow_add, inv_pow (2 : ℝ) (dyadicGridShift d)]
      field_simp
    apply hdist.trans_lt
    rw [← hshift]
    apply mul_lt_mul_of_pos_right (displacement_sqrt_lt d)
    unfold dyadicRadius
    positivity

end Kolmogorov.PointToSet
