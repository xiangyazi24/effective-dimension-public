/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Description cost of a finite hitting family

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. Combining an upper bound on the number of possible emissions with
the finite header cost bounds the complexity of one compatible candidate.
-/

namespace Kolmogorov.PointToSet

/-- The number of sampling rounds sufficient for the dyadic query family.
Lutz–Stull, arXiv:1612.00143v3, Lemma 6, effective hitting. -/
def lineEnumerationHittingRounds (B r : ℕ) : ℕ := 2 * r + (2 * B + 1) ^ 2

/-- The dyadic query count is strictly below the exponential of the round count.
Lutz–Stull, arXiv:1612.00143v3, Lemma 6, effective hitting. -/
theorem lineEnumerationHittingRounds_bound (B r : ℕ) :
    ((2 * B + 1) * 2 ^ r) ^ 2 < 2 ^ lineEnumerationHittingRounds B r := by
  rw [mul_pow, ← pow_mul, lineEnumerationHittingRounds, pow_add, Nat.mul_comm 2 r]
  rw [Nat.mul_comm (2 ^ (r * 2))]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

private theorem lineHit_log_linear (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have h : (r + 2 : ℕ) ≤ 2 ^ (r + 2) := Nat.lt_two_pow_self.le
  have hReal : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by exact_mod_cast h
  calc
    _ ≤ Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hReal
    _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num

private theorem lineHit_log_card_bound (B D r k ell N : ℕ) (hk : k ≤ D * (r + 2))
    (hN : 0 < N)
    (hcard : N ≤ 2 * lineEnumerationHittingRounds B r * (k + 1 + 1) ^ 2 * 2 ^ (k + 1 - ell)) :
    Real.logb 2 (N : ℝ) ≤ ((k + 1 - ell : ℕ) : ℝ) +
      3 * Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 (2 * ((2 * (B : ℝ) + 1) ^ 2 + 2) * ((D : ℝ) + 1) ^ 2) := by
  let R := (r : ℝ) + 2
  let A := (2 * (B : ℝ) + 1) ^ 2 + 2
  let U := (D : ℝ) + 1
  let X := (k + 1 - ell : ℕ)
  let C := 2 * A * U ^ 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hC : 0 < C := by dsimp only [C, A, U]; positivity
  have hL : (lineEnumerationHittingRounds B r : ℝ) ≤ A * R := by
    simp only [lineEnumerationHittingRounds, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    dsimp only [A, R]
    nlinarith only [mul_nonneg (sq_nonneg (2 * (B : ℝ) + 1)) (Nat.cast_nonneg (α := ℝ) r),
      sq_nonneg (2 * (B : ℝ) + 1)]
  have hK : (k : ℝ) + 1 + 1 ≤ U * R := by
    have h : (k : ℝ) ≤ (D : ℝ) * R := by dsimp only [R]; exact_mod_cast hk
    change (k : ℝ) ≤ (D : ℝ) * ((r : ℝ) + 2) at h
    dsimp only [U, R]
    rw [add_mul, one_mul]
    linarith only [h, Nat.cast_nonneg (α := ℝ) r]
  have hbound : (N : ℝ) ≤ C * R ^ 3 * (2 : ℝ) ^ X := by
    have hc : (N : ℝ) ≤ 2 * (lineEnumerationHittingRounds B r : ℝ) * ((k : ℝ) + 1 + 1) ^ 2 * (2 : ℝ) ^ X := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        using (Nat.cast_le (α := ℝ)).2 hcard
    refine hc.trans ?_
    calc
      _ ≤ (2 * (A * R)) * (U * R) ^ 2 * (2 : ℝ) ^ X := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hL (by norm_num))
          (pow_le_pow_left₀ (by positivity) hK 2)
          (by positivity) (by dsimp only [A, R]; positivity)
      _ = _ := by dsimp only [C]; ring
  have hRN : (N : ℝ) > 0 := Nat.cast_pos.mpr hN
  calc
    _ ≤ Real.logb 2 (C * R ^ 3 * (2 : ℝ) ^ X) :=
      Real.logb_le_logb_of_le (by norm_num) hRN hbound
    _ = _ := by
      change _ = (X : ℝ) + 3 * Real.logb 2 R + Real.logb 2 C
      rw [Real.logb_mul (by positivity : C * R ^ 3 ≠ 0) (by positivity : (2 : ℝ) ^ X ≠ 0),
        Real.logb_mul hC.ne' (pow_ne_zero 3 hR.ne'), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring

private theorem lineHit_log_header_bound (length : ℕ → ℕ → ℕ → ℕ)
    (hLength : ∀ (r k ell R : ℕ), r ≤ R → k ≤ R → ell ≤ R →
      (length r k ell : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) * 5 + 7)
    (D r k ell : ℕ) (hk : k ≤ D * (r + 2)) (hell : ell ≤ k + 1) :
    (length r k ell : ℝ) ≤
      5 * Real.logb 2 ((r : ℝ) + 2) + (5 * Real.logb 2 ((D : ℝ) + 2) + 7) := by
  let R := (D + 1) * (r + 2)
  have hR : D * (r + 2) + (r + 2) = R := by dsimp only [R]; ring
  have hr : r ≤ R := by omega
  have hkR : k ≤ R := by omega
  have heR : ell ≤ R := by omega
  have hlen := hLength r k ell R hr hkR heR
  let x := (r : ℝ) + 2
  let u := (D : ℝ) + 2
  have hx : 0 < x := by dsimp only [x]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  have hCompare : (R : ℝ) + 2 ≤ u * x := by
    simp only [R, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, x, u]
    rw [add_mul, add_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hLog : Real.logb 2 ((R : ℝ) + 2) ≤ Real.logb 2 u + Real.logb 2 x := by
    rw [← Real.logb_mul hu.ne' hx.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hCompare
  linarith only [hlen, hLog]

/-- The logarithm of a compatible pool cancels the saving in the emission
count, leaving the program budget and logarithmic framing overhead.
Lutz–Stull, arXiv:1612.00143v3, Lemma 6, description cost. -/
theorem lineEnumerationHitting_total_cost (B D : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (length : ℕ → ℕ → ℕ → ℕ)
    (hLength : ∀ (r k ell R : ℕ), r ≤ R → k ≤ R → ell ≤ R →
      (length r k ell : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) * 5 + 7) :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ r k ell N F : ℕ, k ≤ D * (r + 2) → ell ≤ k + 1 → 0 < N → 0 < F →
        N ≤ 2 * lineEnumerationHittingRounds B r * (k + 1 + 1) ^ 2 * 2 ^ (k + 1 - ell) →
        F < 2 ^ (ell + 1) →
        Real.logb 2 (N : ℝ) + 2 * (length r k ell : ℝ) + 2 +
          2 * Real.logb 2 (Real.logb 2 (N : ℝ) + 2 * (length r k ell : ℝ) + 3) + C +
          Real.logb 2 (F : ℝ) ≤ (k : ℝ) + E * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  let cN := Real.logb 2 (2 * ((2 * (B : ℝ) + 1) ^ 2 + 2) * ((D : ℝ) + 1) ^ 2)
  let cH := 5 * Real.logb 2 ((D : ℝ) + 2) + 7
  let V := (D : ℝ) + 17 + cN + 2 * cH
  have hcN : 0 ≤ cN := by
    apply Real.logb_nonneg (by norm_num)
    have hB : 1 ≤ 2 * (B : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) B]
    have hD : 1 ≤ (D : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) D]
    have hB' : 1 ≤ (2 * (B : ℝ) + 1) ^ 2 := one_le_pow₀ hB
    have hD' : 1 ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ hD
    have hP : 1 ≤ (2 * (B : ℝ) + 1) ^ 2 + 2 := by linarith only [hB']
    have hp : 1 ≤ ((2 * (B : ℝ) + 1) ^ 2 + 2) * ((D : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hP hD'
    calc
      (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ ≤ 2 * (((2 * (B : ℝ) + 1) ^ 2 + 2) * ((D : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring
  have hcH : 0 ≤ cH := by
    have h : 0 ≤ Real.logb 2 ((D : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) D])
    dsimp only [cH]
    linarith only [h]
  have hV : 1 ≤ V := by dsimp only [V]; linarith only [hcN, hcH, Nat.cast_nonneg (α := ℝ) D]
  let cV := Real.logb 2 V
  have hcV : 0 ≤ cV := Real.logb_nonneg (by norm_num) hV
  let M := 4 + cN + 2 * cH + 2 * cV + C
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨15 + M, by positivity, ?_⟩
  intro r k ell N F hk hell hN hF hcard hFbound
  let R := (r : ℝ) + 2
  let l := Real.logb 2 R
  let H := length r k ell
  have hR : 1 ≤ R := by dsimp only [R]; linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) hR
  have hlR : l ≤ R := lineHit_log_linear r
  have hlogN : Real.logb 2 (N : ℝ) ≤ (k : ℝ) + 1 - ell + 3 * l + cN := by
    have h := lineHit_log_card_bound B D r k ell N hk hN hcard
    rw [Nat.cast_sub hell, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hlogF : Real.logb 2 (F : ℝ) ≤ (ell : ℝ) + 1 := by
    have hb : (F : ℝ) ≤ (2 : ℝ) ^ (ell + 1) := by exact_mod_cast hFbound.le
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (ell + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hF) hb
      _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlen : (H : ℝ) ≤ 5 * l + cH :=
    lineHit_log_header_bound length hLength D r k ell hk hell
  have hNk : (k : ℝ) ≤ D * R := by dsimp only [R]; exact_mod_cast hk
  have hLogSize : Real.logb 2 (N : ℝ) + 2 * (H : ℝ) + 3 ≤ V * R := by
    have hc : 4 + cN + 2 * cH ≤ (4 + cN + 2 * cH) * R :=
      le_mul_of_one_le_right (by positivity) hR
    dsimp only [V]
    nlinarith only [hc, hlogN, hlen, hNk, hlR, Nat.cast_nonneg (α := ℝ) ell]
  have hLogPos : 0 < Real.logb 2 (N : ℝ) + 2 * (H : ℝ) + 3 := by
    have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N from hN))
    linarith only [h, Nat.cast_nonneg (α := ℝ) H]
  have hLog : Real.logb 2 (Real.logb 2 (N : ℝ) + 2 * (H : ℝ) + 3) ≤ cV + l := by
    change _ ≤ Real.logb 2 V + Real.logb 2 R
    rw [← Real.logb_mul (by linarith : V ≠ 0) (by linarith : R ≠ 0)]
    exact Real.logb_le_logb_of_le (by norm_num) hLogPos hLogSize
  change _ ≤ (k : ℝ) + (15 + M) * (l + 1)
  have hMul : 0 ≤ M * l := mul_nonneg hM hl
  nlinarith only [hlogN, hlogF, hlen, hLog, hMul, hM,
    show M = 4 + cN + 2 * cH + 2 * cV + C from rfl]

end Kolmogorov.PointToSet
