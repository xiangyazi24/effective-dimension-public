/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.FurstenbergDirectionDimension
import EffectiveDimension.Line.FurstenbergSets
import EffectiveDimension.Kakeya.SegmentGeometry
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Rational normalization of slopes and the dimension of unit directions

The rational dyadic-floor and integer-square-root approximation computes
a unit direction to prescribed precision. Normalization on the affine
slice of the plane with first coordinate one is 1-Lipschitz. The
resulting computable decoder transfers oracle-relative descriptions of
a slope to descriptions of either oriented unit direction.

Lutz–Stull (2020), Section 4, Theorem 4.3.
-/

namespace Kolmogorov.PointToSet

open Filter Kolmogorov
open scoped Topology ENNReal Computability

private def directionScale (r : ℕ) : ℕ := 2 ^ (r + 4)

private def directionFloor (q : ℚ) (r : ℕ) : ℕ :=
  ratDyadicFloor (1 + q ^ 2) (2 * (r + 4))

private def directionRoot (q : ℚ) (r : ℕ) : ℕ :=
  Nat.sqrt (directionFloor q r)

private theorem directionScale_pos (r : ℕ) : 0 < directionScale r := by
  unfold directionScale
  positivity

private theorem directionScale_power (r : ℕ) :
    ((2 ^ (2 * (r + 4)) : ℕ) : ℚ) =
      (directionScale r : ℚ) ^ 2 := by
  change (((2 ^ (2 * (r + 4)) : ℕ) : ℚ)) =
    (((2 ^ (r + 4) : ℕ) : ℚ)) ^ 2
  rw [mul_comm 2 (r + 4), pow_mul]
  norm_cast

private theorem directionFloor_eq_floor (q : ℚ) (r : ℕ) :
    directionFloor q r =
      ⌊(1 + q ^ 2) * (directionScale r : ℚ) ^ 2⌋₊ := by
  unfold directionFloor
  rw [ratDyadicFloor_eq_floor]
  rw [directionScale_power]

private theorem directionRoot_ge_scale (q : ℚ) (r : ℕ) :
    directionScale r ≤ directionRoot q r := by
  unfold directionRoot
  apply Nat.le_sqrt.mpr
  rw [← pow_two]
  rw [directionFloor_eq_floor]
  apply Nat.le_floor
  have hq : (1 : ℚ) ≤ 1 + q ^ 2 := by
    nlinarith [sq_nonneg q]
  have hs : (0 : ℚ) ≤ (directionScale r : ℚ) ^ 2 := sq_nonneg _
  calc
    ((directionScale r ^ 2 : ℕ) : ℚ) =
        (1 : ℚ) * (directionScale r : ℚ) ^ 2 := by norm_num
    _ ≤ (1 + q ^ 2) * (directionScale r : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right hq hs

private theorem directionRoot_pos (q : ℚ) (r : ℕ) :
    0 < directionRoot q r :=
  (directionScale_pos r).trans_le (directionRoot_ge_scale q r)

private theorem directionRoot_interval (q : ℚ) (r : ℕ) :
    (directionRoot q r : ℝ) ≤
      (directionScale r : ℝ) * Real.sqrt (1 + (q : ℝ) ^ 2) ∧
    (directionScale r : ℝ) * Real.sqrt (1 + (q : ℝ) ^ 2) <
      (directionRoot q r : ℝ) + 1 := by
  have hfloQ :
      (directionFloor q r : ℚ) ≤
        (1 + q ^ 2) * (directionScale r : ℚ) ^ 2 := by
    rw [directionFloor_eq_floor]
    exact Nat.floor_le (by positivity)
  have hfhiQ :
      (1 + q ^ 2) * (directionScale r : ℚ) ^ 2 <
        (directionFloor q r : ℚ) + 1 := by
    rw [directionFloor_eq_floor]
    exact Nat.lt_floor_add_one _
  have hflo :
      (directionFloor q r : ℝ) ≤
        (1 + (q : ℝ) ^ 2) * (directionScale r : ℝ) ^ 2 := by
    exact_mod_cast hfloQ
  have hfhi :
      (1 + (q : ℝ) ^ 2) * (directionScale r : ℝ) ^ 2 <
        (directionFloor q r : ℝ) + 1 := by
    exact_mod_cast hfhiQ
  have hlowNat :
      directionRoot q r ^ 2 ≤ directionFloor q r := by
    simpa only [directionRoot] using Nat.sqrt_le' (directionFloor q r)
  have hhighNat :
      directionFloor q r + 1 ≤ (directionRoot q r + 1) ^ 2 := by
    simpa only [directionRoot] using Nat.succ_le_succ_sqrt' (directionFloor q r)
  have hlow :
      (directionRoot q r : ℝ) ^ 2 ≤
        (directionFloor q r : ℝ) := by
    exact_mod_cast hlowNat
  have hhigh :
      (directionFloor q r : ℝ) + 1 ≤
        ((directionRoot q r : ℝ) + 1) ^ 2 := by
    exact_mod_cast hhighNat
  have hsq :
      (Real.sqrt (1 + (q : ℝ) ^ 2)) ^ 2 =
        1 + (q : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hmulSq :
      ((directionScale r : ℝ) * Real.sqrt (1 + (q : ℝ) ^ 2)) ^ 2 =
        (1 + (q : ℝ) ^ 2) * (directionScale r : ℝ) ^ 2 := by
    rw [mul_pow, hsq]
    ring
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (directionRoot q r : ℝ) ^ 2 ≤
          (directionFloor q r : ℝ) := hlow
      _ ≤ (1 + (q : ℝ) ^ 2) * (directionScale r : ℝ) ^ 2 := hflo
      _ = ((directionScale r : ℝ) *
            Real.sqrt (1 + (q : ℝ) ^ 2)) ^ 2 := hmulSq.symm
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    calc
      ((directionScale r : ℝ) * Real.sqrt (1 + (q : ℝ) ^ 2)) ^ 2 =
          (1 + (q : ℝ) ^ 2) * (directionScale r : ℝ) ^ 2 := hmulSq
      _ < (directionFloor q r : ℝ) + 1 := hfhi
      _ ≤ ((directionRoot q r : ℝ) + 1) ^ 2 := hhigh

private theorem directionScale_computable :
    Computable directionScale := by
  have hplus : Computable (fun r : ℕ => r + 4) := by
    have h := Primrec.nat_add.to_comp.comp
      (Computable.id : Computable (id : ℕ → ℕ))
      (Computable.const 4)
    exact h
  have h := comp_pow.comp hplus
  exact h

private theorem directionFloor_computable :
    Computable (fun z : ℚ × ℕ => directionFloor z.1 z.2) := by
  have hfst : Computable (@Prod.fst ℚ ℕ) := Computable.fst
  have hsnd : Computable (@Prod.snd ℚ ℕ) := Computable.snd
  have hmul : Computable (fun z : ℚ × ℕ => z.1 * z.1) := by
    have h := computable₂_ratMul.comp hfst hfst
    exact h
  have hq : Computable (fun z : ℚ × ℕ => (1 : ℚ) + z.1 ^ 2) := by
    have h := computable₂_ratAdd.comp (Computable.const 1) hmul
    simpa only [pow_two] using h
  have hrplus : Computable (fun z : ℚ × ℕ => z.2 + 4) := by
    have h := Primrec.nat_add.to_comp.comp hsnd (Computable.const 4)
    exact h
  have hr : Computable (fun z : ℚ × ℕ => 2 * (z.2 + 4)) := by
    have h := Primrec.nat_mul.to_comp.comp (Computable.const 2) hrplus
    exact h
  have h := computable_ratDyadicFloor.comp hq hr
  exact h.of_eq (fun z => rfl)

private theorem directionRoot_computable :
    Computable (fun z : ℚ × ℕ => directionRoot z.1 z.2) := by
  have h := Primrec.nat_sqrt.to_comp.comp directionFloor_computable
  exact h.of_eq (fun z => rfl)

/-- Rational coordinates of an approximation to the normalized
direction of slope q at dyadic precision r.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
def rationalSlopeDirection (q : ℚ) (r : ℕ) : Fin 2 → ℚ :=
  fun j =>
    if j = 0 then
      (directionScale r : ℚ) / (directionRoot q r : ℚ)
    else
      q * (directionScale r : ℚ) / (directionRoot q r : ℚ)

/-- The rational normalization decoder is computable in the rational
slope and natural precision. Lutz–Stull (2020), Section 4,
proof of Theorem 4.3. -/
theorem rationalSlopeDirection_computable :
    Computable (fun z : ℚ × ℕ => rationalSlopeDirection z.1 z.2) := by
  have hfst : Computable (@Prod.fst ℚ ℕ) := Computable.fst
  have hsnd : Computable (@Prod.snd ℚ ℕ) := Computable.snd
  have hscale : Computable (fun z : ℚ × ℕ => directionScale z.2) := by
    have h := directionScale_computable.comp hsnd
    exact h
  have hroot : Computable (fun z : ℚ × ℕ => directionRoot z.1 z.2) :=
    directionRoot_computable
  have hnumScale : Computable (fun z : ℚ × ℕ =>
      (directionScale z.2 : ℤ)) := by
    have h := ComputableReals.primrec_natCastInt.to_comp.comp hscale
    exact h
  have hfirst : Computable (fun z : ℚ × ℕ =>
      (directionScale z.2 : ℚ) / (directionRoot z.1 z.2 : ℚ)) := by
    apply computable_of_num_den
      (N := fun z : ℚ × ℕ => (directionScale z.2 : ℤ))
      (D := fun z : ℚ × ℕ => directionRoot z.1 z.2)
      hnumScale hroot (fun z => directionRoot_pos z.1 z.2)
    intro z
    simp only [Int.cast_natCast]
  have hnum : Computable (fun z : ℚ × ℕ =>
      z.1.num * (directionScale z.2 : ℤ)) := by
    have hnumPart := computable_ratNum.comp hfst
    have h := primrec_intMul.to_comp.comp hnumPart hnumScale
    exact h
  have hden : Computable (fun z : ℚ × ℕ =>
      z.1.den * directionRoot z.1 z.2) := by
    have hdenPart := computable_ratDen.comp hfst
    have h := Primrec.nat_mul.to_comp.comp hdenPart hroot
    exact h
  have hsecond : Computable (fun z : ℚ × ℕ =>
      z.1 * (directionScale z.2 : ℚ) / (directionRoot z.1 z.2 : ℚ)) := by
    apply computable_of_num_den
      (N := fun z : ℚ × ℕ =>
        z.1.num * (directionScale z.2 : ℤ))
      (D := fun z : ℚ × ℕ =>
        z.1.den * directionRoot z.1 z.2)
      hnum hden
    · intro z
      exact Nat.mul_pos z.1.pos (directionRoot_pos z.1 z.2)
    · intro z
      have hq :
          (z.1.num : ℚ) = z.1 * (z.1.den : ℚ) :=
        (Rat.mul_den_eq_num z.1).symm
      have hrootne : (directionRoot z.1 z.2 : ℚ) ≠ 0 := by
        exact_mod_cast (directionRoot_pos z.1 z.2).ne'
      have hdenne : (z.1.den : ℚ) ≠ 0 := by
        exact_mod_cast z.1.den_nz
      push_cast
      rw [hq]
      field_simp [hrootne, hdenne]
  have hcoord (j : Fin 2) :
      Computable (fun z : ℚ × ℕ => rationalSlopeDirection z.1 z.2 j) := by
    fin_cases j
    · simpa [rationalSlopeDirection, Fin.zero_eta] using hfirst
    · simpa [rationalSlopeDirection, Fin.mk_one] using hsecond
  have h := computable_rational_coordinates
    (fun z : ℚ × ℕ => rationalSlopeDirection z.1 z.2) hcoord
  exact h

private theorem rationalSlopeDirection_point (q : ℚ) (r : ℕ) :
    rationalEuclideanPoint (rationalSlopeDirection q r) =
      ((directionScale r : ℝ) / (directionRoot q r : ℝ)) •
        kakeyaPlanePoint 1 (q : ℝ) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · simp [rationalSlopeDirection, Fin.zero_eta, kakeyaPlanePoint_zero,
      PiLp.smul_apply, smul_eq_mul]
  · simp [rationalSlopeDirection, Fin.mk_one, kakeyaPlanePoint_one,
      PiLp.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]

/-- The normalized slope direction agrees coordinatewise with
the scalar normalization of the vector (1,m).
Lutz–Stull (2020), Section 4, Theorem 4.3. -/
private theorem kakeyaDirection_as_normalized (m : ℝ) :
    kakeyaDirection m =
      (Real.sqrt (1 + m ^ 2))⁻¹ • kakeyaPlanePoint 1 m := by
  apply PiLp.ext
  intro j
  fin_cases j
  · simp only [Fin.zero_eta, kakeyaDirection_zero,
      PiLp.smul_apply, kakeyaPlanePoint_zero,
      smul_eq_mul, mul_one]
  · simp only [Fin.mk_one, kakeyaDirection_one,
      PiLp.smul_apply, kakeyaPlanePoint_one,
      smul_eq_mul]

/-- The rational dyadic-square-root decoder approximates
the positively oriented unit vector of rational slope q with
Euclidean error at most 2^(-(r+1)).
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem rationalSlopeDirection_dist (q : ℚ) (r : ℕ) :
    dist (rationalEuclideanPoint (rationalSlopeDirection q r))
      ((Real.sqrt (1 + (q : ℝ) ^ 2))⁻¹ •
        kakeyaPlanePoint 1 (q : ℝ)) ≤ dyadicRadius (r + 1) := by
  have hscale : (0 : ℝ) < (directionScale r : ℝ) := by
    exact_mod_cast directionScale_pos r
  have hroot : (0 : ℝ) < (directionRoot q r : ℝ) := by
    exact_mod_cast directionRoot_pos q r
  have hrootge : (directionScale r : ℝ) ≤ (directionRoot q r : ℝ) := by
    exact_mod_cast directionRoot_ge_scale q r
  have hWpos : 0 < Real.sqrt (1 + (q : ℝ) ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hWsq : (Real.sqrt (1 + (q : ℝ) ^ 2)) ^ 2 =
      1 + (q : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  obtain ⟨hlo, hhi⟩ := directionRoot_interval q r
  have hnorm :
      ‖kakeyaPlanePoint 1 (q : ℝ)‖ =
        Real.sqrt (1 + (q : ℝ) ^ 2) := by
    calc
      ‖kakeyaPlanePoint 1 (q : ℝ)‖ =
          Real.sqrt (‖kakeyaPlanePoint 1 (q : ℝ)‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt (1 + (q : ℝ) ^ 2) := by
        rw [kakeyaPlanePoint_norm_sq]
        ring
  have hcoef :
      0 ≤ (directionScale r : ℝ) / (directionRoot q r : ℝ) -
          (Real.sqrt (1 + (q : ℝ) ^ 2))⁻¹ := by
    apply sub_nonneg.mpr
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hWpos hroot).mpr
    nlinarith only [hlo]
  have hmetric :
      dist (rationalEuclideanPoint (rationalSlopeDirection q r))
          ((Real.sqrt (1 + (q : ℝ) ^ 2))⁻¹ •
            kakeyaPlanePoint 1 (q : ℝ)) =
        ((directionScale r : ℝ) *
              Real.sqrt (1 + (q : ℝ) ^ 2) -
            (directionRoot q r : ℝ)) /
              (directionRoot q r : ℝ) := by
    rw [rationalSlopeDirection_point]
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hcoef, hnorm]
    field_simp [hroot.ne', hWpos.ne']
  have hquot :
      ((directionScale r : ℝ) *
          Real.sqrt (1 + (q : ℝ) ^ 2) -
        (directionRoot q r : ℝ)) /
          (directionRoot q r : ℝ) <
        1 / (directionScale r : ℝ) := by
    apply (div_lt_div_iff₀ hroot hscale).mpr
    have hmul := mul_lt_mul_of_pos_right
      (show (directionScale r : ℝ) *
        Real.sqrt (1 + (q : ℝ) ^ 2) -
        (directionRoot q r : ℝ) < 1 by linarith only [hhi])
      hscale
    nlinarith only [hmul, hrootge]
  have hdyadic :
      1 / (directionScale r : ℝ) = dyadicRadius (r + 4) := by
    simp [directionScale, dyadicRadius, inv_pow, one_div]
  calc
    dist (rationalEuclideanPoint (rationalSlopeDirection q r))
        ((Real.sqrt (1 + (q : ℝ) ^ 2))⁻¹ •
          kakeyaPlanePoint 1 (q : ℝ)) =
      ((directionScale r : ℝ) *
          Real.sqrt (1 + (q : ℝ) ^ 2) -
        (directionRoot q r : ℝ)) /
          (directionRoot q r : ℝ) := hmetric
    _ ≤ 1 / (directionScale r : ℝ) := hquot.le
    _ = dyadicRadius (r + 4) := hdyadic
    _ ≤ dyadicRadius (r + 1) := dyadicRadius_antitone (by omega)

/-- The normalized direction associated to a real slope is
1-Lipschitz as a function of the slope.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem slopeDirection_dist_le (a b : ℝ) :
    dist ((Real.sqrt (1 + a ^ 2))⁻¹ • kakeyaPlanePoint 1 a)
      ((Real.sqrt (1 + b ^ 2))⁻¹ • kakeyaPlanePoint 1 b) ≤
        |a - b| := by
  rw [← kakeyaDirection_as_normalized a,
    ← kakeyaDirection_as_normalized b]
  let S : ℝ := Real.sqrt (1 + a ^ 2)
  let T : ℝ := Real.sqrt (1 + b ^ 2)
  let H : ℝ := S * T
  let D : ℝ := 1 + a * b
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hSpos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hTpos : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = 1 + a ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hTsq : T ^ 2 = 1 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hS1 : (1 : ℝ) ≤ S := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hS0).mp
    rw [hSsq]
    nlinarith [sq_nonneg a]
  have hT1 : (1 : ℝ) ≤ T := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hT0).mp
    rw [hTsq]
    nlinarith [sq_nonneg b]
  have hHpos : 0 < H := mul_pos hSpos hTpos
  have hH1 : (1 : ℝ) ≤ H := by
    dsimp [H]
    nlinarith [mul_nonneg (sub_nonneg.mpr hS1)
      (sub_nonneg.mpr hT1)]
  have hidentity : H ^ 2 = D ^ 2 + (a - b) ^ 2 := by
    dsimp [H, D]
    rw [mul_pow, hSsq, hTsq]
    ring
  have hDleH : D ≤ H := by
    by_cases hD : D ≤ 0
    · exact hD.trans hHpos.le
    · have hDpos : 0 ≤ D := le_of_lt (lt_of_not_ge hD)
      apply (sq_le_sq₀ hDpos hHpos.le).mp
      rw [hidentity]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hsum : (a - b) ^ 2 = S ^ 2 + T ^ 2 - 2 * D := by
    dsimp [D]
    rw [hSsq, hTsq]
    ring
  have hdistSq :
      dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 =
        (S⁻¹ - T⁻¹) ^ 2 +
          (S⁻¹ * a - T⁻¹ * b) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [S, T, kakeyaDirection_zero, kakeyaDirection_one,
      Real.dist_eq, sq_abs]
  have hpolynomial :
      ((S⁻¹ - T⁻¹) ^ 2 + (S⁻¹ * a - T⁻¹ * b) ^ 2) *
          (S * T) ^ 2 =
        (1 + a ^ 2) * T ^ 2 + (1 + b ^ 2) * S ^ 2 -
          2 * (1 + a * b) * (S * T) := by
    field_simp [hSpos.ne', hTpos.ne']; ring_nf
  have hdistProduct :
      dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 * H ^ 2 =
        (2 * H - 2 * D) * H := by
    rw [hdistSq]
    dsimp [H, D]
    calc
      ((S⁻¹ - T⁻¹) ^ 2 +
          (S⁻¹ * a - T⁻¹ * b) ^ 2) * (S * T) ^ 2 =
        (1 + a ^ 2) * T ^ 2 +
          (1 + b ^ 2) * S ^ 2 -
            2 * (1 + a * b) * (S * T) := hpolynomial
      _ = (2 * (S * T) - 2 * (1 + a * b)) * (S * T) := by
        rw [← hSsq, ← hTsq]
        ring
  have hdistMul :
      dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 * H =
        2 * H - 2 * D := by
    apply mul_right_cancel₀ hHpos.ne'
    calc
      (dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 * H) * H =
          dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 * H ^ 2 := by
            ring
      _ = (2 * H - 2 * D) * H := hdistProduct
  have hbound :
      2 * H - 2 * D ≤ H * (a - b) ^ 2 := by
    have hn1 : 0 ≤ H * (S - T) ^ 2 :=
      mul_nonneg hHpos.le (sq_nonneg _)
    have hn2 : 0 ≤ 2 * ((H - D) * (H - 1)) :=
      mul_nonneg (by norm_num)
        (mul_nonneg (sub_nonneg.mpr hDleH)
          (sub_nonneg.mpr hH1))
    have halgebra :
        H * (a - b) ^ 2 - (2 * H - 2 * D) =
          H * (S - T) ^ 2 +
            2 * ((H - D) * (H - 1)) := by
      rw [hsum]
      dsimp [H]
      ring
    linarith only [hn1, hn2, halgebra]
  have hsq :
      dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 ≤
        (a - b) ^ 2 := by
    apply (mul_le_mul_iff_of_pos_left hHpos).mp
    calc
      H * dist (kakeyaDirection a) (kakeyaDirection b) ^ 2 =
        2 * H - 2 * D := by
          rw [mul_comm]
          exact hdistMul
      _ ≤ H * (a - b) ^ 2 := hbound
  exact (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp
    (by simpa only [sq_abs] using hsq)

private theorem directionRatioLog_tendsto_zero (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ))
      atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 1 / (r : ℝ))
        atTop (𝓝 1) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  have hlog :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 1) / (r : ℝ))
        atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hfinal :=
    (hlog.const_mul (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at hfinal
  refine hfinal.congr (fun r => ?_)
  simp only [Real.logb]
  ring_nf

private theorem directionShiftFactor_tendsto_one (k : ℕ) :
    Tendsto (fun r : ℕ =>
      ((r + k + 1 : ℕ) : ℝ≥0∞) /
        ((r + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 1) := by
  have hsucc : Tendsto (fun r : ℕ => r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  have hzero :
      Tendsto (fun r : ℕ => (k : ℝ) / ((r + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).comp hsucc
  have hratio :
      Tendsto (fun r : ℕ =>
        ((r + k + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))
        atTop (𝓝 1) := by
    have h := hzero.const_add 1
    simp only [add_zero] at h
    refine h.congr (fun r => ?_)
    have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp; ring_nf
  have h := ENNReal.tendsto_ofReal hratio
  have heq (r : ℕ) :
      ENNReal.ofReal
          (((r + k + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) =
        ((r + k + 1 : ℕ) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [ENNReal.ofReal_natCast]
  simpa only [ENNReal.ofReal_one, heq] using h

private theorem directionLogOverhead_tendsto_zero (C c : ℝ) :
    Tendsto (fun r : ℕ =>
      ENNReal.ofReal
        ((C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 1) + c) /
          ((r + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hsucc : Tendsto (fun r : ℕ => r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ r) tendsto_id
  have hreal :
      Tendsto (fun r : ℕ =>
        (C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 1) + c) /
          ((r + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (directionRatioLog_tendsto_zero C c).comp hsucc
  simpa using ENNReal.tendsto_ofReal hreal

/-- A finite-precision inequality with a fixed shift and logarithmic
description overhead implies the same lower oracle-relative
point-dimension inequality. Lutz–Stull (2020), Section 4,
proof of Theorem 4.3. -/
theorem staticPointDimension_le_of_shifted_precision
    (m n : ℕ) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (C c : ℝ)
    (hcost : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation m) A y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius (r + k)) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 1) + c) :
    (staticPointDimensions (euclideanPresentation m) A y).1 ≤
      (staticPointDimensions (euclideanPresentation n) A z).1 := by
  let g : ℕ → ℝ≥0∞ := fun r =>
    (precisionComplexityNat (euclideanPresentation n) A z
      (dyadicRadius (r + k + 1)) : ℝ≥0∞) /
        ((r + k + 1 : ℕ) : ℝ≥0∞)
  let u : ℕ → ℝ≥0∞ := fun r =>
    ((r + k + 1 : ℕ) : ℝ≥0∞) /
      ((r + 1 : ℕ) : ℝ≥0∞)
  let v : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal
      ((C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 1) + c) /
        ((r + 1 : ℕ) : ℝ))
  have hu : Tendsto u atTop (𝓝 1) :=
    directionShiftFactor_tendsto_one k
  have hv : Tendsto v atTop (𝓝 0) :=
    directionLogOverhead_tendsto_zero C c
  have hbound (r : ℕ) :
      (precisionComplexityNat (euclideanPresentation m) A y
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) ≤ g r * u r + v r := by
    have hraw := hcost (r + 1)
    have hdiv :
        (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (r + 1)) : ℝ) /
          ((r + 1 : ℕ) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius ((r + 1) + k)) : ℝ) /
          ((r + 1 : ℕ) : ℝ) +
        (C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 1) + c) /
          ((r + 1 : ℕ) : ℝ) := by
      have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      calc
        _ ≤
            ((precisionComplexityNat (euclideanPresentation n) A z
              (dyadicRadius ((r + 1) + k)) : ℝ) +
              C * Real.logb 2 (((r + 1 : ℕ) : ℝ) + 1) + c) /
              ((r + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hraw hrpos.le
        _ = _ := by ring
    have hENN :
        (precisionComplexityNat (euclideanPresentation m) A y
          (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius ((r + 1) + k)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞) + v r := by
      have he := (ENNReal.ofReal_le_ofReal hdiv).trans ENNReal.ofReal_add_le
      simpa only [ENNReal.ofReal_div_of_pos (show
          (0 : ℝ) < ((r + 1 : ℕ) : ℝ) by positivity),
        ENNReal.ofReal_natCast, v] using he
    have hproduct :
        g r * u r =
          (precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius ((r + 1) + k)) : ℝ≥0∞) /
            ((r + 1 : ℕ) : ℝ≥0∞) := by
      dsimp [g, u]
      simp only [show r + k + 1 = (r + 1) + k by omega]
      rw [ENNReal.div_mul_div_cancel (by simp) (by simp)]
    rwa [hproduct]
  have hmul :
      liminf (fun r => g r * u r) atTop ≤ liminf g atTop := by
    have huSup : limsup u atTop = 1 := hu.limsup_eq
    have hh := ENNReal.liminf_mul_le
      (u := u) (v := g) (f := atTop)
      (Or.inl (by rw [huSup]; exact one_ne_zero))
      (Or.inl (by rw [huSup]; exact ENNReal.one_ne_top))
    have hpoint :
        (u * g) = (fun r : ℕ => g r * u r) := by
      funext r
      simp only [Pi.mul_apply, mul_comm]
    rw [hpoint, huSup, one_mul] at hh
    exact hh
  have hg :
      liminf g atTop =
        (staticPointDimensions (euclideanPresentation n) A z).1 := by
    let F : ℕ → ℝ≥0∞ := fun j =>
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius (j + 1)) : ℝ≥0∞) /
          ((j + 1 : ℕ) : ℝ≥0∞)
    calc
      liminf g atTop =
          liminf (fun j : ℕ => F (j + k)) atTop := by
            congr 1
      _ = liminf F atTop := liminf_nat_add F k
      _ = (staticPointDimensions (euclideanPresentation n) A z).1 :=
        (staticPointDimension_dyadic_succ_liminf n A z).symm
  calc
    (staticPointDimensions (euclideanPresentation m) A y).1 =
        liminf (fun r : ℕ =>
          (precisionComplexityNat (euclideanPresentation m) A y
            (dyadicRadius (r + 1)) : ℝ≥0∞) /
              ((r + 1 : ℕ) : ℝ≥0∞)) atTop :=
      staticPointDimension_dyadic_succ_liminf m A y
    _ ≤ liminf (fun r : ℕ => g r * u r + v r) atTop := by
      exact liminf_le_liminf (Eventually.of_forall hbound)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun r : ℕ => g r * u r) atTop := by
      exact ENNReal.liminf_add_of_right_tendsto_zero hv
        (fun r => g r * u r)
    _ ≤ liminf g atTop := hmul
    _ = (staticPointDimensions (euclideanPresentation n) A z).1 := hg

private theorem unitDirection_orientations (e : PlanePoint)
    (hunit : ‖e‖ = 1) (hnonvert : e 0 ≠ 0) :
    e = kakeyaDirection (e 1 / e 0) ∨
      e = -kakeyaDirection (e 1 / e 0) := by
  have hpositive :
      0 < Real.sqrt (1 + (e 1 / e 0) ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hraw :
      ‖kakeyaPlanePoint 1 (e 1 / e 0)‖ =
        Real.sqrt (1 + (e 1 / e 0) ^ 2) := by
    calc
      ‖kakeyaPlanePoint 1 (e 1 / e 0)‖ =
          Real.sqrt (‖kakeyaPlanePoint 1 (e 1 / e 0)‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt (1 + (e 1 / e 0) ^ 2) := by
        rw [kakeyaPlanePoint_norm_sq]
        ring_nf
  have hrecon := unit_direction_slope_reconstruction e hnonvert
  have habsMul :
      |e 0| * Real.sqrt (1 + (e 1 / e 0) ^ 2) = 1 := by
    calc
      |e 0| * Real.sqrt (1 + (e 1 / e 0) ^ 2) =
          ‖(e 0) • kakeyaPlanePoint 1 (e 1 / e 0)‖ := by
            rw [norm_smul, Real.norm_eq_abs, hraw]
      _ = ‖e‖ :=
          (congrArg (fun z : PlanePoint => ‖z‖) hrecon).symm
      _ = 1 := hunit
  have habs :
      |e 0| = (Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹ := by
    calc
      |e 0| = 1 / Real.sqrt (1 + (e 1 / e 0) ^ 2) :=
        (eq_div_iff hpositive.ne').mpr habsMul
      _ = (Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹ :=
        one_div _
  by_cases hzero : 0 ≤ e 0
  · left
    have hcoeff :
        e 0 = (Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹ := by
      simpa only [abs_of_nonneg hzero] using habs
    calc
      e = (e 0) • kakeyaPlanePoint 1 (e 1 / e 0) := hrecon
      _ = (Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹ •
            kakeyaPlanePoint 1 (e 1 / e 0) :=
          congrArg
            (fun t : ℝ => t • kakeyaPlanePoint 1 (e 1 / e 0)) hcoeff
      _ = kakeyaDirection (e 1 / e 0) :=
          (kakeyaDirection_as_normalized _).symm
  · right
    have hnonpos : e 0 ≤ 0 := le_of_lt (lt_of_not_ge hzero)
    have hcoeff :
        e 0 = -(Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹ := by
      rw [abs_of_nonpos hnonpos] at habs
      linarith only [habs]
    calc
      e = (e 0) • kakeyaPlanePoint 1 (e 1 / e 0) := hrecon
      _ = (-(Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹) •
          kakeyaPlanePoint 1 (e 1 / e 0) :=
          congrArg
            (fun t : ℝ => t • kakeyaPlanePoint 1 (e 1 / e 0)) hcoeff
      _ = -((Real.sqrt (1 + (e 1 / e 0) ^ 2))⁻¹ •
          kakeyaPlanePoint 1 (e 1 / e 0)) := by
          rw [neg_smul]
      _ = -kakeyaDirection (e 1 / e 0) := by
          rw [kakeyaDirection_as_normalized]

private def slopeDirectionCode (s : ℚ) (z : BitString × ℕ) :
    BitString :=
  rationalEuclideanVectorCode 2 (fun j =>
    s * rationalSlopeDirection
      (rationalEuclideanVectorDecode 1 z.1 0) z.2 j)

private theorem slopeDirectionCode_computable (s : ℚ) :
    Computable (slopeDirectionCode s) := by
  have hfst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hsnd : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hdecode : Computable (fun z : BitString × ℕ =>
      rationalEuclideanVectorDecode 1 z.1) := by
    have h := (rationalEuclideanVectorDecode_computable 1).comp hfst
    exact h
  have hq : Computable (fun z : BitString × ℕ =>
      rationalEuclideanVectorDecode 1 z.1 0) := by
    have h := Computable.fin_app.comp hdecode
      (Computable.const (0 : Fin 1))
    exact h
  have hdirection : Computable (fun z : BitString × ℕ =>
      rationalSlopeDirection
        (rationalEuclideanVectorDecode 1 z.1 0) z.2) := by
    have hp := hq.pair hsnd
    have h := rationalSlopeDirection_computable.comp hp
    exact h
  have hcoord (j : Fin 2) :
      Computable (fun z : BitString × ℕ =>
        s * rationalSlopeDirection
          (rationalEuclideanVectorDecode 1 z.1 0) z.2 j) := by
    have hj := Computable.fin_app.comp hdirection (Computable.const j)
    have h := computable₂_ratMul.comp (Computable.const s) hj
    exact h
  have hvector : Computable (fun z : BitString × ℕ =>
      fun j : Fin 2 =>
        s * rationalSlopeDirection
          (rationalEuclideanVectorDecode 1 z.1 0) z.2 j) := by
    have h := computable_rational_coordinates _ hcoord
    exact h
  have h := (rationalEuclideanVectorCode_computable 2).comp hvector
  exact h

private theorem directionDecodedCenter (i : ℕ) :
    (euclideanPresentation 1).ι i =
      euclideanOne
        ((rationalEuclideanVectorDecode 1
          (natBits (euclideanCanonicalIndex 1 i)) 0 : ℚ) : ℝ) := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [euclideanPresentation, euclideanOne,
    rationalEuclideanVectorDecode, euclideanCanonicalIndex,
    natBits, decodeBits_natBits]

private theorem directionOne_dist (u v : ℝ) :
    dist (euclideanOne u) (euclideanOne v) = |u - v| := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private theorem directionScalarPoint (s : ℚ) (q : Fin 2 → ℚ) :
    rationalEuclideanPoint (fun j => s * q j) =
      (s : ℝ) • rationalEuclideanPoint q := by
  apply PiLp.ext
  intro j
  simp [PiLp.smul_apply, smul_eq_mul]

private theorem directionUnitScalarDist (s : ℚ)
    (hs : s = 1 ∨ s = -1)
    (u v : PlanePoint) :
    dist ((s : ℝ) • u) ((s : ℝ) • v) = dist u v := by
  rcases hs with rfl | rfl
  · simp
  · simpa only [Rat.cast_neg, Rat.cast_one, neg_smul, one_smul,
      neg_one_smul] using (dist_neg_neg u v)

private theorem slopeDirectionCode_approximation
    (e : PlanePoint) (s : ℚ)
    (hs : s = 1 ∨ s = -1)
    (he : e = (s : ℝ) • kakeyaDirection (e 1 / e 0)) :
    ∀ (i r : ℕ),
      dist ((euclideanPresentation 1).ι i)
        (euclideanOne (e 1 / e 0)) < dyadicRadius (r + 2) →
      dist (rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (slopeDirectionCode s
            (natBits (euclideanCanonicalIndex 1 i), r)))) e <
        dyadicRadius r := by
  intro i r hi
  let q : ℚ := rationalEuclideanVectorDecode 1
    (natBits (euclideanCanonicalIndex 1 i)) 0
  have hqdist : |(q : ℝ) - e 1 / e 0| <
      dyadicRadius (r + 2) := by
    rw [directionDecodedCenter, directionOne_dist] at hi
    exact hi
  have hdecode :
      rationalEuclideanVectorDecode 2
          (slopeDirectionCode s
            (natBits (euclideanCanonicalIndex 1 i), r)) =
        (fun j : Fin 2 => s * rationalSlopeDirection q r j) := by
    simp [slopeDirectionCode, q, rationalEuclideanVectorDecode_code]
  have hfirst :
      dist (rationalEuclideanPoint
          (rationalEuclideanVectorDecode 2
            (slopeDirectionCode s
              (natBits (euclideanCanonicalIndex 1 i), r))))
          ((s : ℝ) • kakeyaDirection (q : ℝ)) ≤
        dyadicRadius (r + 1) := by
    rw [hdecode, directionScalarPoint]
    rw [directionUnitScalarDist s hs]
    simpa only [kakeyaDirection_as_normalized] using
      rationalSlopeDirection_dist q r
  have hsecond :
      dist ((s : ℝ) • kakeyaDirection (q : ℝ)) e ≤
        |(q : ℝ) - e 1 / e 0| := by
    have hreplace :
        dist ((s : ℝ) • kakeyaDirection (q : ℝ)) e =
          dist ((s : ℝ) • kakeyaDirection (q : ℝ))
            ((s : ℝ) • kakeyaDirection (e 1 / e 0)) :=
      congrArg
        (fun z : PlanePoint =>
          dist ((s : ℝ) • kakeyaDirection (q : ℝ)) z) he
    rw [hreplace, directionUnitScalarDist s hs]
    simpa only [kakeyaDirection_as_normalized] using
      slopeDirection_dist_le (q : ℝ) (e 1 / e 0)
  have hhalf : dyadicRadius (r + 1) = dyadicRadius r / 2 := by
    simp only [dyadicRadius, pow_succ, div_eq_mul_inv]
  have hquarter : dyadicRadius (r + 2) = dyadicRadius r / 4 := by
    change ((2 : ℝ)⁻¹) ^ (r + 2) = ((2 : ℝ)⁻¹) ^ r / 4
    rw [pow_add]
    norm_num [div_eq_mul_inv]
  have hsum :
      dyadicRadius (r + 1) + dyadicRadius (r + 2) <
        dyadicRadius r := by
    rw [hhalf, hquarter]
    have hp : 0 < dyadicRadius r := dyadicRadius_pos r
    linarith only [hp]
  calc
    dist (rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (slopeDirectionCode s
            (natBits (euclideanCanonicalIndex 1 i), r)))) e ≤
      dist (rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (slopeDirectionCode s
            (natBits (euclideanCanonicalIndex 1 i), r))))
        ((s : ℝ) • kakeyaDirection (q : ℝ)) +
      dist ((s : ℝ) • kakeyaDirection (q : ℝ)) e :=
        dist_triangle _ _ _
    _ ≤ dyadicRadius (r + 1) +
        |(q : ℝ) - e 1 / e 0| :=
      add_le_add hfirst hsecond
    _ < dyadicRadius (r + 1) + dyadicRadius (r + 2) :=
      (by simpa only [add_comm] using
        (add_lt_add_left hqdist (dyadicRadius (r + 1))))
    _ < dyadicRadius r := hsum

/-- For every oracle A, a nonvertical unit direction has lower
point dimension at most that of its slope, with the same oracle.
Lutz–Stull (2020), Section 4, proof of Theorem 4.3. -/
theorem unit_direction_dimension_le_slope (A : Set ℕ) (e : PlanePoint)
    (hunit : ‖e‖ = 1) (hnonvert : e 0 ≠ 0) :
    (staticPointDimensions (euclideanPresentation 2) A e).1 ≤
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne (e 1 / e 0))).1 := by
  obtain hpos | hneg := unitDirection_orientations e hunit hnonvert
  · have hf := slopeDirectionCode_computable (1 : ℚ)
    have happrox :=
      slopeDirectionCode_approximation e (1 : ℚ)
        (Or.inl rfl) (by simpa using hpos)
    obtain ⟨c, hc⟩ :=
      unit_direction_precision_le_slope_of_decoder A e hunit hnonvert
        (slopeDirectionCode 1) hf happrox
    exact staticPointDimension_le_of_shifted_precision
      2 1 A e (euclideanOne (e 1 / e 0)) 2 2 c
      (by intro r; exact hc r)
  · have hf := slopeDirectionCode_computable (-1 : ℚ)
    have he : e = ((-1 : ℚ) : ℝ) •
        kakeyaDirection (e 1 / e 0) := by
      simpa using hneg
    have happrox :=
      slopeDirectionCode_approximation e (-1 : ℚ)
        (Or.inr rfl) he
    obtain ⟨c, hc⟩ :=
      unit_direction_precision_le_slope_of_decoder A e hunit hnonvert
        (slopeDirectionCode (-1)) hf happrox
    exact staticPointDimension_le_of_shifted_precision
      2 1 A e (euclideanOne (e 1 / e 0)) 2 2 c
      (by intro r; exact hc r)

end Kolmogorov.PointToSet
