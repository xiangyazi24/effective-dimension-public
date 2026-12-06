/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import Mathlib.Data.Int.Interval

/-! # Frostman strip mass above dimension one
An elementary high-pin seed for Orponen–Shmerkin–Wang,
arXiv:2209.00348, §2. -/

namespace Kolmogorov.PointToSet

open Metric MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BigOperators

/-- On bounded support, a planar Frostman ball bound at exponent p
gives a uniform thin-strip bound at exponent p−1 for half-widths at
most one. The line's base point is unrestricted: the net is centered
using its orthogonal projection coordinate. Orponen–Shmerkin–Wang,
arXiv:2209.00348, §2, high-pin seed. -/
theorem FrostmanBallBound.pinLineTube_le
    {μ : Measure PlanePoint} {p : ℝ≥0} {C R r : ℝ}
    (hμ : FrostmanBallBound μ p C) (hR : 0 ≤ R)
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (x e : PlanePoint) (he : ‖e‖ = 1) (hr : 0 < r) (hr₁ : r ≤ 1) :
    μ (pinLineTube x e r) ≤
      ENNReal.ofReal ((2*R+7) * (C * 2 ^ (p : ℝ)) * r ^ ((p : ℝ)-1)) := by
  let a := ⟪e,x⟫_ℝ
  let N : ℤ := ⌈(R+1)/r⌉ + 1
  let I : Finset ℤ := Finset.Icc (-N) N
  let pt (i : ℤ) : PlanePoint := x + ((i : ℝ) * r - a) • e
  have hN : 0 ≤ N := by
    have h : (0 : ℤ) ≤ ⌈(R+1)/r⌉ := by
      exact_mod_cast (show (0 : ℝ) ≤ (⌈(R+1)/r⌉ : ℤ) from
        (by positivity : 0 ≤ (R+1)/r).trans (Int.le_ceil _))
    omega
  have hcover : μ (pinLineTube x e r) ≤ μ (⋃ i ∈ I, ball (pt i) (2*r)) := by
    apply measure_mono_ae
    filter_upwards [hsupp] with y hys hy
    obtain ⟨t,ht⟩ := hy
    let v := x+t • e
    have hv : ‖v‖ < R+1 := by
      have h := dist_triangle v y 0
      rw [dist_comm v y] at h
      simp only [dist_zero_right] at h
      change dist y v < r at ht
      linarith
    have hcoord : |t+a| < R+1 := by
      have h : ⟪e,v⟫_ℝ = t+a := by
        simp [v,a,inner_add_right,real_inner_smul_right,he,add_comm]
      have hh := abs_real_inner_le_norm e v
      rw [h,he,one_mul] at hh
      exact hh.trans_lt hv
    let j : ℤ := ⌊(t+a)/r⌋
    have hj0 : (j : ℝ)*r ≤ t+a :=
      (le_div_iff₀ hr).mp (Int.floor_le _)
    have hj1 : t+a < ((j : ℝ)+1)*r :=
      (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
    have hjI : j ∈ I := by
      have hceil : (R+1)/r ≤ (⌈(R+1)/r⌉ : ℤ) := Int.le_ceil _
      have hh := abs_lt.mp hcoord
      have hjlo : -((N : ℝ)) < (j : ℝ) + 1 := by
        have hh' := (div_lt_div_iff_of_pos_right hr).2 hh.1
        have hlt := Int.lt_floor_add_one ((t+a)/r)
        dsimp [N]
        push_cast
        rw [neg_div] at hh'
        linarith
      have hjhi : (j : ℝ) ≤ (N : ℝ) := by
        have hh' := (div_lt_div_iff_of_pos_right hr).2 hh.2
        have hle := Int.floor_le ((t+a)/r)
        dsimp [N]
        push_cast
        linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show -(N:ℝ) ≤ j by
        have hh : -(N:Int) < j+1 := by exact_mod_cast hjlo
        exact_mod_cast (show -N ≤ j by omega)), by exact_mod_cast hjhi⟩
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hjI,mem_ball.mpr ?_⟩⟩
    have hvj : dist v (pt j) < r := by
      have h : v - pt j = (t+a-(j : ℝ)*r) • e := by
        dsimp [v,pt]
        simp only [sub_smul, add_smul]
        abel
      rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,he,mul_one,
        abs_of_nonneg (by linarith)]
      linarith
    exact (dist_triangle y v (pt j)).trans_lt (by change dist y v < r at ht; linarith)
  have hcard : (I.card : ℝ) ≤ (2*R+7)/r := by
    have heq : (I.card : ℝ) = 2 * (N : ℝ)+1 := by
      rw [show I.card = (N + 1 - (-N)).toNat from Int.card_Icc _ _]
      have hh : (0 : ℤ) ≤ N + 1 - -N := by omega
      have H := Int.toNat_of_nonneg hh
      exact_mod_cast (show (((N + 1 - -N).toNat : ℕ) : ℤ) = 2*N+1 by omega)
    rw [heq]
    have hceil := Int.ceil_lt_add_one ((R+1)/r)
    dsimp [N]
    push_cast
    have h := (div_le_div_iff_of_pos_right hr).2
      (show 2*(R+1)+5*r ≤ 2*R+7 by linarith)
    rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hr.ne'] at h
    linarith
  calc
    _ ≤ μ (⋃ i ∈ I, ball (pt i) (2*r)) := hcover
    _ ≤ ∑ i ∈ I, μ (ball (pt i) (2*r)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (C * (2*r) ^ (p : ℝ)) :=
      Finset.sum_le_sum fun i _ => hμ.bound (pt i) _ (by positivity)
    _ = ENNReal.ofReal ((I.card:ℝ) * (C * (2*r) ^ (p : ℝ))) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) I.card),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((2*R+7)/r) * (C * (2*r) ^ (p : ℝ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hμ.constant_pos.le (Real.rpow_nonneg (by positivity) _)))
    _ = _ := by
      congr 1
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, Real.rpow_sub hr, Real.rpow_one]
      ring

end Kolmogorov.PointToSet
