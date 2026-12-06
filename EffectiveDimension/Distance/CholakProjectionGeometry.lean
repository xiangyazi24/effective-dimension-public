/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakStripCounting
import EffectiveDimension.Euclidean.PointChainGrid

/-!
# Grid and strip geometry for Cholak et al. Theorem 4

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5.
Three elementary facts used by the candidate-centre argument:

* dyadic floors are nested: flooring a precision-`r` grid point at a
  coarser precision `s` gives the precision-`s` floor of the original point;
* a scalar within `(K₀ - 1) 2^{-s}` of another has its precision-`s` floor
  among `2K₀ + 1` offsets of the other floor (the condition stencil);
* two strip normals that are both close to the unit circle, at most `1/2`
  apart and at least `ρ` apart have determinant at least `ρ / 2`.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov

noncomputable section

theorem int_floor_mul_two_pow_div {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (t : α) {s r : ℕ} (h : s ≤ r) :
    ⌊((⌊t * (2 : α) ^ r⌋ : α) / (2 : α) ^ r) * (2 : α) ^ s⌋ = ⌊t * (2 : α) ^ s⌋ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : (0 : α) < 2 ^ s := by positivity
  have hk : (0 : α) < 2 ^ k := by positivity
  have hcast : ((2 ^ k : ℕ) : α) = (2 : α) ^ k := by push_cast; ring
  have e1 : ((⌊t * (2 : α) ^ (s + k)⌋ : α) / (2 : α) ^ (s + k)) * (2 : α) ^ s =
      (⌊t * (2 : α) ^ (s + k)⌋ : α) / ((2 ^ k : ℕ) : α) := by
    rw [hcast, pow_add]; field_simp
  have e2 : t * (2 : α) ^ s = (t * (2 : α) ^ (s + k)) / ((2 ^ k : ℕ) : α) := by
    rw [hcast, pow_add]; field_simp
  rw [e1, e2, Int.floor_div_natCast (t * (2 : α) ^ (s + k)), Int.floor_div_natCast,
    Int.floor_intCast]

theorem rationalDyadicFloor_rationalDyadicFloor (q : ℚ) {s r : ℕ} (h : s ≤ r) :
    rationalDyadicFloor (rationalDyadicFloor q r) s = rationalDyadicFloor q s := by
  unfold rationalDyadicFloor
  rw [int_floor_mul_two_pow_div q h]

theorem rationalDyadicFloor_realDyadicFloor (t : ℝ) {s r : ℕ} (h : s ≤ r) :
    rationalDyadicFloor (realDyadicFloor t r) s = realDyadicFloor t s := by
  unfold rationalDyadicFloor realDyadicFloor
  have hc : (⌊((⌊t * (2 : ℝ) ^ r⌋ : ℚ) / (2 : ℚ) ^ r) * (2 : ℚ) ^ s⌋ : ℤ) =
      ⌊((⌊t * (2 : ℝ) ^ r⌋ : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ s⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    rfl
  rw [hc, int_floor_mul_two_pow_div t h]

theorem rationalDyadicGrid_realDyadicGrid {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    {s r : ℕ} (h : s ≤ r) :
    rationalDyadicGrid (realDyadicGrid z r) s = realDyadicGrid z s := by
  funext j
  exact rationalDyadicFloor_realDyadicFloor (z j) h

theorem rationalDyadicGrid_rationalDyadicGrid {d : ℕ} (q : Fin d → ℚ)
    {s r : ℕ} (h : s ≤ r) :
    rationalDyadicGrid (rationalDyadicGrid q r) s = rationalDyadicGrid q s := by
  funext j
  exact rationalDyadicFloor_rationalDyadicFloor (q j) h

/-- The condition stencil: nearby scalars have nearby floors. -/
theorem floor_stencil (p y : ℝ) (s K₀ : ℕ)
    (hpy : |p - y| ≤ ((K₀ : ℝ) - 1) / (2 : ℝ) ^ s) :
    ∃ a : ℕ, a ≤ 2 * K₀ ∧
      ⌊p * (2 : ℝ) ^ s⌋ = ⌊y * (2 : ℝ) ^ s⌋ + (a : ℤ) - (K₀ : ℤ) := by
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have hscaled : |p * 2 ^ s - y * 2 ^ s| ≤ (K₀ : ℝ) - 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2]
    rwa [le_div_iff₀ h2] at hpy
  have hp1 := Int.floor_le (p * (2 : ℝ) ^ s)
  have hp2 := Int.lt_floor_add_one (p * (2 : ℝ) ^ s)
  have hy1 := Int.floor_le (y * (2 : ℝ) ^ s)
  have hy2 := Int.lt_floor_add_one (y * (2 : ℝ) ^ s)
  set P := ⌊p * (2 : ℝ) ^ s⌋
  set Y := ⌊y * (2 : ℝ) ^ s⌋
  have hb := abs_le.mp hscaled
  have hlo : -(K₀ : ℤ) < P - Y := by
    have : (-(K₀ : ℝ)) < (P : ℝ) - Y := by linarith
    exact_mod_cast this
  have hhi : P - Y < K₀ := by
    have : (P : ℝ) - Y < K₀ := by linarith
    exact_mod_cast this
  refine ⟨(P - Y + K₀).toNat, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- Lagrange's identity for strip normals. -/
theorem stripDet_sq_identity (u v : ℝ × ℝ) :
    stripDet u v ^ 2 = (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) - stripValue u v ^ 2 := by
  unfold stripDet stripValue; ring

/-- Normals close to the unit circle and to each other, but separated by
`ρ`, have strip determinant at least `ρ / 2`. -/
theorem stripDet_ge_of_nearCircle (u v : ℝ × ℝ) (ρ η : ℝ) (hρ : 0 ≤ ρ)
    (hu : |u.1 ^ 2 + u.2 ^ 2 - 1| ≤ η) (hv : |v.1 ^ 2 + v.2 ^ 2 - 1| ≤ η)
    (hηρ : 16 * η ≤ ρ ^ 2)
    (hclose : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 1 / 4)
    (hsep : ρ ^ 2 ≤ (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) :
    ρ / 2 ≤ |stripDet u v| := by
  set a := u.1 ^ 2 + u.2 ^ 2
  set b := v.1 ^ 2 + v.2 ^ 2
  set D := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2
  have hc : stripValue u v = (a + b - D) / 2 := by
    simp only [a, b, D, stripValue]; ring
  have hdet : stripDet u v ^ 2 = -(a - b) ^ 2 / 4 + (a + b) * D / 2 - D ^ 2 / 4 := by
    rw [stripDet_sq_identity, hc]; ring
  have ha := abs_le.mp hu
  have hb := abs_le.mp hv
  have hab : (a - b) ^ 2 ≤ 4 * η ^ 2 := by nlinarith
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hu
  have hD0 : 0 ≤ D := by positivity
  have hmain : ρ ^ 2 / 4 ≤ stripDet u v ^ 2 := by
    rw [hdet]
    nlinarith
  have hsq : (ρ / 2) ^ 2 ≤ |stripDet u v| ^ 2 := by
    rw [sq_abs]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).mp hsq

end

end Kolmogorov.PointToSet.Cholak
