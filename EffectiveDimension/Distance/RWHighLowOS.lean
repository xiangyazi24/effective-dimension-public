/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWHighLow
import EffectiveDimension.Geometry.OSWThm27

/-!
# Ren–Wang, Proposition 2.6 in the Orponen–Shmerkin encoding

At `δ = 2^{-n}`, the Gaussian near-incidence `RWNear δ K` of `RWHighLow` is exactly `osNear n K`
(`rwNear_iff_osNear`): the vertical offset of the corner `δp` from the line of `T` is
`-δ² (T.1 p.1 + T.2 2^n - p.2 2^n)`. Unit cells (`OSUnitCell`) and admissible slopes (`OSSlopeOK`) give the
hypotheses of `rw_high_low_sqrt`, so `rw_high_low_os` is Proposition 2.6 for weighted dyadic squares and dual tubes.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

instance (n K : ℕ) (p T : ℤ × ℤ) : Decidable (osNear n K p T) := by unfold osNear; infer_instance

theorem rwOffset_dyadic (n : ℕ) (p T : ℤ × ℤ) :
    rwOffset (1 / 2 ^ n) p T = -(1 / 2 ^ n) ^ 2 *
      ((T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n : ℤ) : ℝ) := by
  rw [rwOffset]
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem rwNear_iff_osNear (n K : ℕ) (p T : ℤ × ℤ) :
    RWNear (1 / 2 ^ n) K p T ↔ osNear n K p T := by
  rw [RWNear, rwOffset_dyadic, osNear, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h : (0 : ℝ) < 2 ^ n := by positivity
  set E := |((T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n : ℤ) : ℝ)|
  have k1 : (1 / 2 ^ n : ℝ) ^ 2 * E * (2 ^ n) ^ 2 = E := by field_simp
  have k2 : (K : ℝ) * (1 / 2 ^ n) * (2 ^ n) ^ 2 = K * 2 ^ n := by field_simp
  rw [← mul_le_mul_iff_of_pos_right (pow_pos h 2), k1, k2]
  simp only [E, ← Int.cast_abs]
  exact_mod_cast Iff.rfl

theorem rwInc_dyadic (n K : ℕ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (Tset : Finset (ℤ × ℤ)) :
    rwInc (1 / 2 ^ n) K P w Tset = ∑ p ∈ P, w p * ((Tset.filter (osNear n K p)).card : ℝ) := by
  rw [rwInc]
  refine sum_congr rfl fun p _ => ?_
  congr 3
  exact filter_congr fun T _ => rwNear_iff_osNear n K p T

/-- **Ren–Wang, Proposition 2.6** for weighted dyadic squares and dual tubes at `δ = 2^{-n}`. -/
theorem rw_high_low_os {n K D : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, OSUnitCell n p) {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) {Tset : Finset (ℤ × ℤ)}
    (hT : ∀ T ∈ Tset, OSSlopeOK n T) :
    4 * Real.pi * 2 ^ n * Real.exp (-(5 + ((K : ℝ) + 1) ^ 2)) *
        ∑ p ∈ P, w p * ((Tset.filter (osNear n K p)).card : ℝ) ≤
      Real.pi / ((1 / 2 ^ n) ^ 2 / 4 + ρ ^ 2) * Real.sqrt (2 * Real.pi * ((1 / 2 ^ n) ^ 2 + 4 * ρ ^ 2)) *
          (∑ p ∈ P, w p * ((Tset.filter (osNear n D p)).card : ℝ) +
            Real.exp (-((D : ℝ) * (1 / 2 ^ n)) ^ 2 / (4 * ((1 / 2 ^ n) ^ 2 + 4 * ρ ^ 2))) *
            (∑ p ∈ P, w p) * Tset.card) +
        2 * Real.sqrt (32 * Real.pi * 4 ^ n * ∑ p ∈ P, w p ^ 2) *
          Real.sqrt (8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ n)) * 2 ^ n * Tset.card) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hδ : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have hδ1 : (1 : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one h2]; exact one_le_pow₀ (by norm_num)
  have hP' : ∀ p ∈ P, 0 ≤ (p.1 : ℝ) * (1 / 2 ^ n) ∧ (p.1 : ℝ) * (1 / 2 ^ n) ≤ 1 := by
    intro p hp
    obtain ⟨h0, h1, -, -⟩ := hP p hp
    have h0' : (0 : ℝ) ≤ p.1 := by exact_mod_cast h0
    have h1' : (p.1 : ℝ) ≤ 2 ^ n := by exact_mod_cast h1.le
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one h2]; exact h1'
  have hT' : ∀ T ∈ Tset, |(T.1 : ℝ) * (1 / 2 ^ n)| ≤ 1 := by
    intro T hTm
    obtain ⟨h0, h1⟩ := hT T hTm
    have h0' : -(2 : ℝ) ^ n ≤ T.1 := by exact_mod_cast h0
    have h1' : (T.1 : ℝ) ≤ 2 ^ n := by exact_mod_cast h1.le
    rw [mul_one_div, abs_div, abs_of_pos h2, div_le_one h2, abs_le]
    exact ⟨h0', h1'⟩
  have h := rw_high_low_sqrt (K := (K : ℝ)) (D := (D : ℝ)) hδ hδ1 hρ (Nat.cast_nonneg D) hP' hw hT'
  rw [rwInc_dyadic, rwInc_dyadic] at h
  have e1 : 4 * Real.pi / (1 / 2 ^ n) = 4 * Real.pi * 2 ^ n := by field_simp
  have e2 : 32 * Real.pi / (1 / 2 ^ n) ^ 2 = 32 * Real.pi * 4 ^ n := by
    rw [show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
  have e3 : ρ / (1 / 2 ^ n) = ρ * 2 ^ n := by field_simp
  have e4 : 8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ n)) / (1 / 2 ^ n) =
      8 * Real.pi ^ 2 * (40 + 120 * (ρ * 2 ^ n)) * 2 ^ n := by field_simp
  rw [e1, e2, e3, e4] at h
  exact h

end

end Kolmogorov.PointToSet
