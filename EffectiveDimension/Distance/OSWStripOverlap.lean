/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Overlap control for separated pin strips on a slope grid -/

namespace Kolmogorov.PointToSet

/-- Two radius-Lr residual tests at a separated pin and target constrain the
index difference on an r-spaced slope grid. Separation is in the maximum
coordinate metric, and only one of the two slopes needs the chart bound. -/
theorem slopeGrid_indexDist_le
    {u v g r L U a : ℝ} {i j : ℤ} (hg : 0 < g) (hr : 0 < r)
    (hU : 0 ≤ U) (hscale : 2 * (L*r) ≤ g) (hsep : g ≤ max |u| |v|)
    (hai : |a + (i:ℝ)*r| ≤ U)
    (hi : |v - (a + (i:ℝ)*r)*u| ≤ L*r)
    (hj : |v - (a + (j:ℝ)*r)*u| ≤ L*r) :
    |(i:ℝ)-(j:ℝ)| ≤ 4*(U+1)*L/g := by
  have hLr : 0 ≤ L*r := (abs_nonneg _).trans hi
  have hu : g / (2*(U+1)) ≤ |u| := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(U+1))).mpr
    rcases le_max_iff.mp hsep with h | h
    · have hmul := mul_nonneg (show 0 ≤ 2*U+1 by linarith) (abs_nonneg u)
      nlinarith
    · have hv : |v| ≤ U*|u| + L*r := calc
        |v| = |(a+(i:ℝ)*r)*u + (v-(a+(i:ℝ)*r)*u)| := by ring_nf
        _ ≤ |(a+(i:ℝ)*r)*u| + |v-(a+(i:ℝ)*r)*u| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul]; gcongr
      nlinarith [abs_nonneg u]
  have heq : ((i:ℝ)-(j:ℝ))*r*u =
      (v-(a+(j:ℝ)*r)*u) - (v-(a+(i:ℝ)*r)*u) := by ring
  have hmain : |(i:ℝ)-(j:ℝ)| * r * |u| ≤ 2*(L*r) := by
    simpa only [abs_mul, abs_of_pos hr] using
      (calc
        |((i:ℝ)-(j:ℝ))*r*u| = |(v-(a+(j:ℝ)*r)*u)-(v-(a+(i:ℝ)*r)*u)| := by rw [heq]
        _ ≤ |v-(a+(j:ℝ)*r)*u| + |v-(a+(i:ℝ)*r)*u| := abs_sub _ _
        _ ≤ 2*(L*r) := by linarith)
  have hcancel : |(i:ℝ)-(j:ℝ)| * |u| ≤ 2*L := by
    apply le_of_mul_le_mul_right _ hr
    calc
      _ = |(i:ℝ)-(j:ℝ)| * r * |u| := by ring
      _ ≤ 2*(L*r) := hmain
      _ = _ := by ring
  apply (le_div_iff₀ hg).mpr
  have z := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : 0 < 2*(U+1))).mp hu) (abs_nonneg ((i:ℝ)-(j:ℝ)))
  calc
    _ ≤ (|(i:ℝ)-(j:ℝ)| *|u|)*(2*(U+1)) := by convert z using 1; ring
    _ ≤ (2*L)*(2*(U+1)) := by gcongr
    _ = _ := by ring

/-- A separated target belongs to at most this many of the pin's
radius-Lr strips, uniformly in r and the size of the supplied grid. -/
theorem slopeGrid_strip_card_le
    {u v g r L U a : ℝ} (I : Finset ℤ) (hg : 0 < g) (hr : 0 < r)
    (hU : 0 ≤ U) (hscale : 2 * (L*r) ≤ g) (hsep : g ≤ max |u| |v|) :
    (I.filter fun (i : ℤ) => |a + (i:ℝ)*r| ≤ U ∧ |v - (a + (i:ℝ)*r)*u| ≤ L*r).card ≤
      ⌈4*(U+1)*L/g⌉₊ + 1 := by
  classical
  let J := I.filter fun (i : ℤ) => |a + (i:ℝ)*r| ≤ U ∧ |v - (a + (i:ℝ)*r)*u| ≤ L*r
  change J.card ≤ _
  by_cases hJ : J.Nonempty
  · let m := J.min' hJ
    let f := fun i : ℤ => (i-m).toNat
    have hm := (Finset.mem_filter.mp (J.min'_mem hJ)).2
    have hnonneg (i : ℤ) (hi : i ∈ J) : 0 ≤ i-m :=
      sub_nonneg.mpr (J.min'_le i hi)
    have hcast (i : ℤ) (hi : i ∈ J) : (f i : ℤ) = i-m := Int.toNat_of_nonneg (hnonneg i hi)
    apply (Finset.card_le_card_of_injOn f (t := Finset.range (⌈4*(U+1)*L/g⌉₊ + 1)) ?_ ?_).trans_eq
      (Finset.card_range _)
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hspan := slopeGrid_indexDist_le (a := a) (i := i) (j := m) hg hr hU hscale hsep
        hi'.1 hi'.2 hm.2
      have hnonneg' : 0 ≤ (i : ℝ)-(m : ℝ) := by exact_mod_cast hnonneg i hi
      rw [abs_of_nonneg hnonneg'] at hspan
      have hreal : (f i : ℝ) ≤ 4*(U+1)*L/g := by
        rw [← Int.cast_natCast, hcast i hi, Int.cast_sub]
        exact hspan
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hreal.trans (Nat.le_ceil _)))
    · intro i hi j hj hij
      have h := congrArg (fun n : ℕ => (n : ℤ)) hij
      rw [hcast i hi, hcast j hj] at h
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.card_empty]
    exact Nat.zero_le _

end Kolmogorov.PointToSet
