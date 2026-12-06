/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Convert absolute dyadic caps to relative concentration estimates -/

namespace Kolmogorov.PointToSet

/-- The scaled integer floor loses at most two from the real linear slope
for 0≤m≤n and b=⌊tn⌋. -/
theorem dyadicSlope_sub_two_le_scaledFloor {t : ℝ}
    {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    t*(m:ℝ)-2 ≤ (⌊t*(n:ℝ)⌋₊ * m / n : ℕ) := by
  let b : ℕ := ⌊t*(n:ℝ)⌋₊
  have hb : t*(n:ℝ) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hbn : (b:ℝ) * m / n = ((b*m/n : ℕ):ℝ) + ((b*m%n : ℕ):ℝ)/n := by
    have h := Nat.mod_add_div (b*m) n
    have he : ((b*m%n : ℕ):ℝ) + (n:ℝ)*((b*m/n : ℕ):ℝ) = (b:ℝ)*m := by exact_mod_cast h
    -- The additive form is easier to clear using multiplication on both sides.
    field_simp
    linarith only [he]
  have hrem : ((b*m%n : ℕ):ℝ)/n < 1 :=
    (div_lt_one hnn).mpr (by exact_mod_cast Nat.mod_lt (b*m) hn)
  have hscaled : t*(m:ℝ) ≤ (b:ℝ)*m/n + 1 := by
    apply (le_of_sub_nonneg)
    have hz := mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α:=ℝ) m)
    have hgoal : (t*(m:ℝ)-1)*(n:ℝ) ≤ (b:ℝ)*m := by nlinarith only [hz, hmn']
    have hdiv := (le_div_iff₀ hnn).mpr hgoal
    linarith only [hdiv]
  rw [hbn] at hscaled
  change _ ≤ ((b*m/n : ℕ):ℝ)
  linarith only [hscaled,hrem]

/-- The same scaled floor is bounded above by the real slope. -/
theorem dyadicScaledFloor_le_slope {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hn : 0 < n) :
    (⌊t*(n:ℝ)⌋₊ * m / n : ℕ) ≤ t*(m:ℝ) := by
  let b : ℕ := ⌊t*(n:ℝ)⌋₊
  have hb : (b:ℝ) ≤ t*(n:ℝ) := Nat.floor_le (by positivity)
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : ((b*m/n:ℕ):ℝ)*(n:ℝ) ≤ (b:ℝ)*m := by
    exact_mod_cast Nat.div_mul_le_self (b*m) n
  have h₂ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) m)
  change ((b*m/n : ℕ):ℝ) ≤ _
  apply le_of_mul_le_mul_right _ hnn
  nlinarith only [h₁,h₂]

/-- Divide an absolute cap by a lower bound for the family cardinality.
The same expression works below the cutoff by the trivial fibre bound. -/
theorem dyadicFibre_le_normalizedScale
    {a q D m cutoff : ℕ} {t L W F N : ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hW : 0 ≤ W) (hqa : q ≤ a)
    (hq : t*(m:ℝ)-2 ≤ q)
    (hsize : (2:ℝ)^((a:ℝ)-L-W) ≤ N) (hFN : F ≤ N)
    (hcap : cutoff ≤ m → F ≤ (2:ℝ)^((a-q+D : ℕ):ℝ)) :
    F ≤ (2:ℝ)^(W+L+(D:ℝ)+2+t*(cutoff:ℝ)-t*(m:ℝ))*N := by
  let E : ℝ := W+L+(D:ℝ)+2+t*(cutoff:ℝ)-t*(m:ℝ)
  change F ≤ (2:ℝ)^E*N
  by_cases hm : cutoff ≤ m
  · calc
      F ≤ (2:ℝ)^((a-q+D : ℕ):ℝ) := hcap hm
      _ ≤ (2:ℝ)^(E+((a:ℝ)-L-W)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_add, Nat.cast_sub hqa]
        dsimp [E]
        linarith only [hq, mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) cutoff)]
      _ = (2:ℝ)^E*(2:ℝ)^((a:ℝ)-L-W) := Real.rpow_add (by norm_num) _ _
      _ ≤ (2:ℝ)^E*N := mul_le_mul_of_nonneg_left hsize (by positivity)
  · have hmc : (m:ℝ) ≤ cutoff := by exact_mod_cast le_of_not_ge hm
    have he : 0 ≤ E := by
      dsimp [E]
      linarith only [hW,hL,Nat.cast_nonneg (α:=ℝ) D,mul_le_mul_of_nonneg_left hmc ht]
    have hN : 0 ≤ N := (Real.rpow_nonneg (by norm_num) _).trans hsize
    have hpow : 1 ≤ (2:ℝ)^E := Real.one_le_rpow (by norm_num) he
    have hmul := mul_le_mul_of_nonneg_right hpow hN
    exact hFN.trans (by simpa only [one_mul] using hmul)

end Kolmogorov.PointToSet
