/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma12Geometry
import Mathlib.Data.Nat.Sqrt
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Floor

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open ComputableReals
open EffectiveDimension.StullLemma12 (rationalPoint)

noncomputable section

abbrev Pinned28RatPoint := Fin 2 → ℚ

private def pinned28Sq (q p : Pinned28RatPoint) : ℚ :=
  let a := q 0 - p 0
  let b := q 1 - p 1
  a*a + b*b

private theorem pinned28DyadicUnit_comp :
    Computable (fun r : ℕ => ((2 : ℚ)^r)⁻¹) := by
  have h : Computable (fun r : ℕ => (1 : ℚ) / ((2 ^ r : ℕ) : ℚ)) :=
    computable_of_num_den (N := fun _ : ℕ => (1 : ℤ)) (D := fun r : ℕ => 2^r)
      (Computable.const 1) comp_pow
      (fun r => pow_pos (by norm_num : 0 < (2 : ℕ)) r) (fun _ => rfl)
  exact h.of_eq (fun r => by simp [one_div, Nat.cast_pow])

/-- The integer part of the square root of a rational q, computed as the
natural square root of the floor of q. -/
def pinned28SqrtFloor (q : ℚ) : ℕ :=
  Nat.sqrt (ratDyadicFloor q 0)

/-- The integer square root function on rationals is computable. -/
theorem pinned28SqrtFloor_comp : Computable pinned28SqrtFloor := by
  exact Primrec.nat_sqrt.to_comp.comp
    (Computable₂.comp computable_ratDyadicFloor Computable.id (Computable.const 0))

/-- For a nonnegative rational q, the integer square root n satisfies
n ≤ sqrt q < n + 1. -/
theorem pinned28SqrtFloor_spec (q : ℚ) (hq : 0 ≤ q) :
    (pinned28SqrtFloor q : ℝ) ≤ Real.sqrt (q : ℝ) ∧
    Real.sqrt (q : ℝ) < (pinned28SqrtFloor q : ℝ) + 1 := by
  let v := ratDyadicFloor q 0
  have hv : v = ⌊q⌋₊ := by simp [v, ratDyadicFloor_eq_floor]
  have hvq : (v : ℚ) ≤ q := by rw [hv]; exact Nat.floor_le hq
  have hqv : q < (v : ℚ) + 1 := by rw [hv]; exact Nat.lt_floor_add_one q
  have h₁ : (pinned28SqrtFloor q : ℝ)^2 ≤ (v : ℝ) := by
    exact_mod_cast Nat.sqrt_le' v
  have h₂ : (v : ℝ) + 1 ≤ ((pinned28SqrtFloor q : ℝ) + 1)^2 := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' v))
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h₃ : (v : ℝ) ≤ (q : ℝ) := by exact_mod_cast hvq
  have h₄ : (q : ℝ) < (v : ℝ) + 1 := by exact_mod_cast hqv
  have hsq := Real.sq_sqrt hq0
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    linarith only [h₁,h₃,hsq]
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    linarith only [h₂,h₄,hsq]

private theorem pinned28Sq_comp : Computable₂ pinned28Sq := by
  let X := Pinned28RatPoint × Pinned28RatPoint
  have hL : Computable (fun z : X => z.1) := Computable.fst
  have hR : Computable (fun z : X => z.2) := Computable.snd
  have hc (i : Fin 2) : Computable (fun z : X => z.1 i - z.2 i) :=
    computable_ratSub.comp (Computable.fin_app.comp hL (Computable.const i))
      (Computable.fin_app.comp hR (Computable.const i))
  have hs (i : Fin 2) : Computable (fun z : X => (z.1 i - z.2 i)*(z.1 i-z.2 i)) :=
    computable₂_ratMul.comp (hc i) (hc i)
  exact (computable₂_ratAdd.comp (hs 0) (hs 1)).to₂

private theorem pinned28Sq_spec (q p : Pinned28RatPoint) :
    dist (rationalPoint q) (rationalPoint p) ^ 2 = (pinned28Sq q p : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [pinned28Sq, rationalPoint, Real.dist_eq, pow_two]

/-- The integer part of 2^t times the distance between the rational
points q and p, computed from the squared distance. -/
def pinned28DistanceGridIndex (q p : Pinned28RatPoint) (t : ℕ) : ℕ :=
  pinned28SqrtFloor (pinned28Sq q p * ((2 : ℚ) ^ t) ^ 2)

/-- The a-th of 17 candidate approximations to the distance between q
and p at precision t: the grid index shifted by a - 8, scaled by
2^(-t). -/
def pinned28DistanceGridMenu (a : Fin 17) (q p : Pinned28RatPoint) (t : ℕ) : ℚ :=
  ((pinned28DistanceGridIndex q p t : ℚ) + ((a.val : ℚ) - 8)) *
    ((2 : ℚ) ^ t)⁻¹

/-- Each candidate approximation is a computable function of the pair of
rational points and the precision. -/
theorem pinned28DistanceGridMenu_comp (a : Fin 17) :
    Computable (fun z : (Pinned28RatPoint × Pinned28RatPoint) × ℕ =>
      pinned28DistanceGridMenu a z.1.1 z.1.2 z.2) := by
  let X := (Pinned28RatPoint × Pinned28RatPoint) × ℕ
  have hq : Computable (fun z : X => z.1.1) := Computable.fst.comp Computable.fst
  have hp : Computable (fun z : X => z.1.2) := Computable.snd.comp Computable.fst
  have ht : Computable (fun z : X => z.2) := Computable.snd
  have hpow : Computable (fun z : X => (2 : ℚ)^z.2) := by
    exact (computable_nat_to_rat.comp (comp_pow.comp ht)).of_eq (fun _ => by push_cast; rfl)
  have hsq : Computable (fun z : X => pinned28Sq z.1.1 z.1.2 * ((2 : ℚ)^z.2)^2) := by
    exact (computable₂_ratMul.comp (pinned28Sq_comp.comp hq hp)
      (computable₂_ratMul.comp hpow hpow)).of_eq (fun _ => by rw [pow_two])
  have hidx := computable_nat_to_rat.comp (pinned28SqrtFloor_comp.comp hsq)
  exact computable₂_ratMul.comp
    (computable₂_ratAdd.comp hidx (Computable.const ((a.val : ℚ) - 8)))
    (pinned28DyadicUnit_comp.comp ht)

/-- The grid index n satisfies n ≤ 2^t |q - p| < n + 1. -/
theorem pinned28DistanceGridIndex_spec (q p : Pinned28RatPoint) (t : ℕ) :
    (pinned28DistanceGridIndex q p t : ℝ) ≤
      dist (rationalPoint q) (rationalPoint p) * (2 : ℝ)^t ∧
    dist (rationalPoint q) (rationalPoint p) * (2 : ℝ)^t <
      (pinned28DistanceGridIndex q p t : ℝ) + 1 := by
  have hq : 0 ≤ pinned28Sq q p * ((2 : ℚ)^t)^2 := by
    unfold pinned28Sq
    exact mul_nonneg
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (sq_nonneg _)
  have hs := pinned28SqrtFloor_spec _ hq
  have hR : (((pinned28Sq q p * ((2 : ℚ)^t)^2 : ℚ)) : ℝ) =
      (dist (rationalPoint q) (rationalPoint p) * (2 : ℝ)^t)^2 := by
    push_cast
    rw [← pinned28Sq_spec]
    ring
  rw [hR, Real.sqrt_sq (mul_nonneg dist_nonneg (by positivity))] at hs
  exact hs

/-- A bounded number of corrections is enough even when different
rational input centres require different output centres. -/
theorem pinned28DistanceGridMenu_cover (q p : Pinned28RatPoint)
    (t : ℕ) (ρ : ℝ)
    (h : |dist (rationalPoint q) (rationalPoint p) - ρ| <
      5 * ((2 : ℝ) ^ t)⁻¹) :
    ∃ a : Fin 17, |(pinned28DistanceGridMenu a q p t : ℝ) - ρ| <
      ((2 : ℝ) ^ t)⁻¹ := by
  let P : ℝ := 2 ^ t
  let n : ℕ := pinned28DistanceGridIndex q p t
  let m : ℤ := ⌊ρ * P⌋
  have hP : 0 < P := by dsimp [P]; positivity
  have hScaled : |dist (rationalPoint q) (rationalPoint p) * P - ρ * P| < 5 := by
    rw [← sub_mul, abs_mul, abs_of_pos hP]
    have h' := mul_lt_mul_of_pos_right h hP
    change |dist (rationalPoint q) (rationalPoint p) - ρ| * P < 5 * P⁻¹ * P at h'
    simpa only [mul_assoc, inv_mul_cancel₀ hP.ne', mul_one] using h'
  obtain ⟨hn, hn'⟩ := pinned28DistanceGridIndex_spec q p t
  have hm : (m : ℝ) ≤ ρ * P := Int.floor_le _
  have hm' : ρ * P < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hs₁ : (n : ℝ) - 8 ≤ (m : ℝ) := by
    change (n : ℝ) ≤ dist (rationalPoint q) (rationalPoint p) * P at hn
    linarith only [(abs_lt.mp hScaled).2, hm', hn]
  have hs₂ : (m : ℝ) ≤ (n : ℝ) + 8 := by
    change dist (rationalPoint q) (rationalPoint p) * P < (n : ℝ) + 1 at hn'
    linarith only [(abs_lt.mp hScaled).1, hm, hn']
  have hI₁ : (n : ℤ) - 8 ≤ m := by exact_mod_cast hs₁
  have hI₂ : m ≤ (n : ℤ) + 8 := by exact_mod_cast hs₂
  let a₀ : ℤ := m - (n : ℤ) + 8
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; omega
  have ha₁ : a₀ < 17 := by dsimp [a₀]; omega
  have hnat : a₀.toNat < 17 := by omega
  refine ⟨⟨a₀.toNat, hnat⟩, ?_⟩
  have haeq : ((a₀.toNat : ℕ) : ℝ) + (n : ℝ) - 8 = (m : ℝ) := by
    have hZ : (a₀.toNat : ℤ) + (n : ℤ) - 8 = m := by dsimp [a₀] at *; omega
    exact_mod_cast hZ
  have hv : (pinned28DistanceGridMenu ⟨a₀.toNat, hnat⟩ q p t : ℝ) = (m : ℝ) * P⁻¹ := by
    unfold pinned28DistanceGridMenu
    push_cast
    change ((n : ℝ) + ((a₀.toNat : ℝ) - 8)) * P⁻¹ = (m : ℝ) * P⁻¹
    congr 1
    linarith only [haeq]
  rw [hv]
  change |(m : ℝ) * P⁻¹ - ρ| < P⁻¹
  have hmul : ρ * P * P⁻¹ = ρ := by rw [mul_assoc, mul_inv_cancel₀ hP.ne', mul_one]
  have hmR := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hP.le)
  have hmR' := mul_lt_mul_of_pos_right hm' (inv_pos.mpr hP)
  rw [hmul] at hmR hmR'
  rw [add_mul, one_mul] at hmR'
  exact abs_lt.mpr ⟨by linarith only [hmR'], by linarith only [hmR, inv_pos.mpr hP]⟩

end

end Kolmogorov.PointToSet
