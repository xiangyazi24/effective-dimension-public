/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SaturatedFibreCount

/-! # Exponent boundaries for saturated ancestor ranks -/

namespace Kolmogorov.PointToSet

/-- A coarse length budget never exceeds the fine length budget on the
requested range of scales, including the totalized case n = 0. -/
theorem dyadicScaledBudget_le {a b m n : ℕ} (hba : b ≤ a) (hmn : m ≤ n) :
    b*m/n ≤ a := by
  by_cases hn : n = 0
  · simp [hn]
  · apply (Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hn)).2
    exact (Nat.mul_le_mul hba hmn).trans (by rw [Nat.mul_comm a n]; exact Nat.le_add_right _ _)

/-- At or beyond the exponent boundary, the strict total budget does not
allow even one saturated ancestor. -/
theorem saturatedAddresses_eq_empty_of_exponent_boundary
    {Cell Address : Type*} [DecidableEq Address] (ancestor : Cell → Address)
    (U : Finset Cell) {a q D : ℕ} (hqa : q ≤ a) (hD : q+1 ≤ D)
    (hU : U.card < 2^(a+1)) :
    saturatedAddresses ancestor U (2^(a-q+D)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hf := (mem_saturatedAddresses_iff ancestor U (Nat.pow_pos (by decide : 0 < (2:ℕ))) y).mp hy
  have he : a+1 ≤ a-q+D := by omega
  have hp : (2:ℕ)^(a+1) ≤ 2^(a-q+D) := Nat.pow_le_pow_right (by decide) he
  exact (not_le_of_gt hU) (hp.trans (hf.trans (Finset.card_le_card (Finset.filter_subset _ _))))

/-- Below the exponent boundary, the product of the cap and the strict
rank ceiling is exactly the original description-count ceiling. -/
theorem saturatedCap_mul_rankCeiling {a q D : ℕ} (hqa : q ≤ a) (hD : D ≤ q+1) :
    (2:ℕ)^(a-q+D) * 2^((q+1)-D) = 2^(a+1) := by
  rw [← pow_add, show a-q+D + ((q+1)-D) = a+1 by omega]

/-- Below the exponent boundary the number of saturated ancestors
is strictly less than 2^J for the positive integer J=(q+1)-D. -/
theorem card_saturatedAddresses_lt_rankCeiling
    {Cell Address : Type*} [DecidableEq Address] (ancestor : Cell → Address)
    (U : Finset Cell) {a q D : ℕ} (hqa : q ≤ a) (hD : D < q+1)
    (hU : U.card < 2^(a+1)) :
    (saturatedAddresses ancestor U (2^(a-q+D))).card < 2^((q+1)-D) := by
  have h : (saturatedAddresses ancestor U (2^(a-q+D))).card * 2^(a-q+D) <
      2^((q+1)-D) * 2^(a-q+D) := by
    rw [mul_comm (2^((q+1)-D)), saturatedCap_mul_rankCeiling hqa hD.le]
    exact (card_saturatedAddresses_mul_le ancestor U _).trans_lt hU
  exact Nat.lt_of_mul_lt_mul_right h

end Kolmogorov.PointToSet
