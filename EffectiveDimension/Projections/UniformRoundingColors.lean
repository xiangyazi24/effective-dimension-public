/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionInteger
import EffectiveDimension.Distance.PinnedIntervals

/-! Exact local colour transport at inward integer endpoints. The upper
step bound is essential for yellow; teal only uses monotonicity. -/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger Set

private noncomputable def realScore (P : IntegerProfile) (x : ℝ) : ℝ :=
  interpolate P.value x - x

private def intScore (P : IntegerProfile) (n : ℕ) : ℤ :=
  (P.value n : ℤ) - n

private theorem score_cell (P : IntegerProfile) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    realScore P x = (intScore P n : ℝ) +
      (x - n) * ((intScore P (n + 1) : ℝ) - (intScore P n : ℝ)) := by
  have h := interpolate_cell P.value (n : ℤ) (by exact_mod_cast hx)
  rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast] at h
  unfold realScore intScore
  rw [h]
  push_cast
  ring

private theorem score_nat (P : IntegerProfile) (n : ℕ) :
    realScore P (n : ℝ) = (intScore P n : ℝ) := by
  rw [score_cell P n ⟨le_rfl, by linarith⟩]
  ring

private theorem int_le_of_real_lt_add_one {u v : ℤ}
    (h : (u : ℝ) < (v : ℝ) + 1) : u ≤ v := by
  by_contra hu
  have hu' : v + 1 ≤ u := by omega
  have huR : (v : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hu'
  linarith

private theorem ceil_score_gap (P : IntegerProfile)
    (hstep : ∀ n : ℕ, P.value (n + 1) ≤ P.value n + 2)
    {a : ℝ} (ha : 0 ≤ a) :
    realScore P (⌈a⌉₊ : ℝ) < realScore P a + 1 := by
  let k : ℕ := ⌊a⌋₊
  have hkl : (k : ℝ) ≤ a := Nat.floor_le ha
  have hku : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  rcases lt_or_eq_of_le hkl with hlt | he
  · have heq : ⌈a⌉₊ = k + 1 := by
      apply (Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)).mpr
      refine ⟨?_, ?_⟩
      · simpa using hlt
      · exact_mod_cast hku.le
    rw [heq, score_nat, score_cell P k ⟨hkl, hku.le⟩]
    have hΔ : (intScore P (k + 1) : ℝ) - (intScore P k : ℝ) ≤ 1 := by
      have hf : (P.value (k + 1) : ℝ) ≤ (P.value k : ℝ) + 2 := by exact_mod_cast hstep k
      unfold intScore
      push_cast
      linarith
    have hnon : 0 ≤ (k : ℝ) + 1 - a := by linarith
    have hmul := mul_le_mul_of_nonneg_left hΔ hnon
    nlinarith only [hmul, hlt]
  · rw [← he, Nat.ceil_natCast]
    linarith

private theorem floor_score_gap (P : IntegerProfile)
    {b : ℝ} (hb : 0 ≤ b) :
    realScore P (⌊b⌋₊ : ℝ) < realScore P b + 1 := by
  let k : ℕ := ⌊b⌋₊
  have hkl : (k : ℝ) ≤ b := Nat.floor_le hb
  have hku : b < (k : ℝ) + 1 := Nat.lt_floor_add_one b
  change realScore P (k : ℝ) < realScore P b + 1
  rw [score_nat, score_cell P k ⟨hkl, hku.le⟩]
  have hΔ : (intScore P k : ℝ) - (intScore P (k + 1) : ℝ) ≤ 1 := by
    have hf : (P.value k : ℝ) ≤ (P.value (k + 1) : ℝ) := by exact_mod_cast P.mono (Nat.le_succ k)
    unfold intScore
    push_cast
    linarith
  have hnon : 0 ≤ b - (k : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hΔ hnon
  nlinarith only [hmul, hku]

/-- Yellow restricts to the inward integer interval under the
additional at-most-two profile increment condition. -/
theorem pinnedYellow_inward_of_twoStep (P : IntegerProfile)
    (hstep : ∀ n : ℕ, P.value (n + 1) ≤ P.value n + 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : ⌈a⌉₊ ≤ ⌊b⌋₊)
    (hy : Yellow (interpolate P.value) a b) :
    PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) ⌈a⌉₊ ⌊b⌋₊ := by
  refine ⟨hab, ?_⟩
  intro k hk hkb
  have hka : a ≤ (k : ℝ) :=
    (Nat.le_ceil a).trans (by exact_mod_cast hk)
  have hkr : (k : ℝ) ≤ b := (by exact_mod_cast hkb : (k : ℝ) ≤ ⌊b⌋₊).trans (Nat.floor_le hb)
  have hY : realScore P a ≤ realScore P (k : ℝ) := hy ⟨hka, hkr⟩
  have hGap := ceil_score_gap P hstep ha
  rw [score_nat] at hY hGap
  have hi : intScore P ⌈a⌉₊ ≤ intScore P k := int_le_of_real_lt_add_one (by linarith)
  have hiR : (intScore P ⌈a⌉₊ : ℝ) ≤ (intScore P k : ℝ) := by exact_mod_cast hi
  unfold intScore at hiR
  push_cast at hiR
  linarith

/-- Teal restricts to inward integer endpoints for every monotone
integer profile; the downward score slope cannot be below -1. -/
theorem pinnedTeal_inward (P : IntegerProfile)
    {a b : ℝ} (hb : 0 ≤ b) (hab : ⌈a⌉₊ ≤ ⌊b⌋₊)
    (ht : Teal (interpolate P.value) a b) :
    PinnedDistanceTealInterval (fun n => (P.value n : ℝ)) ⌈a⌉₊ ⌊b⌋₊ := by
  refine ⟨hab, ?_⟩
  intro k hk hkb
  have hka : a ≤ (k : ℝ) :=
    (Nat.le_ceil a).trans (by exact_mod_cast hk)
  have hkr : (k : ℝ) ≤ b := (by exact_mod_cast hkb : (k : ℝ) ≤ ⌊b⌋₊).trans (Nat.floor_le hb)
  have hT : realScore P b ≤ realScore P (k : ℝ) := ht ⟨hka, hkr⟩
  have hGap := floor_score_gap P hb
  rw [score_nat] at hT hGap
  have hi : intScore P ⌊b⌋₊ ≤ intScore P k := int_le_of_real_lt_add_one (by linarith)
  have hiR : (intScore P ⌊b⌋₊ : ℝ) ≤ (intScore P k : ℝ) := by exact_mod_cast hi
  unfold intScore at hiR
  push_cast at hiR
  linarith

/-- The inward integer interval loses less than two units of length.
This metric bound is independent of any profile or colour assumption. -/
theorem pinnedRounding_inward_length (a b : ℝ) (ha : 0 ≤ a) :
    b - a - 2 < (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) := by
  linarith [Nat.lt_floor_add_one b, Nat.ceil_lt_add_one ha]

end Kolmogorov.PointToSet
