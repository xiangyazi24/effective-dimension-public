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


/-- A positive yellow real interval stays exactly yellow when both endpoints
are rounded down. The first affine cell has nonnegative score slope whenever
its starting endpoint is nonintegral. No two-step bound is used. -/
theorem pinnedYellow_floor (P : IntegerProfile)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hy : Yellow (interpolate P.value) a b) :
    PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) ⌊a⌋₊ ⌊b⌋₊ := by
  let m := ⌊a⌋₊
  have hm : (m : ℝ) ≤ a := Nat.floor_le ha
  have hmu : a < (m : ℝ) + 1 := Nat.lt_floor_add_one a
  have hbase : realScore P (m : ℝ) ≤ realScore P a := by
    rcases eq_or_lt_of_le hm with hEq | hlt
    · rw [hEq]
    · let c := min b ((m : ℝ) + 1)
      have hac : a < c := lt_min hab hmu
      have hcell_a : a ∈ Icc (m : ℝ) ((m : ℝ) + 1) := ⟨hm, hmu.le⟩
      have hcell_c : c ∈ Icc (m : ℝ) ((m : ℝ) + 1) :=
        ⟨hm.trans hac.le, min_le_right _ _⟩
      have H : realScore P a ≤ realScore P c :=
        hy ⟨hac.le, min_le_left _ _⟩
      rw [score_cell P m hcell_a, score_cell P m hcell_c] at H
      let d := (intScore P (m + 1) : ℝ) - (intScore P m : ℝ)
      have hprod : 0 ≤ (c - a) * d := by dsimp [d]; nlinarith only [H]
      have hd : 0 ≤ d := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hac)
      rw [score_nat, score_cell P m hcell_a]
      have hmul := mul_nonneg (sub_nonneg.mpr hm) hd
      dsimp [d] at hmul
      linarith only [hmul]
  refine ⟨Nat.floor_mono hab.le, ?_⟩
  intro k hk hk'
  change m ≤ k at hk
  have h : realScore P (m : ℝ) ≤ realScore P (k : ℝ) := by
    rcases eq_or_lt_of_le hk with he | hp
    · simp [he]
    · have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hp)
      have hkb : (k : ℝ) ≤ b :=
        (by exact_mod_cast hk' : (k : ℝ) ≤ ⌊b⌋₊).trans (Nat.floor_le (ha.trans hab.le))
      exact hbase.trans (hy ⟨hmu.le.trans hmk, hkb⟩)
  rw [score_nat, score_nat] at h
  unfold intScore at h
  push_cast at h
  linarith
end Kolmogorov.PointToSet
