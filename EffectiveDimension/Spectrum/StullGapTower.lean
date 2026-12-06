/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.MaskedReal

/-!
# Tower-sparse binary gaps

For Stull, arXiv:2102.00134v3, Proposition 18 and Lemma 19. Positions
`[8T_k, 9T_k)` are erased, where `T_0 = 1` and `T_{k+1} = 2^(32 T_k)`.
The mask is primitive recursive, the erased positions below any precision
are counted, and the tower grows so fast that earlier gaps are negligible.
-/

namespace Kolmogorov.PointToSet

open Finset
open scoped Computability BigOperators

/-- The tower of gap scales. -/
def gapTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (32 * gapTower k)

theorem gapTower_pos (k : ℕ) : 0 < gapTower k := by
  induction k with
  | zero => simp [gapTower]
  | succ k _ => simp only [gapTower]; positivity

private theorem thousand_le_pow (t : ℕ) (ht : 1 ≤ t) : 1000 * t ≤ 2 ^ (32 * t) := by
  have h1 : t < 2 ^ t := Nat.lt_two_pow_self
  have h2 : 2 ^ (10 + t) ≤ 2 ^ (32 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h2
  have h3 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  rw [h3] at h2
  omega

theorem gapTower_growth (k : ℕ) : 1000 * gapTower k ≤ gapTower (k + 1) :=
  thousand_le_pow _ (gapTower_pos k)

theorem gapTower_lt_succ (k : ℕ) : gapTower k < gapTower (k + 1) := by
  have := gapTower_growth k
  have := gapTower_pos k
  omega

theorem gapTower_strictMono : StrictMono gapTower := strictMono_nat_of_lt_succ gapTower_lt_succ

theorem gapTower_ge (k : ℕ) : k ≤ gapTower k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have := gapTower_lt_succ k
      omega

theorem gapTower_sum_le (k : ℕ) : ∑ i ∈ range k, gapTower i ≤ gapTower k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have := gapTower_growth k
      omega

/-- Earlier gaps are negligible: their total length is at most a five
hundredth of the current scale. -/
theorem gapTower_earlier_sum_small (k : ℕ) (hk : 1 ≤ k) :
    500 * ∑ i ∈ range k, gapTower i ≤ gapTower k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have h1 := gapTower_sum_le m
  have h2 := gapTower_growth m
  omega

/-- One step of the scan for the largest tower element below a bound. -/
def gapScanStep (n IH : ℕ) : ℕ := if 2 ^ (32 * IH) ≤ n + 1 then 2 ^ (32 * IH) else IH

/-- `gapScan n` is the largest tower element at most `n` (and one for `n = 0`). -/
def gapScan : ℕ → ℕ := Nat.rec 1 gapScanStep

theorem gapScan_succ (n : ℕ) : gapScan (n + 1) = gapScanStep n (gapScan n) := rfl

theorem gapScan_spec (n : ℕ) : ∃ k, gapScan n = gapTower k ∧
    (1 ≤ n → gapTower k ≤ n ∧ n < gapTower (k + 1)) := by
  induction n with
  | zero => exact ⟨0, rfl, fun h => absurd h (by omega)⟩
  | succ n ih =>
      obtain ⟨k, hk, hrng⟩ := ih
      have hT : gapTower (k + 1) = 2 ^ (32 * gapScan n) := by rw [hk]; rfl
      rw [gapScan_succ]
      unfold gapScanStep
      by_cases hc : 2 ^ (32 * gapScan n) ≤ n + 1
      · simp only [hc, ↓reduceIte]
        refine ⟨k + 1, hT.symm, fun _ => ⟨hT ▸ hc, ?_⟩⟩
        have hn : 1 ≤ n := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0
            have : gapScan 0 = 1 := rfl
            rw [this] at hc
            norm_num at hc
          · exact h0
        have := (hrng hn).2
        have := gapTower_lt_succ (k + 1)
        omega
      · simp only [hc, ↓reduceIte]
        refine ⟨k, hk, fun _ => ⟨?_, by omega⟩⟩
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          have : gapScan 0 = 1 := rfl
          have h1 : gapTower k = 1 := by rw [← hk]; exact this
          omega
        · have := (hrng h0).1
          omega

theorem gapScan_primrec : Primrec gapScan := by
  have hpow : Primrec fun p : ℕ × ℕ => 2 ^ (32 * p.2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.const 32) Primrec.snd)
  have hstep : Primrec₂ gapScanStep := by
    unfold gapScanStep
    exact Primrec.ite (Primrec.nat_le.comp hpow (Primrec.succ.comp Primrec.fst)) hpow Primrec.snd
  exact Primrec.nat_rec₁ 1 hstep

/-- The erased positions: `[8T_k, 9T_k)` for each `k`. A position is kept
when the mask is true. -/
def gapMask (n : ℕ) : Bool :=
  !(decide (8 * gapScan (n / 8) ≤ n) && decide (n < 9 * gapScan (n / 8)))

theorem gapMask_primrec : Primrec gapMask := by
  have hs : Primrec fun n => gapScan (n / 8) :=
    gapScan_primrec.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 8))
  exact Primrec.not.comp (Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.nat_mul.comp (Primrec.const 8) hs) Primrec.id)
    (Primrec.nat_lt.decide.comp Primrec.id (Primrec.nat_mul.comp (Primrec.const 9) hs)))

theorem gapMask_eq_false_iff (n : ℕ) :
    gapMask n = false ↔ ∃ k, 8 * gapTower k ≤ n ∧ n < 9 * gapTower k := by
  constructor
  · intro h
    simp only [gapMask, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, hk, _⟩ := gapScan_spec (n / 8)
    rw [hk] at h
    exact ⟨k, h⟩
  · rintro ⟨k, h₁, h₂⟩
    have hp := gapTower_pos k
    have hgr := gapTower_growth k
    have hd₁ : gapTower k ≤ n / 8 := by omega
    have hd₂ : n / 8 < gapTower (k + 1) := by omega
    obtain ⟨j, hj, hjr⟩ := gapScan_spec (n / 8)
    obtain ⟨hj₁, hj₂⟩ := hjr (by omega)
    have hjk : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have : gapTower (j + 1) ≤ gapTower k := gapTower_strictMono.monotone (by omega)
        omega
      · exact h
      · have : gapTower (k + 1) ≤ gapTower j := gapTower_strictMono.monotone (by omega)
        omega
    subst hjk
    simp only [gapMask, hj]
    simp [h₁, h₂]

private theorem maskOffCount_eq_card (m : ℕ → Bool) (r : ℕ) :
    maskOffCount m r = ((range r).filter (fun n => m n = false)).card := by
  unfold maskOffCount
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext n
  simp

/-- At least one scale's worth of positions below `r` are erased once `r` passes `9T_k`. -/
theorem gapOff_count_ge (k r : ℕ) (hr : 9 * gapTower k ≤ r) :
    gapTower k ≤ maskOffCount gapMask r := by
  rw [maskOffCount_eq_card]
  have hsub : Ico (8 * gapTower k) (9 * gapTower k) ⊆ (range r).filter (fun n => gapMask n = false) := by
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_filter, mem_range, gapMask_eq_false_iff]
    exact ⟨by omega, k, hn.1, hn.2⟩
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

/-- Erased positions below `r ≤ 8T_{k+1}`: all earlier gaps plus the part of the
`k`-th gap below `r`. -/
theorem gapOff_count_le (k r : ℕ) (hr : r ≤ 8 * gapTower (k + 1)) :
    maskOffCount gapMask r ≤ (∑ i ∈ range k, gapTower i) +
      (min r (9 * gapTower k) - 8 * gapTower k) := by
  rw [maskOffCount_eq_card]
  have hsub : (range r).filter (fun n => gapMask n = false) ⊆
      (range k).biUnion (fun i => Ico (8 * gapTower i) (9 * gapTower i)) ∪
        Ico (8 * gapTower k) (min r (9 * gapTower k)) := by
    intro n hn
    rw [mem_filter, mem_range, gapMask_eq_false_iff] at hn
    obtain ⟨hnr, i, h₁, h₂⟩ := hn
    have hik : i ≤ k := by
      by_contra hcon
      have : gapTower (k + 1) ≤ gapTower i := gapTower_strictMono.monotone (by omega)
      omega
    rw [mem_union]
    rcases Nat.lt_or_ge i k with h | h
    · left
      exact mem_biUnion.mpr ⟨i, mem_range.mpr h, mem_Ico.mpr ⟨h₁, h₂⟩⟩
    · right
      have : i = k := le_antisymm hik h
      subst this
      exact mem_Ico.mpr ⟨h₁, lt_min hnr h₂⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : ((range k).biUnion (fun i => Ico (8 * gapTower i) (9 * gapTower i))).card ≤
      ∑ i ∈ range k, gapTower i := by
    refine card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.card_Ico]
    omega
  rw [Nat.card_Ico]
  omega

end Kolmogorov.PointToSet
