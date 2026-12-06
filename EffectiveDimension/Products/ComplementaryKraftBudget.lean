/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryHistoryLaw
import EffectiveDimension.Products.ComplementaryStringChains
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Kraft budgets for complementary prefix histories

N. Lutz, Section 6, Lemma 12. A single global Kraft sum controls
the low-complexity prefixes at each precision. The summable
precision budgets avoid accumulating a logarithmic cost per block.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators ENNReal

noncomputable section

/-- The number of visible random bits at a partial block, including
all preceding complete blocks. N. Lutz, Section 6, literal costs. -/
def complementaryPartialRandomBits {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString) : ℕ :=
  let p := u.take (complementaryStageThreshold P j)
  complementaryHistoryRandomBits P j p +
    if complementaryStageThreshold P j <
        complementaryStageJointComplexity P j p then 0
    else u.length - complementaryStageThreshold P j

/-- At a partial block the global cylinder estimate has just one
factor of two per observed stage. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryHistoryCylinder_partial_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    (hl : complementaryStageThreshold P j ≤ u.length)
    (hr : u.length ≤ complementaryStageThreshold P (j + 1)) :
    complementaryHistoryCylinder P (j + 1) u *
      (2 : ℝ) ^ complementaryPartialRandomBits P j u ≤
        (2 : ℝ) ^ (j + 1) := by
  let p := u.take (complementaryStageThreshold P j)
  let v := u.drop (complementaryStageThreshold P j)
  have hp : p.length = complementaryStageThreshold P j := by
    simp only [p, List.length_take, min_eq_left hl]
  have hv : v.length ≤ complementaryBlockBitLength P j := by
    rw [← complementaryStageThreshold_add_block] at hr
    dsimp only [v]
    rw [List.length_drop]
    omega
  have hsplit : p ++ v = u := List.take_append_drop _ _
  have hc : complementaryHistoryCylinder P (j + 1) u =
      complementaryHistoryCylinder P j p * complementaryBlockCylinder P j p v := by
    rw [← hsplit]
    exact complementaryHistoryCylinder_append P j p v hp
  have hprev := complementaryHistoryCylinder_scaled_le P j p hp
  have hprev0 : 0 ≤ complementaryHistoryCylinder P j p *
      (2 : ℝ) ^ complementaryHistoryRandomBits P j p :=
    mul_nonneg (complementaryHistoryCylinder_bounds P j p).1 (by positivity)
  by_cases hz : complementaryStageThreshold P j <
      complementaryStageJointComplexity P j p
  · have hb : complementaryPartialRandomBits P j u =
        complementaryHistoryRandomBits P j p := by
      simp only [complementaryPartialRandomBits, p, hz, ↓reduceIte, Nat.add_zero]
    rw [hc, hb, pow_succ]
    calc
      _ = (complementaryHistoryCylinder P j p *
          (2 : ℝ) ^ complementaryHistoryRandomBits P j p) *
          complementaryBlockCylinder P j p v := by ring
      _ ≤ (complementaryHistoryCylinder P j p *
          (2 : ℝ) ^ complementaryHistoryRandomBits P j p) * 1 :=
        mul_le_mul_of_nonneg_left (complementaryBlockCylinder_le_one P j p v) hprev0
      _ ≤ (2 : ℝ) ^ j * 2 := by
        rw [mul_one]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
        linarith only [hprev, hpos]
  · have hb : complementaryPartialRandomBits P j u =
        complementaryHistoryRandomBits P j p + v.length := by
      simp only [complementaryPartialRandomBits, p, hz, ↓reduceIte, v, List.length_drop]
    have hnext := complementaryBlockCylinder_random_le P j p v hz hv
    rw [hc, hb, pow_add, pow_succ]
    calc
      _ = (complementaryHistoryCylinder P j p *
          (2 : ℝ) ^ complementaryHistoryRandomBits P j p) *
          (complementaryBlockCylinder P j p v * (2 : ℝ) ^ v.length) := by ring
      _ ≤ (complementaryHistoryCylinder P j p *
          (2 : ℝ) ^ complementaryHistoryRandomBits P j p) * 2 :=
        mul_le_mul_of_nonneg_left hnext hprev0
      _ ≤ (2 : ℝ) ^ j * 2 :=
        mul_le_mul_of_nonneg_right hprev (by norm_num)

/-- The accumulated bit-length schedule is nondecreasing.
N. Lutz, Section 6, block geometry. -/
theorem complementaryStageThreshold_mono {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    Monotone (complementaryStageThreshold P) := by
  intro i j hij
  exact Nat.mul_le_mul_left n (complementaryScale_monotone
    P.ratio P.ratio_pos hij)

/-- Cylinders already visible at stage i have the same probability
at every later finite horizon. N. Lutz, Section 6, consistent histories. -/
theorem complementaryHistoryCylinder_eq_of_le {n : ℕ}
    (P : ComplementaryBlockParameters n) {i J : ℕ} (hij : i ≤ J)
    (u : BitString) (hu : u.length ≤ complementaryStageThreshold P i) :
    complementaryHistoryCylinder P J u = complementaryHistoryCylinder P i u := by
  induction J generalizing i with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ J ih =>
      by_cases he : i = J + 1
      · subst i
        rfl
      · have hij' : i ≤ J := by omega
        rw [complementaryHistoryCylinder_succ_of_le P J u
          (hu.trans (complementaryStageThreshold_mono P hij'))]
        exact ih hij' hu

/-- A stage interval containing a positive precision.
N. Lutz, Section 6, floor-geometric schedule. -/
def complementaryPrecisionStage {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) : ℕ := by
  classical
  exact if h : 1 ≤ r then
    Classical.choose (complementaryScale_interval_cover_positive
      P.ratio P.ratio_pos r h)
  else 0

/-- The selected interval contains the precision.
N. Lutz, Section 6, partial block geometry. -/
theorem complementaryPrecisionStage_spec {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) (hr : 1 ≤ r) :
    complementaryStageScale P (complementaryPrecisionStage P r) ≤ r ∧
      r < complementaryStageScale P (complementaryPrecisionStage P r + 1) := by
  classical
  unfold complementaryPrecisionStage
  simp only [hr, ↓reduceDIte]
  exact Classical.choose_spec
    (complementaryScale_interval_cover_positive P.ratio P.ratio_pos r hr)

/-- The observed random-bit count depends only on the precision
prefix and the deterministic selector. N. Lutz, Section 6, literal costs. -/
def complementaryPrecisionRandomBits {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) (u : BitString) : ℕ :=
  complementaryPartialRandomBits P (complementaryPrecisionStage P r) u

/-- The finite-horizon cylinder bound at every positive precision
strictly below the horizon scale. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryPrecisionCylinder_scaled_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (J r : ℕ)
    (hr : 1 ≤ r) (hJ : r < complementaryStageScale P J)
    (u : BitString) (hu : u.length = n * r) :
    complementaryHistoryCylinder P J u *
      (2 : ℝ) ^ complementaryPrecisionRandomBits P r u ≤
        (2 : ℝ) ^ (complementaryPrecisionStage P r + 1) := by
  let j := complementaryPrecisionStage P r
  obtain ⟨hl, hh⟩ := complementaryPrecisionStage_spec P r hr
  have hjJ : j < J := by
    by_contra hn
    have h := complementaryScale_monotone P.ratio P.ratio_pos
      (Nat.le_of_not_gt hn : J ≤ j)
    exact (not_le_of_gt hJ) (h.trans hl)
  have hlow : complementaryStageThreshold P j ≤ u.length := by
    rw [hu]
    exact Nat.mul_le_mul_left n hl
  have hhigh : u.length ≤ complementaryStageThreshold P (j + 1) := by
    rw [hu]
    exact Nat.mul_le_mul_left n hh.le
  have hc := complementaryHistoryCylinder_eq_of_le P
    (show j + 1 ≤ J by omega) u hhigh
  change complementaryHistoryCylinder P J u *
      (2 : ℝ) ^ complementaryPartialRandomBits P j u ≤ (2 : ℝ) ^ (j + 1)
  rw [hc]
  exact complementaryHistoryCylinder_partial_le P j u hlow hhigh

/-- Integer deficiency budget, of logarithmic size in the precision.
N. Lutz, Section 6, summable Kraft deficits. -/
def complementaryKraftDeficit (r : ℕ) : ℕ :=
  2 * (Nat.log 2 (r + 2) + 1)

/-- The deficiency budget has at most logarithmic real size.
N. Lutz, Section 6, logarithmic error accounting. -/
theorem complementaryKraftDeficit_le_log (r : ℕ) :
    (complementaryKraftDeficit r : ℝ) ≤
      2 * complementaryConditionalLog r + 2 := by
  have hnat := Nat.pow_log_le_self 2 (by omega : r + 2 ≠ 0)
  have hreal : (2 : ℝ) ^ Nat.log 2 (r + 2) ≤ (r : ℝ) + 2 := by
    exact_mod_cast hnat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 (r + 2)) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at hlog
  unfold complementaryKraftDeficit complementaryConditionalLog
  push_cast
  linarith only [hlog]

/-- The dyadic deficit weights are dominated by telescoping weights.
N. Lutz, Section 6, finite bad-prefix budgets. -/
theorem complementaryKraftDeficit_weight_le (r : ℕ) :
    ((1 : ℝ) / 2) ^ complementaryKraftDeficit r ≤
      1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
  have hnat := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (r + 2)
  have hreal : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (Nat.log 2 (r + 2) + 1) := by
    exact_mod_cast hnat.le
  have hreal' : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 (r + 2) + 1) := by
    linarith only [hreal]
  have hprod :
      ((r : ℝ) + 1) * ((r : ℝ) + 2) ≤
        (2 : ℝ) ^ (Nat.log 2 (r + 2) + 1) *
          (2 : ℝ) ^ (Nat.log 2 (r + 2) + 1) :=
    mul_le_mul hreal' hreal (by positivity) (by positivity)
  rw [← pow_add] at hprod
  have hsum :
      Nat.log 2 (r + 2) + 1 + (Nat.log 2 (r + 2) + 1) =
        complementaryKraftDeficit r := by
    unfold complementaryKraftDeficit
    omega
  rw [hsum] at hprod
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) hprod

private theorem complementaryKraftBudget_telescope (N : ℕ) :
    (∑ k ∈ Finset.range N,
      1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) =
      (1 : ℝ) / 2 - 1 / ((N : ℝ) + 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h₂ : (N : ℝ) + 2 ≠ 0 := by positivity
      have h₃ : (N : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h₂, h₃]
      ring

/-- At every finite horizon the sum of positive-precision bad-event
budgets is at most one half. N. Lutz, Section 6, global selection. -/
theorem complementaryKraftBudget_sum_le (N : ℕ) :
    (∑ k ∈ Finset.range N,
      ((1 : ℝ) / 2) ^ complementaryKraftDeficit (k + 1)) ≤ 1 / 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range N,
          1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      apply Finset.sum_le_sum
      intro k _
      have h := complementaryKraftDeficit_weight_le (k + 1)
      push_cast at h
      convert h using 1
      ring
    _ = (1 : ℝ) / 2 - 1 / ((N : ℝ) + 2) :=
      complementaryKraftBudget_telescope N
    _ ≤ 1 / 2 := sub_le_self _ (by positivity)

/-- A prefix is bad if the joined-oracle complexity is too small
relative to its visible random-bit count and the single global budget.
N. Lutz, Section 6, Lemma 12, Kraft exclusion. -/
def complementaryKraftBad {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) (u : BitString) : Prop :=
  oracleComplexity (complementaryJoinedOracle P) u +
    (complementaryPrecisionStage P r + 1) +
      complementaryKraftDeficit r <
        complementaryPrecisionRandomBits P r u

private theorem complementaryKraftWeight_of_scaled (m : ℝ)
    (hm : 0 ≤ m) (k d j N : ℕ) (hN : k + j + d ≤ N)
    (hscaled : m * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ j) :
    m ≤ ((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ d := by
  have hpow : (2 : ℝ) ^ (k + d + j) ≤ (2 : ℝ) ^ N :=
    pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h := (mul_le_mul_of_nonneg_left hpow hm).trans hscaled
  have hprod : (m * (2 : ℝ) ^ (k + d)) * (2 : ℝ) ^ j ≤
      1 * (2 : ℝ) ^ j := by
    simpa only [pow_add, mul_assoc, one_mul] using h
  have h' : m * (2 : ℝ) ^ (k + d) ≤ 1 :=
    le_of_mul_le_mul_right hprod (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)
  calc
    m ≤ 1 / (2 : ℝ) ^ (k + d) := (le_div_iff₀ (by positivity)).2 h'
    _ = ((1 : ℝ) / 2) ^ (k + d) := by rw [div_pow, one_pow]
    _ = _ := pow_add _ _ _

/-- A bad prefix's cylinder costs no more than its conditional
Kraft weight times the precision budget. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryKraftBad_cylinder_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (J r : ℕ)
    (hr : 1 ≤ r) (hJ : r < complementaryStageScale P J)
    (u : BitString) (hu : u.length = n * r)
    (hb : complementaryKraftBad P r u) :
    complementaryHistoryCylinder P J u ≤
      ((1 : ℝ) / 2) ^ oracleComplexity (complementaryJoinedOracle P) u *
        ((1 : ℝ) / 2) ^ complementaryKraftDeficit r := by
  exact complementaryKraftWeight_of_scaled
    (complementaryHistoryCylinder P J u)
    (complementaryHistoryCylinder_bounds P J u).1
    (oracleComplexity (complementaryJoinedOracle P) u)
    (complementaryKraftDeficit r) (complementaryPrecisionStage P r + 1)
    (complementaryPrecisionRandomBits P r u)
    (Nat.le_of_lt hb)
    (complementaryPrecisionCylinder_scaled_le P J r hr hJ u hu)

/-- Finite history expectations commute with finite sums of functions.
N. Lutz, Section 6, finite union bounds. -/
theorem complementaryHistoryExpectation_sum {n : ℕ} {ι : Type*}
    (P : ComplementaryBlockParameters n) (J : ℕ)
    (I : Finset ι) (f : ι → BitString → ℝ) :
    complementaryHistoryExpectation P J (fun u => ∑ i ∈ I, f i u) =
      ∑ i ∈ I, complementaryHistoryExpectation P J (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        complementaryHistoryExpectation_const P J 0
  | @insert i I hi ih =>
      have he : (fun u => ∑ a ∈ insert i I, f a u) =
          fun u => f i u + ∑ a ∈ I, f a u := by
        funext u
        rw [Finset.sum_insert hi]
      rw [he, complementaryHistoryExpectation_add, ih, Finset.sum_insert hi]

/-- A proposition's indicator is nonnegative.
N. Lutz, Section 6, finite probability. -/
theorem complementaryEventIndicator_nonneg (p : Prop) :
    0 ≤ complementaryEventIndicator p := by
  classical
  unfold complementaryEventIndicator
  split_ifs <;> norm_num

/-- The bad event at precision r on a finite history.
N. Lutz, Section 6, Lemma 12, prefix deficit. -/
def complementaryKraftBadEvent {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) (u : BitString) : ℝ :=
  complementaryEventIndicator
    (complementaryKraftBad P r (u.take (n * r)))

/-- At each positive precision the bad event has probability at most
the summable precision budget. The proof sums Kraft weights over
distinct observed output words, not over repeated completions.
N. Lutz, Section 6, Lemma 12, finite bad-mass estimate. -/
theorem complementaryKraftBadEvent_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (J r : ℕ)
    (hr : 1 ≤ r) (hJ : r < complementaryStageScale P J) :
    complementaryHistoryExpectation P J (complementaryKraftBadEvent P r) ≤
      ((1 : ℝ) / 2) ^ complementaryKraftDeficit r := by
  classical
  let F := (stringsOfLength (n * r)).filter (complementaryKraftBad P r)
  have hpoint (u : BitString) (hu : u.length = complementaryStageThreshold P J) :
      complementaryKraftBadEvent P r u ≤
        ∑ v ∈ F, complementaryEventIndicator (v <+: u) := by
    by_cases hb : complementaryKraftBad P r (u.take (n * r))
    · have hlen : (u.take (n * r)).length = n * r := by
        rw [List.length_take, hu]
        exact min_eq_left (Nat.mul_le_mul_left n hJ.le)
      have hmem : u.take (n * r) ∈ F := by
        exact Finset.mem_filter.mpr
          ⟨(mem_stringsOfLength _ _).mpr hlen, hb⟩
      have hone : complementaryEventIndicator ((u.take (n * r)) <+: u) = 1 := by
        simp only [complementaryEventIndicator, List.take_prefix _ _, ↓reduceIte]
      unfold complementaryKraftBadEvent
      rw [show complementaryEventIndicator
        (complementaryKraftBad P r (u.take (n * r))) = 1 by
          simp only [complementaryEventIndicator, hb, ↓reduceIte]]
      rw [← hone]
      exact Finset.single_le_sum
        (fun v _ => complementaryEventIndicator_nonneg (v <+: u)) hmem
    · unfold complementaryKraftBadEvent
      rw [show complementaryEventIndicator
        (complementaryKraftBad P r (u.take (n * r))) = 0 by
          simp only [complementaryEventIndicator, hb, ↓reduceIte]]
      exact Finset.sum_nonneg fun v _ => complementaryEventIndicator_nonneg (v <+: u)
  calc
    _ ≤ complementaryHistoryExpectation P J
          (fun u => ∑ v ∈ F, complementaryEventIndicator (v <+: u)) :=
        complementaryHistoryExpectation_mono P J hpoint
    _ = ∑ v ∈ F, complementaryHistoryCylinder P J v := by
        exact complementaryHistoryExpectation_sum P J F
          (fun v u => complementaryEventIndicator (v <+: u))
    _ ≤ ∑ v ∈ F,
          ((1 : ℝ) / 2) ^ oracleComplexity (complementaryJoinedOracle P) v *
            ((1 : ℝ) / 2) ^ complementaryKraftDeficit r := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hlen, hb⟩ := Finset.mem_filter.mp hv
        exact complementaryKraftBad_cylinder_le P J r hr hJ v
          ((mem_stringsOfLength _ _).mp hlen) hb
    _ = (∑ v ∈ F, ((1 : ℝ) / 2) ^
          oracleComplexity (complementaryJoinedOracle P) v) *
          ((1 : ℝ) / 2) ^ complementaryKraftDeficit r := by
        rw [Finset.sum_mul]
    _ ≤ _ := by
        have hK : (∑ v ∈ F, ((1 : ℝ) / 2) ^
            oracleComplexity (complementaryJoinedOracle P) v) ≤ 1 :=
          oracleConditionalKraft_finset (complementaryJoinedOracle P) [] F
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hK
            (by positivity : 0 ≤ ((1 : ℝ) / 2) ^ complementaryKraftDeficit r)

end

end Kolmogorov.PointToSet
