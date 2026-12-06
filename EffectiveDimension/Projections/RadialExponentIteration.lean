/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Alternating incidence exponents

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. Alternating the
point exponent between the pin and target exponents reduces the
projection exponent deficit by a factor of four per pair of steps,
up to the losses in the two incidence estimates.
-/

namespace Kolmogorov.PointToSet

noncomputable section

private theorem renWangExponent_le_mean (s t : ℝ) :
    renWangExponent s t ≤ (s + t) / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- The first incidence step transposes the roles of the pins and targets. -/
theorem radialExponent_transpose_lower {s t v D : ℝ} (hD : 0 ≤ D)
    (hv : renWangExponent s t - D ≤ v) :
    2 * renWangExponent s t - t - D / 2 ≤ renWangExponent v s := by
  have ht := renWangExponent_le_left s t
  have hm := renWangExponent_le_mean s t
  have h1 := renWangExponent_le_one s t
  change _ ≤ min s (min ((v + s) / 2) 1)
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [hm, hD]
  · linarith only [ht, hm, hv]
  · linarith only [ht, h1, hD]

/-- A pair of incidence steps divides the deficit by four and adds
at most three halves of the loss at each step. -/
theorem radialExponent_pair_lower {s t v D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e)
    (hv : renWangExponent s t - D ≤ v) :
    renWangExponent s t - D / 4 - 3 * e / 2 ≤
      renWangExponent (renWangExponent v s - e) t - e := by
  have hfirst := radialExponent_transpose_lower hD hv
  have ht := renWangExponent_le_left s t
  have h1 := renWangExponent_le_one s t
  apply (le_sub_iff_add_le).2
  change _ ≤ min t (min ((renWangExponent v s - e + t) / 2) 1)
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [ht, hD, he]
  · linarith only [hfirst]
  · linarith only [h1, hD, he]

/-- The direction exponent after `j` pairs of alternating incidence
steps, with initial exponent `a` and loss `e` at each step. -/
def radialExponentIterate (s t a e : ℝ) : ℕ → ℝ
  | 0 => a
  | j + 1 => renWangExponent (renWangExponent (radialExponentIterate s t a e j) s - e) t - e

private theorem radialExponent_step_mem_Icc {a b v e : ℝ} (ha : 0 < a)
    (hb : 2 * a ≤ b) (ha1 : 2 * a ≤ 1) (hv : a ≤ v) (he : 0 ≤ e) (hea : e ≤ a / 4) :
    a ≤ renWangExponent v b - e ∧ renWangExponent v b - e ≤ 1 := by
  constructor
  · have h : 3 * a / 2 ≤ renWangExponent v b := by
      change _ ≤ min b (min ((v + b) / 2) 1)
      refine le_min ?_ (le_min ?_ ?_)
      · linarith only [ha, hb]
      · linarith only [hb, hv]
      · linarith only [ha, ha1]
    linarith only [h, hea, ha]
  · linarith only [renWangExponent_le_one v b, he]

/-- The exponents after each pair and its intermediate step stay in
`[a, 1]`, so each can serve as the next tube exponent. -/
theorem radialExponentIterate_bounds {s t a e : ℝ} (ha : 0 < a)
    (hs : 2 * a ≤ s) (ht : 2 * a ≤ t) (ha1 : 2 * a ≤ 1)
    (he : 0 ≤ e) (hea : e ≤ a / 4) (j : ℕ) :
    (a ≤ radialExponentIterate s t a e j ∧ radialExponentIterate s t a e j ≤ 1) ∧
      (a ≤ renWangExponent (radialExponentIterate s t a e j) s - e ∧
        renWangExponent (radialExponentIterate s t a e j) s - e ≤ 1) := by
  induction j with
  | zero =>
    refine ⟨⟨le_rfl, ?_⟩, radialExponent_step_mem_Icc ha hs ha1 le_rfl he hea⟩
    change a ≤ 1
    linarith only [ha, ha1]
  | succ j ih =>
    have hpair := radialExponent_step_mem_Icc ha ht ha1 ih.2.1 he hea
    refine ⟨hpair, radialExponent_step_mem_Icc ha hs ha1 ?_ he hea⟩
    exact hpair.1

/-- The deficit after `j` pairs is at most `(1/4)^j + 2e`. -/
theorem radialExponentIterate_lower {s t a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (j : ℕ) :
    renWangExponent s t - (1 / 4 : ℝ) ^ j - 2 * e ≤ radialExponentIterate s t a e j := by
  induction j with
  | zero =>
    rw [pow_zero, radialExponentIterate]
    linarith only [renWangExponent_le_one s t, ha, he]
  | succ j ih =>
    have hD : 0 ≤ (1 / 4 : ℝ) ^ j + 2 * e := by positivity
    have hv : renWangExponent s t - ((1 / 4 : ℝ) ^ j + 2 * e) ≤
        radialExponentIterate s t a e j := by
      linarith only [ih]
    have hpair := radialExponent_pair_lower hD he hv
    rw [radialExponentIterate, pow_succ]
    linarith only [hpair]

/-- A finite number of pairs reaches within `ε` of the target exponent.
The loss is fixed before the iteration, and all intermediate
exponents remain in `[a, 1]`. -/
theorem exists_radialExponentIterate {s t a ε : ℝ} (ha : 0 < a)
    (hs : 2 * a ≤ s) (ht : 2 * a ≤ t) (ha1 : 2 * a ≤ 1) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ a / 4 ∧ e ≤ ε / 8 ∧ ∃ J : ℕ, 0 < J ∧
      renWangExponent s t - ε < radialExponentIterate s t a e J ∧
      ∀ j : ℕ,
        (a ≤ radialExponentIterate s t a e j ∧ radialExponentIterate s t a e j ≤ 1) ∧
          (a ≤ renWangExponent (radialExponentIterate s t a e j) s - e ∧
            renWangExponent (radialExponentIterate s t a e j) s - e ≤ 1) := by
  let e := min (a / 4) (ε / 8)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hea : e ≤ a / 4 := min_le_left _ _
  have heε : e ≤ ε / 8 := min_le_right _ _
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 8 by positivity)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hj' : (1 / 4 : ℝ) ^ (j + 1) < ε / 8 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt hj
  refine ⟨e, he, hea, heε, j + 1, Nat.succ_pos j, ?_,
    radialExponentIterate_bounds ha hs ht ha1 he.le hea⟩
  have h := radialExponentIterate_lower (s := s) (t := t) ha.le he.le (j + 1)
  linarith only [h, hj', heε, hε]

end

end Kolmogorov.PointToSet
