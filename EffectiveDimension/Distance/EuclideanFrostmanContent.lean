/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanFrostmanDyadic

/-! Positivity of dyadic content for Mattila, Theorem 8.8. -/

namespace Kolmogorov.PointToSet.EuclideanFrostmanDyadic

open Filter MeasureTheory Set
variable {d : ℕ}

open scoped ENNReal NNReal BigOperators Topology

/-- A dyadic level together with a coordinate label. -/
abbrev Square (d : ℕ) := ℕ × Index d

/-- The Frostman capacity of one cell at the given dyadic level. -/
noncomputable def capacity (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (side n ^ (t : ℝ))

/-- Each cell has positive Frostman capacity. -/
theorem capacity_pos (t : ℝ≥0) (n : ℕ) : 0 < capacity t n :=
  ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (side_pos n) _)

/-- Cell capacities are finite. -/
theorem capacity_ne_top (t : ℝ≥0) (n : ℕ) : capacity t n ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Dyadic side lengths decrease with level. -/
theorem side_antitone : Antitone side := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

/-- Dyadic capacity decreases with level. -/
theorem capacity_antitone (t : ℝ≥0) : Antitone (capacity t) := by
  intro i j hij
  exact ENNReal.ofReal_le_ofReal <|
    Real.rpow_le_rpow (side_pos j).le (side_antitone hij) t.prop

/-- Level-zero capacity is one. -/
@[simp] theorem capacity_zero (t : ℝ≥0) : capacity t 0 = 1 := by
  simp [capacity, side]

/-- Every cell capacity is at most one. -/
theorem capacity_le_one (t : ℝ≥0) (n : ℕ) : capacity t n ≤ 1 := by
  rw [← capacity_zero t]
  exact capacity_antitone t (Nat.zero_le n)

/-- A finite mixed-level dyadic cover. -/
def covering (K : Set (EuclideanSpace ℝ (Fin d))) (F : Finset (Square d)) : Prop :=
  K ⊆ ⋃ q ∈ F, cell q.1 q.2

/-- The sum of cell capacities in a finite cover. -/
noncomputable def cost (t : ℝ≥0) (F : Finset (Square d)) : ℝ≥0∞ :=
  ∑ q ∈ F, capacity t q.1

/-- The diameter cost of a cell is bounded by its capacity with a dimension constant. -/
theorem ediam_rpow_le (t : ℝ≥0) (q : Square d) :
    Metric.ediam (cell q.1 q.2) ^ (t : ℝ) ≤
      ENNReal.ofReal (((d : ℝ) + 1) ^ (t : ℝ)) * capacity t q.1 := by
  calc
    _ ≤ ENNReal.ofReal (((d : ℝ) + 1) * side q.1) ^ (t : ℝ) :=
      ENNReal.rpow_le_rpow (ediam_cell_le q.1 q.2) t.prop
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (x := ((d : ℝ) + 1) * side q.1) (p := (t : ℝ)) (mul_nonneg (by positivity) (side_pos q.1).le) t.prop, capacity,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) (side_pos q.1).le,
        ENNReal.ofReal_mul (by positivity)]

/-- Infinite Hausdorff measure forces a positive uniform lower bound on the
cost of any finite mixed-level dyadic cover. -/
theorem exists_pos_le_cost_of_hausdorffMeasure_eq_top
    {K : Set (EuclideanSpace ℝ (Fin d))} (t : ℝ≥0) (hK : μH[(t : ℝ)] K = ⊤) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≤ 1 ∧ ∀ F : Finset (Square d),
      covering K F → c ≤ cost t F := by
  classical
  by_contra hh
  have H (n : ℕ) : ∃ F, covering K F ∧ cost t F < capacity t n := by
    by_contra hn
    apply hh
    refine ⟨capacity t n, capacity_pos t n, capacity_le_one t n, ?_⟩
    push Not at hn
    exact hn
  choose F hF hsmall using H
  have hlevel (n : ℕ) (q : F n) : n ≤ q.val.1 := by
    by_contra hn
    have h₁ : capacity t n ≤ capacity t q.val.1 :=
      capacity_antitone t (le_of_not_ge hn)
    have h₂ : capacity t q.val.1 ≤ cost t (F n) :=
      Finset.single_le_sum (f := fun e : Square d => capacity t e.1) (fun _ _ => bot_le) q.prop
    exact (not_le_of_gt (hsmall n)) (h₁.trans h₂)
  let A : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) ^ (t : ℝ))
  let U (n : ℕ) (q : F n) : Set (EuclideanSpace ℝ (Fin d)) := cell q.val.1 q.val.2
  have hlim : Tendsto (fun n => ENNReal.ofReal (((d : ℝ) + 1) * side n)) atTop (𝓝 0) := by
    have h : Tendsto side atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ENNReal.tendsto_ofReal (h.const_mul ((d : ℝ) + 1))
  have hdim : μH[(t : ℝ)] K ≤
      liminf (fun n => ∑ q : F n, Metric.ediam (U n q) ^ (t : ℝ)) atTop := by
    apply Measure.hausdorffMeasure_le_liminf_sum _ _ _ hlim U
    · filter_upwards [] with n q
      exact (ediam_cell_le _ _).trans (ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_left (side_antitone (hlevel n q)) (by positivity))
    · filter_upwards [] with n
      intro x hx
      have he := hF n hx
      simp only [mem_iUnion] at he ⊢
      obtain ⟨q, hq, hxq⟩ := he
      exact ⟨⟨q, hq⟩, hxq⟩
  have hle (n : ℕ) : ∑ q : F n, Metric.ediam (U n q) ^ (t : ℝ) ≤ A := by
    calc
      _ ≤ ∑ q : F n, A * capacity t q.val.1 :=
        by
          apply Finset.sum_le_sum
          intro q _
          change Metric.ediam (cell q.val.1 q.val.2) ^ (t : ℝ) ≤ _
          exact ediam_rpow_le t q.val
      _ = A * cost t (F n) := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort (F n) (fun e : Square d => capacity t e.1)]
        rfl
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left ((hsmall n).le.trans (capacity_le_one t n)) bot_le
      _ = A := mul_one _
  have hfin := hdim.trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall hle))
  rw [hK] at hfin
  exact ENNReal.ofReal_ne_top (top_unique hfin)

end Kolmogorov.PointToSet.EuclideanFrostmanDyadic
