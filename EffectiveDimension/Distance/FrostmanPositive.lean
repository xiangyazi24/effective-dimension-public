/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanFlow
import EffectiveDimension.Distance.FrostmanLimit

/-! Endpoint planar Frostman lemma from positive Hausdorff measure.
The positive-content proof strengthens the existing dyadic cut argument:
when all cut costs can go to zero, so do the fine Hausdorff cover costs. -/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set FrostmanDyadic
open scoped ENNReal NNReal BigOperators Topology

private theorem positive_cut_cost
    {K : Set PlanePoint} (t : ℝ≥0) (ht : 0 < t) (hK : 0 < μH[(t : ℝ)] K) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≤ 1 ∧ ∀ F : Finset Square,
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
      Finset.single_le_sum (f := fun e : Square => capacity t e.1) (fun _ _ => bot_le) q.prop
    exact (not_le_of_gt (hsmall n)) (h₁.trans h₂)
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (t : ℝ))
  let U (n : ℕ) (q : F n) : Set PlanePoint := cell q.val.1 q.val.2
  have hlim : Tendsto (fun n => ENNReal.ofReal (2 * side n)) atTop (𝓝 0) := by
    have h : Tendsto side atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ENNReal.tendsto_ofReal (h.const_mul (2 : ℝ))
  have hdim : μH[(t : ℝ)] K ≤
      liminf (fun n => ∑ q : F n, Metric.ediam (U n q) ^ (t : ℝ)) atTop := by
    apply Measure.hausdorffMeasure_le_liminf_sum _ _ _ hlim U
    · filter_upwards [] with n q
      exact (ediam_cell_le _ _).trans (ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_left (side_antitone (hlevel n q)) (by norm_num))
    · filter_upwards [] with n
      intro x hx
      have he := hF n hx
      simp only [mem_iUnion] at he ⊢
      obtain ⟨q, hq, hxq⟩ := he
      exact ⟨⟨q, hq⟩, hxq⟩
  have hle (n : ℕ) : ∑ q : F n, Metric.ediam (U n q) ^ (t : ℝ) ≤ A * capacity t n := by
    calc
      _ ≤ ∑ q : F n, A * capacity t q.val.1 :=
        Finset.sum_le_sum (fun q _ => ediam_rpow_le t q)
      _ = A * cost t (F n) := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort (F n) (fun e : Square => capacity t e.1)]
        rfl
      _ ≤ A * capacity t n := mul_le_mul_of_nonneg_left (hsmall n).le bot_le
  have hside : Tendsto side atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrpow : Tendsto (fun n => side n ^ (t : ℝ)) atTop (𝓝 0) :=
    hside.rpow_const_nhds_zero (by exact_mod_cast ht)
  have hcap : Tendsto (capacity t) atTop (𝓝 0) := by
    change Tendsto (fun n => ENNReal.ofReal (side n ^ (t : ℝ))) atTop (𝓝 0)
    simpa using ENNReal.tendsto_ofReal hrpow
  have hweighted : Tendsto (fun n => A * capacity t n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hcap
      (Or.inr ENNReal.ofReal_ne_top)
  have hlimle := Filter.liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hle)
  rw [hweighted.liminf_eq] at hlimle
  exact hK.not_ge (hdim.trans hlimle)

private theorem exists_scale {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    ∃ j, r ≤ side j ∧ side j ≤ 2 * r := by
  classical
  have hlim : Tendsto side atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n, side n < r := (hlim.eventually_lt_const hr).exists
  have h0 : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn] at hs
    exact (not_lt_of_ge hle) (by simpa [side] using hs)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hk := Nat.find_spec hex
  rw [hj, side_succ] at hk
  refine ⟨j, le_of_not_gt (Nat.find_min hex (by rw [hj]; omega)), ?_⟩
  linarith

private theorem measure_ball_le_cell_capacity
    {μ : Measure PlanePoint} (t : ℝ≥0) {j : ℕ}
    (hμ : ∀ b, μ (cell j b) ≤ capacity t j)
    {x : PlanePoint} {r : ℝ} (hr : r ≤ side j) :
    μ (Metric.ball x r) ≤ 9 * capacity t j := by
  calc
    _ ≤ μ (⋃ b ∈ nearby j x, cell j b) := measure_mono (ball_subset_cells hr)
    _ ≤ ∑ b ∈ nearby j x, μ (cell j b) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ nearby j x, capacity t j := Finset.sum_le_sum fun b _ => hμ b
    _ = 9 * capacity t j := by simp [card_nearby, nsmul_eq_mul]

/-- Endpoint planar Frostman lemma: positivity of the Hausdorff measure
suffices even when the exponent equals the dimension of the compact set.
The proof constructs a measure by the dyadic flow and weak-limit route. -/
theorem frostmanMeasureExists_of_hausdorffMeasure_pos
    {K : Set PlanePoint} (hK : IsCompact K) {t : ℝ≥0} (ht : 0 < t)
    (hpos : 0 < μH[(t : ℝ)] K) : FrostmanMeasureExists K t := by
  obtain ⟨c, hc, hcle, hcut⟩ := positive_cut_cost t ht hpos
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hcle
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
  have hcRle : c.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hcle)
  let A : ℝ := 9 * (2 : ℝ) ^ (t : ℝ)
  let C : ℝ := A / c.toReal
  have hA : 0 < A := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hC : 0 < C := div_pos hA hcR
  have hC1 : 1 ≤ C := by
    apply (le_div_iff₀ hcR).mpr
    have hpow : 1 ≤ (2 : ℝ) ^ (t : ℝ) := Real.one_le_rpow (by norm_num) t.prop
    dsimp [A]
    linarith
  choose ν hνlow hνfin hνK hνcell using
    (exists_finite_measure_of_content hK t hcut)
  have hν0 (N : ℕ) : ν N univ ≠ 0 := ne_of_gt (hc.trans_le (hνlow N))
  let μ (N : ℕ) : ProbabilityMeasure PlanePoint :=
    ⟨(ν N univ)⁻¹ • ν N, isProbabilityMeasure_iff.mpr (by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hν0 N) (hνfin N)])⟩
  refine frostmanMeasureExists_of_approximants hK ht hC μ ?_ ?_
  · intro N
    change ((ν N univ)⁻¹ • ν N) Kᶜ = 0
    rw [Measure.smul_apply, smul_eq_mul, hνK N, mul_zero]
  · intro x r hr
    by_cases hrl : r ≤ 1
    · obtain ⟨j, hlow, hupp⟩ := exists_scale hr hrl
      refine eventually_atTop.mpr ⟨j, fun N hj => ?_⟩
      change ((ν N univ)⁻¹ • ν N) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ (t : ℝ))
      rw [Measure.smul_apply, smul_eq_mul]
      have hb := measure_ball_le_cell_capacity t (hνcell N j hj) (x := x) hlow
      have hpow := Real.rpow_le_rpow (side_pos j).le hupp t.prop
      have hmul : 9 * capacity t j ≤ ENNReal.ofReal (A * r ^ (t : ℝ)) := by
        have h9 : (9 : ℝ≥0∞) = ENNReal.ofReal 9 := by norm_num
        rw [h9, capacity, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hpow
        change 9 * side j ^ (t : ℝ) ≤ (9 * (2 : ℝ) ^ (t : ℝ)) * r ^ (t : ℝ)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      have hreal : c⁻¹ * ENNReal.ofReal (A * r ^ (t : ℝ)) =
          ENNReal.ofReal (C * r ^ (t : ℝ)) := by
        rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_toReal hct,
          ← ENNReal.ofReal_div_of_pos hcR]
        congr 1
        dsimp [C]
        ring
      exact (mul_le_mul' (ENNReal.inv_le_inv.mpr (hνlow N)) (hb.trans hmul)).trans_eq hreal
    · refine Eventually.of_forall fun N => ?_
      calc
        _ ≤ (μ N : Measure PlanePoint) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ ≤ ENNReal.ofReal (C * r ^ (t : ℝ)) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hp := Real.one_le_rpow (le_of_not_ge hrl) t.prop
          calc
            (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ C * r ^ (t : ℝ) :=
              mul_le_mul hC1 hp (by norm_num) hC.le

end Kolmogorov.PointToSet
