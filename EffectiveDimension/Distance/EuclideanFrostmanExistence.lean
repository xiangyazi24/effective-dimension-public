/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanFrostmanFlow
import EffectiveDimension.Distance.EuclideanFrostmanLimit

/-! The Euclidean Frostman lemma, by dyadic cuts and weak compactness
(Mattila, Theorem 8.8). -/

namespace Kolmogorov.PointToSet

variable {d : ℕ}

open Filter MeasureTheory Set EuclideanFrostmanDyadic
open scoped ENNReal NNReal BigOperators Topology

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
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (t : ℝ≥0) {j : ℕ}
    (hμ : ∀ b, μ (cell j b) ≤ capacity t j)
    {x : (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : r ≤ side j) :
    μ (Metric.ball x r) ≤ (3 ^ d) * capacity t j := by
  calc
    _ ≤ μ (⋃ b ∈ nearby j x, cell j b) := measure_mono (ball_subset_cells hr)
    _ ≤ ∑ b ∈ nearby j x, μ (cell j b) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ nearby j x, capacity t j := Finset.sum_le_sum fun b _ => hμ b
    _ = (3 ^ d) * capacity t j := by simp [card_nearby, nsmul_eq_mul]

private theorem euclideanFrostmanMeasure_of_hausdorffMeasure_eq_top
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {t : ℝ≥0} (ht : 0 < t)
    (htop : μH[(t : ℝ)] K = ⊤) : ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      μ univ = 1 ∧ μ Kᶜ = 0 ∧ ∃ C : ℝ, MetricFrostmanBallBound μ t C := by
  obtain ⟨c, hc, hcle, hcut⟩ := exists_pos_le_cost_of_hausdorffMeasure_eq_top t htop
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hcle
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
  have hcRle : c.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hcle)
  let A : ℝ := (3 : ℝ) ^ d * (2 : ℝ) ^ (t : ℝ)
  let C : ℝ := A / c.toReal
  have hA : 0 < A := mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  have hC : 0 < C := div_pos hA hcR
  have hC1 : 1 ≤ C := by
    apply (le_div_iff₀ hcR).mpr
    have hpow : 1 ≤ (2 : ℝ) ^ (t : ℝ) := Real.one_le_rpow (by norm_num) t.prop
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hprod : (1 : ℝ) ≤ (3 : ℝ) ^ d * (2 : ℝ) ^ (t : ℝ) := by
      exact one_le_mul_of_one_le_of_one_le h3 hpow
    simpa only [one_mul, A] using hcRle.trans hprod
  choose ν hνlow hνfin hνK hνcell using
    (exists_finite_measure_of_content hK t hcut)
  have hν0 (N : ℕ) : ν N univ ≠ 0 := ne_of_gt (hc.trans_le (hνlow N))
  let μ (N : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨(ν N univ)⁻¹ • ν N, isProbabilityMeasure_iff.mpr (by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hν0 N) (hνfin N)])⟩
  refine euclideanFrostmanMeasure_of_approximants hK ht hC μ ?_ ?_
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
      have hmul : (3 ^ d) * capacity t j ≤ ENNReal.ofReal (A * r ^ (t : ℝ)) := by
        have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ)^d) := by
          rw [ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [h3, capacity, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hpow
        change (3 : ℝ)^d * side j ^ (t : ℝ) ≤ ((3 : ℝ)^d * (2 : ℝ) ^ (t : ℝ)) * r ^ (t : ℝ)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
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
        _ ≤ (μ N : Measure (EuclideanSpace ℝ (Fin d))) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ ≤ ENNReal.ofReal (C * r ^ (t : ℝ)) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hp := Real.one_le_rpow (le_of_not_ge hrl) t.prop
          calc
            (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ C * r ^ (t : ℝ) :=
              mul_le_mul hC1 hp (by norm_num) hC.le

/-- A compact Euclidean set above the given positive dimension exponent
supports a probability measure with that Frostman ball exponent. -/
theorem euclideanFrostmanLemma {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {t : ℝ≥0} (ht : 0 < t) (hdim : (t : ℝ≥0∞) < dimH K) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      μ univ = 1 ∧ μ Kᶜ = 0 ∧ ∃ C : ℝ, MetricFrostmanBallBound μ t C := by
  exact euclideanFrostmanMeasure_of_hausdorffMeasure_eq_top hK ht
    (hausdorffMeasure_of_lt_dimH hdim)

end Kolmogorov.PointToSet
