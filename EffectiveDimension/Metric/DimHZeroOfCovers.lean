/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hausdorff dimension zero from sparse covers

If a set is covered, along a sequence of scales 2^{-m k} with m k → ∞, by N k sets of that diameter and
log₂(N k + 1) / m k → 0, then its Hausdorff dimension is zero: for each s > 0 the s-dimensional Hausdorff
measure is bounded by N k · 2^{-s m k} → 0. Used for the zero-dimensional binary images of Lutz–Qi–Yu,
"The point-to-set principle and the dimensions of Hamel bases", with the repaired block schedule.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Measure
open scoped ENNReal NNReal MeasureTheory Topology

/-- If finite covers have diameters at most a vanishing dyadic scale and
their cardinalities grow subexponentially in the scale exponent, the
Hausdorff dimension of the covered set is zero.
Lutz–Qi–Yu, Theorem 1 (arXiv:2109.10981), sparse interval-cover estimate. -/
theorem dimH_eq_zero_of_sparse_covers {X : Type*} [EMetricSpace X]
    (C : Set X) (N : ℕ → ℕ) (m : ℕ → ℕ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hcover : ∀ k, ∃ U : Fin (N k) → Set X,
      (C ⊆ ⋃ i, U i) ∧
        ∀ i, Metric.ediam (U i) ≤ (2 : ℝ≥0∞)⁻¹ ^ m k)
    (hsparse : Filter.Tendsto
      (fun k => (Real.logb 2 (N k + 1)) / (m k))
      Filter.atTop (nhds 0)) :
    dimH C = 0 := by
  classical
  borelize X
  choose U hU using hcover
  have hr : Tendsto
      (fun k : ℕ => (2 : ℝ≥0∞)⁻¹ ^ m k) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)).comp hm
  have hmpos : ∀ᶠ k in atTop, 0 < m k :=
    hm.eventually (eventually_gt_atTop 0)
  have hmeasure (d : ℝ≥0) (hd : 0 < d) :
      μH[(d : ℝ)] C = 0 := by
    have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hsmall : ∀ᶠ k in atTop,
        Real.logb 2 ((N k : ℝ) + 1) / (m k : ℝ) < (d : ℝ) / 2 := by
      simpa using hsparse.eventually (gt_mem_nhds (half_pos hdreal))
    have hpower (k : ℕ) :
        (((2 : ℝ≥0∞)⁻¹ ^ m k) ^ (d : ℝ)) =
          (2 : ℝ≥0∞) ^ (-(d : ℝ) * (m k : ℝ)) := by
      calc
        _ = ((2 : ℝ≥0∞)⁻¹) ^ ((m k : ℝ) * (d : ℝ)) :=
          (ENNReal.rpow_natCast_mul _ _ _).symm
        _ = (2 : ℝ≥0∞) ^ ((-1 : ℝ) * ((m k : ℝ) * (d : ℝ))) := by
          rw [← ENNReal.rpow_neg_one (2 : ℝ≥0∞), ← ENNReal.rpow_mul]
        _ = (2 : ℝ≥0∞) ^ (-(d : ℝ) * (m k : ℝ)) := by
          congr 1
          ring
    have hgrowth : ∀ᶠ k in atTop,
        (N k : ℝ≥0∞) * (((2 : ℝ≥0∞)⁻¹ ^ m k) ^ (d : ℝ)) ≤
          ((2 : ℝ≥0∞) ^ (-(d : ℝ) / 2)) ^ m k := by
      filter_upwards [hmpos, hsmall] with k hmk hk
      have hmkreal : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast hmk
      have hlog :
          Real.logb 2 ((N k : ℝ) + 1) ≤
            ((d : ℝ) / 2) * (m k : ℝ) :=
        ((div_lt_iff₀ hmkreal).mp hk).le
      have hNreal :
          (N k : ℝ) ≤
            (2 : ℝ) ^ (((d : ℝ) / 2) * (m k : ℝ)) := by
        have hNpos : (0 : ℝ) < (N k : ℝ) + 1 := by
          have hnat : (0 : ℝ) ≤ (N k : ℝ) := Nat.cast_nonneg _
          linarith only [hnat]
        have hbound :=
          (Real.logb_le_iff_le_rpow
            (by norm_num : (1 : ℝ) < 2) hNpos).mp hlog
        linarith only [hbound]
      have hN :
          (N k : ℝ≥0∞) ≤
            (2 : ℝ≥0∞) ^ (((d : ℝ) / 2) * (m k : ℝ)) := by
        calc
          (N k : ℝ≥0∞) = ENNReal.ofReal (N k : ℝ) := by simp
          _ ≤ ENNReal.ofReal
              ((2 : ℝ) ^ (((d : ℝ) / 2) * (m k : ℝ))) :=
            ENNReal.ofReal_le_ofReal hNreal
          _ = (2 : ℝ≥0∞) ^ (((d : ℝ) / 2) * (m k : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_pos
              (by norm_num : (0 : ℝ) < 2)]
            norm_num
      calc
        (N k : ℝ≥0∞) * (((2 : ℝ≥0∞)⁻¹ ^ m k) ^ (d : ℝ)) =
            (N k : ℝ≥0∞) *
              (2 : ℝ≥0∞) ^ (-(d : ℝ) * (m k : ℝ)) := by
                rw [hpower]
        _ ≤ (2 : ℝ≥0∞) ^ (((d : ℝ) / 2) * (m k : ℝ)) *
              (2 : ℝ≥0∞) ^ (-(d : ℝ) * (m k : ℝ)) :=
          mul_le_mul_left hN _
        _ = (2 : ℝ≥0∞) ^ (-(d : ℝ) / 2 * (m k : ℝ)) := by
          calc
            (2 : ℝ≥0∞) ^ (((d : ℝ) / 2) * (m k : ℝ)) *
                (2 : ℝ≥0∞) ^ (-(d : ℝ) * (m k : ℝ)) =
              (2 : ℝ≥0∞) ^ (((d : ℝ) / 2) * (m k : ℝ) +
                (-(d : ℝ) * (m k : ℝ))) :=
                  (ENNReal.rpow_add
                    (((d : ℝ) / 2) * (m k : ℝ))
                    (-(d : ℝ) * (m k : ℝ))
                    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
                    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm
            _ = (2 : ℝ≥0∞) ^ (-(d : ℝ) / 2 * (m k : ℝ)) := by
              congr 1
              ring
        _ = ((2 : ℝ≥0∞) ^ (-(d : ℝ) / 2)) ^ m k :=
          ENNReal.rpow_mul_natCast _ _ _
    have hneg : -(d : ℝ) / 2 < 0 := by
      linarith only [hdreal]
    have hbase : (2 : ℝ≥0∞) ^ (-(d : ℝ) / 2) < 1 :=
      ENNReal.rpow_lt_one_of_one_lt_of_neg
        (by norm_num : (1 : ℝ≥0∞) < 2) hneg
    have hdecay : Tendsto
        (fun k : ℕ => ((2 : ℝ≥0∞) ^ (-(d : ℝ) / 2)) ^ m k)
        atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hbase).comp hm
    have hsum : ∀ᶠ k in atTop,
        (∑ i : Fin (N k), Metric.ediam (U k i) ^ (d : ℝ)) ≤
          ((2 : ℝ≥0∞) ^ (-(d : ℝ) / 2)) ^ m k := by
      filter_upwards [hgrowth] with k hk
      calc
        (∑ i : Fin (N k), Metric.ediam (U k i) ^ (d : ℝ)) ≤
            ∑ _i : Fin (N k),
              (((2 : ℝ≥0∞)⁻¹ ^ m k) ^ (d : ℝ)) := by
                apply Finset.sum_le_sum
                intro i hi
                exact ENNReal.rpow_le_rpow ((hU k).2 i) hdreal.le
        _ = (N k : ℝ≥0∞) *
              (((2 : ℝ≥0∞)⁻¹ ^ m k) ^ (d : ℝ)) := by simp
        _ ≤ _ := hk
    have hsumlim :
        liminf (fun k : ℕ =>
          ∑ i : Fin (N k), Metric.ediam (U k i) ^ (d : ℝ))
          atTop ≤ (0 : ℝ≥0∞) := by
      calc
        _ ≤ liminf (fun k : ℕ =>
            ((2 : ℝ≥0∞) ^ (-(d : ℝ) / 2)) ^ m k) atTop := by
          exact liminf_le_liminf hsum (by isBoundedDefault)
        _ = 0 := hdecay.liminf_eq
    have hH :
        μH[(d : ℝ)] C ≤
          liminf (fun k : ℕ =>
            ∑ i : Fin (N k), Metric.ediam (U k i) ^ (d : ℝ))
            atTop :=
      hausdorffMeasure_le_liminf_sum (d : ℝ) C
        (fun k => (2 : ℝ≥0∞)⁻¹ ^ m k) hr U
        (Eventually.of_forall fun k i => (hU k).2 i)
        (Eventually.of_forall fun k => (hU k).1)
    exact le_antisymm (hH.trans hsumlim) bot_le
  apply le_antisymm ?_ bot_le
  by_contra! hpos
  obtain ⟨d, hdzero, hdlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hd : (0 : ℝ≥0) < d := by
    rw [bot_eq_zero] at hdzero
    exact_mod_cast hdzero
  have hle : dimH C ≤ (d : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top
      (by rw [hmeasure d hd]; exact ENNReal.zero_ne_top)
  exact (not_lt_of_ge hle) hdlt

end Kolmogorov.PointToSet
