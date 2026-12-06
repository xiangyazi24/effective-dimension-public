/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Metric.Cylinder

/-!
# Exact cylinder hulls

A non-singleton subset of binary Cantor space fits into a cylinder with exactly
the same diameter: use the first coordinate where its points can disagree.
This is a special feature of the explicit first-difference metric. The empty
and singleton cases are kept separate.
-/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Metric
open scoped ENNReal

local instance cylinderHullMetric : MetricSpace CantorSeq := PiNat.metricSpace

/-- Every non-singleton Cantor set has a cylinder hull of exactly the same
extended diameter. No closedness, compactness, or measurability is required. -/
theorem exists_cylinder_hull_of_not_subsingleton
    {S : Set CantorSeq} (hS : ¬ S.Subsingleton) :
    ∃ w : BitString, S ⊆ cantorCylinder w ∧
      Metric.ediam (cantorCylinder w) = Metric.ediam S := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hS
  have hex : ∃ n : ℕ, ∃ z ∈ S, z n ≠ x n := by
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hxy.symm
    exact ⟨n, y, hy, hn⟩
  let n := Nat.find hex
  have hsub : S ⊆ PiNat.cylinder x n := by
    intro z hz i hi
    by_contra h
    exact Nat.find_min hex hi ⟨z, hz, h⟩
  have hcover : S ⊆ cantorCylinder (cantorPrefix x n) := by
    simpa only [piNat_cylinder_eq_cantorCylinder] using hsub
  refine ⟨cantorPrefix x n, hcover, le_antisymm ?_ (Metric.ediam_mono hcover)⟩
  obtain ⟨z, hz, hzne⟩ := Nat.find_spec hex
  have hdist : (1 / 2 : ℝ) ^ n ≤ dist z x := by
    apply le_of_not_gt
    intro hlt
    exact hzne (PiNat.apply_eq_of_dist_lt hlt le_rfl)
  rw [← piNat_cylinder_eq_cantorCylinder, ediam_piNat_cylinder]
  calc
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ ENNReal.ofReal (dist z x) :=
      ENNReal.ofReal_le_ofReal hdist
    _ = edist z x := (edist_dist z x).symm
    _ ≤ Metric.ediam S := Metric.edist_le_ediam_of_mem hz hx

/-- A singleton can be covered by a cylinder of arbitrarily small positive
exponent cost. This handles zero-diameter cover elements without dividing by
their diameter. -/
theorem exists_prefix_alphaMass_lt (x : CantorSeq) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ n : ℕ, intervalAlphaMass α (cantorPrefix x n) < ENNReal.ofReal ε := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one hhalf (by norm_num) hα
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hq
  refine ⟨n, ?_⟩
  rw [intervalAlphaMass_eq_ediam_rpow, ← piNat_cylinder_eq_cantorCylinder,
    ediam_piNat_cylinder,
    ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  rw [← Real.rpow_natCast_mul hhalf, mul_comm, Real.rpow_mul_natCast hhalf]
  exact hn

/-- Every set has an optional cylinder cover costing no more than its metric
diameter cost plus an arbitrarily small positive error. -/
theorem exists_optional_cylinder_cover_cost_le_add (S : Set CantorSeq) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ w : Option BitString, S ⊆ w.elim ∅ cantorCylinder ∧
      coverAlphaMass α w ≤ Metric.ediam S ^ α + ENNReal.ofReal ε := by
  classical
  by_cases hS : S.Subsingleton
  · rcases Set.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · exact ⟨none, by simp, by simp⟩
    · obtain ⟨n, hn⟩ := exists_prefix_alphaMass_lt x hα hε
      refine ⟨some (cantorPrefix x n), ?_, ?_⟩
      · intro y hy
        rw [hS hy hx]
        exact mem_cantorCylinder_cantorPrefix x n
      · exact hn.le.trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨w, hcover, hdiam⟩ := exists_cylinder_hull_of_not_subsingleton hS
    refine ⟨some w, hcover, ?_⟩
    change intervalAlphaMass α w ≤ _
    rw [intervalAlphaMass_eq_ediam_rpow, hdiam]
    exact le_add_of_nonneg_right (by positivity)

end

end EffectiveDimension.CantorMetric
