/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Bases

/-!
# Countable open-ball selection
A bounded-radius family of positive-radius balls in a separable pseudometric space has a countable
pairwise disjoint subfamily whose fivefold dilations cover the original family.
-/

open TopologicalSpace

namespace Metric

/-- Bounded positive radii suffice regardless of whether the centers themselves are bounded. -/
theorem exists_countable_disjoint_fivefold_ball_cover {X ι : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] (t : Set ι) (x : ι → X) (r : ι → ℝ)
    (R : ℝ) (hpos : ∀ a ∈ t, 0 < r a) (hR : ∀ a ∈ t, r a ≤ R) :
    ∃ u ⊆ t, u.Countable ∧
      (u.PairwiseDisjoint fun a => ball (x a) (r a)) ∧
      ∀ a ∈ t, ∃ b ∈ u, ball (x a) (r a) ⊆ ball (x b) (5 * r b) := by
  obtain ⟨u, hut, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t x r R hR 5 (by norm_num)
  exact ⟨u, hut, hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a ha => ⟨x a, mem_ball_self (hpos a (hut ha))⟩), hdisj, hcover⟩

open MeasureTheory

/-- Any lower bounds on the masses of the selected balls sum to at most the ambient mass. -/
theorem exists_countable_disjoint_fivefold_ball_cover_with_mass_bound {X ι : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (t : Set ι) (x : ι → X) (r : ι → ℝ) (w : ι → ENNReal)
    (R : ℝ) (hpos : ∀ a ∈ t, 0 < r a) (hR : ∀ a ∈ t, r a ≤ R)
    (hw : ∀ a ∈ t, w a ≤ μ (ball (x a) (r a))) :
    ∃ u ⊆ t, u.Countable ∧
      (u.PairwiseDisjoint fun a => ball (x a) (r a)) ∧
      (∀ a ∈ t, ∃ b ∈ u, ball (x a) (r a) ⊆ ball (x b) (5 * r b)) ∧
      (∑' a : u, w a) ≤ μ Set.univ := by
  obtain ⟨u, hut, hc, hdisj, hcover⟩ :=
    exists_countable_disjoint_fivefold_ball_cover t x r R hpos hR
  refine ⟨u, hut, hc, hdisj, hcover, ?_⟩
  calc
    (∑' a : u, w a) ≤ ∑' a : u, μ (ball (x a) (r a)) :=
      ENNReal.tsum_le_tsum (fun a => hw a (hut a.property))
    _ = μ (⋃ a ∈ u, ball (x a) (r a)) :=
      (measure_biUnion hc hdisj (fun _ _ => isOpen_ball.measurableSet)).symm
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)

end Metric
