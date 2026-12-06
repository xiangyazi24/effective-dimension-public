/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalOracleProjection
import EffectiveDimension.Projections.ScalarProjection

/-! # Universal direction sets from the planar exceptional set estimate -/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A positive-dimensional set of directions is essentially s-dimensional
when it has dimension s and admits no countable cover by sets of smaller
Hausdorff dimension whose union equals the set. -/
def EssentiallySDimensionalDirections (D : Set Plane) (s : ℝ≥0∞) : Prop :=
  dimH D = s ∧ 0 < s ∧
    ¬ ∃ F : ℕ → Set Plane, D = ⋃ n, F n ∧ ∀ n, dimH (F n) < s

/-- The planar exceptional set estimate in Fiedler–Stull, Theorems 1 and 27,
stated as an input for the countable-cover argument. -/
abbrev FiedlerStullDirectionBound : Prop :=
  ∀ (E : Set Plane) (B : Set ℕ),
    OptimalHausdorffOracle (euclideanPresentation 2) E B →
    ∀ s : ℝ≥0∞, 0 < s → s ≤ dimH E → s ≤ 1 →
      dimH {e : Plane | e ∈ Metric.sphere 0 1 ∧
        dimH ((fun z => inner ℝ e z) '' E) < s} ≤ s

private theorem exists_rat_between_direction_bounds {a b : ℝ≥0∞} (h : a < b) :
    ∃ q : ℚ, 0 < ENNReal.ofReal (q : ℝ) ∧
      a < ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b := by
  obtain ⟨u, hu, hau, hub⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨v, _, huv, hvb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hub
  have huv' : u < v := lt_of_not_ge fun h' => huv.not_ge (ENNReal.ofReal_le_ofReal h')
  obtain ⟨q, huq, hqv⟩ := exists_rat_btwn huv'
  have hq : 0 < (q : ℝ) := hu.trans_lt huq
  have hv : 0 < v := hq.trans hqv
  exact ⟨q, ENNReal.ofReal_pos.mpr hq, hau.trans_le (ENNReal.ofReal_le_ofReal huq.le),
    ((ENNReal.ofReal_lt_ofReal_iff hv).mpr hqv).trans hvb⟩

private theorem universalDirection_of_dimension_bound
    (h27 : FiedlerStullDirectionBound) (D : Set Plane) (s : ℝ≥0∞)
    (hD : EssentiallySDimensionalDirections D s) (hunit : D ⊆ Metric.sphere 0 1)
    (E : Set Plane) (B : Set ℕ) (hB : OptimalHausdorffOracle (euclideanPresentation 2) E B)
    (hcap : min (dimH E) 1 ≤ s) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 := by
  classical
  by_contra! hnone
  let d (e : Plane) := dimH ((fun z => inner ℝ e z) '' E)
  let t (n : ℕ) := ENNReal.ofReal (((Encodable.decode (α := ℚ) n).getD 0 : ℚ) : ℝ)
  let F (n : ℕ) : Set Plane :=
    if 0 < t n ∧ t n < min (dimH E) 1 then {e | e ∈ D ∧ d e < t n} else ∅
  have hcover : D = ⋃ n, F n := by
    ext e
    constructor
    · intro he
      have hnorm : ‖e‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hunit he
      have hu : d e ≤ min (dimH E) 1 := lutzStullProjection_dimH_le e hnorm E
      have hb : d e < min (dimH E) 1 := lt_of_le_of_ne hu (hnone e he)
      obtain ⟨q, hq, heq, hqt⟩ := exists_rat_between_direction_bounds hb
      have ht : t (Encodable.encode q) = ENNReal.ofReal (q : ℝ) := by
        simp [t, Encodable.encodek]
      have hr : 0 < t (Encodable.encode q) ∧ t (Encodable.encode q) < min (dimH E) 1 := by
        rw [ht]
        exact ⟨hq, hqt⟩
      refine Set.mem_iUnion.mpr ⟨Encodable.encode q, ?_⟩
      simpa only [F, ite_eq_left hr, Set.mem_ofPred_eq, ht] using And.intro he heq
    · intro he
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp he
      by_cases ht : 0 < t n ∧ t n < min (dimH E) 1
      · exact ((show e ∈ {e | e ∈ D ∧ d e < t n} by simpa only [F, ite_eq_left ht] using hn)).1
      · simp only [F, ite_eq_right ht, Set.mem_empty_iff_false] at hn
  apply hD.2.2
  refine ⟨F, hcover, fun n => ?_⟩
  by_cases hn : 0 < t n ∧ t n < min (dimH E) 1
  · have hsub : F n ⊆ {e : Plane | e ∈ Metric.sphere 0 1 ∧ d e < t n} := by
      intro e he
      have he' : e ∈ D ∧ d e < t n := by simpa only [F, ite_eq_left hn, Set.mem_ofPred_eq] using he
      exact ⟨hunit he'.1, he'.2⟩
    have hd := h27 E B hB (t n) hn.1
      (hn.2.le.trans (min_le_left _ _)) (hn.2.le.trans (min_le_right _ _))
    exact ((dimH_mono hsub).trans hd).trans_lt (hn.2.trans_le hcap)
  · simpa only [F, ite_eq_right hn, dimH_empty] using hD.2.1

/-- Fiedler–Stull, Corollary 28(1): an essentially one-dimensional set of
unit directions attains the maximal scalar projection dimension for every
planar set with an optimal Hausdorff oracle, given Theorem 27. -/
theorem fiedlerStullCorollary28_one_of_bound
    (h27 : FiedlerStullDirectionBound) (D : Set Plane)
    (hD : EssentiallySDimensionalDirections D 1) (hunit : D ⊆ Metric.sphere 0 1)
    (E : Set Plane) (B : Set ℕ) (hB : OptimalHausdorffOracle (euclideanPresentation 2) E B) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 :=
  universalDirection_of_dimension_bound h27 D 1 hD hunit E B hB (min_le_right _ _)

/-- Fiedler–Stull, Corollary 28(2): an essentially s-dimensional set of
unit directions attains the maximal scalar projection dimension for every
planar set of dimension at most s with an optimal Hausdorff oracle, given
Theorem 27. The cover proof uses only the upper bound on the source set;
in particular it applies in the stated range s ≤ 1. -/
theorem fiedlerStullCorollary28_two_of_bound
    (h27 : FiedlerStullDirectionBound) (D : Set Plane) (s : ℝ≥0∞)
    (hD : EssentiallySDimensionalDirections D s) (hunit : D ⊆ Metric.sphere 0 1)
    (E : Set Plane) (B : Set ℕ) (hB : OptimalHausdorffOracle (euclideanPresentation 2) E B)
    (hEs : dimH E ≤ s) :
    ∃ e ∈ D, dimH ((fun z => inner ℝ e z) '' E) = min (dimH E) 1 :=
  universalDirection_of_dimension_bound h27 D s hD hunit E B hB
    ((min_le_left _ _).trans hEs)

end Kolmogorov.PointToSet
