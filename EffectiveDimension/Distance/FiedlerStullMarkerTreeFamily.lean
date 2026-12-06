/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeFrostman
import EffectiveDimension.Distance.FiedlerStullLemma28Pinned

/-!
# The marker-stage Frostman family and the refutation of the pinned Lemma 28

Fiedler–Stull (2309.11701), Lemma 28 with the pin conditions of Section 4, strict saturation.

The probability measure of the tree of good marker stages has exponent `7/5` and is supported on
the limit set of the tree, a compact set of marker-stage targets for the empty oracle; for every
extra oracle almost every point retains the empty base oracle. This is
`MarkerStageFrostmanFamily`, and the pinned form of Lemma 28 is false at strict saturation.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Kolmogorov
open scoped ENNReal NNReal Classical

noncomputable section

namespace MarkerTree

/-- The ball bound with exponent `7/5`. -/
theorem tree_frostman (A : Set ℕ) {μ : Measure PlanePoint} [IsProbabilityMeasure μ]
    (hμ : ∀ d, ∀ G : Set PlanePoint, IsOpen G →
      μ G ≤ ∑ u ∈ ((tree A).V d).filter (fun u => ((tree A).ball u ∩ G).Nonempty), (tree A).wt u)
    (hsupp : μ ((tree A).limitSet)ᶜ = 0) :
    ∃ Cf : ℝ, FrostmanBallBound μ (7 / 5 : ℝ≥0) Cf := by
  obtain ⟨κ, hκ1, hκ⟩ := cell_mass_exp A hμ hsupp
  have ht : (((7 / 5 : ℝ≥0)) : ℝ) = 7 / 5 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((7 : ℝ) / 5) := by positivity
  refine ⟨9 * κ * (2 : ℝ) ^ ((7 : ℝ) / 5) + 4, ⟨by norm_num, by positivity, fun x ρ hρ => ?_⟩⟩
  rw [ht]
  by_cases hρ1 : ρ ≤ 1
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hρ hρ1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hcov := EuclideanFrostmanDyadic.ball_subset_cells (n := n) (x := x) (r := ρ)
      (by simpa [EuclideanFrostmanDyadic.side] using hn2)
    have hcell : ∀ b ∈ EuclideanFrostmanDyadic.nearby n x,
        μ (EuclideanFrostmanDyadic.cell n b) ≤
          ENNReal.ofReal (κ * (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5)) := fun b _ =>
      (measure_mono (cell_subset_codeCell n b)).trans (hκ n _)
    have hsum : μ (Metric.ball x ρ) ≤ 9 * ENNReal.ofReal (κ * (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5)) := by
      calc μ (Metric.ball x ρ)
          ≤ μ (⋃ b ∈ EuclideanFrostmanDyadic.nearby n x, EuclideanFrostmanDyadic.cell n b) :=
            measure_mono hcov
        _ ≤ ∑ b ∈ EuclideanFrostmanDyadic.nearby n x,
            μ (EuclideanFrostmanDyadic.cell n b) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _b ∈ EuclideanFrostmanDyadic.nearby n x,
            ENNReal.ofReal (κ * (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5)) := Finset.sum_le_sum hcell
        _ = 9 * ENNReal.ofReal (κ * (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5)) := by
            rw [Finset.sum_const, EuclideanFrostmanDyadic.card_nearby, nsmul_eq_mul]
            norm_num
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hrp : ((1 / 2 : ℝ) ^ (n + 1)) ^ ((7 : ℝ) / 5) ≤ ρ ^ ((7 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hn1.le (by norm_num)
    have hq : ((1 / 2 : ℝ) ^ (n + 1)) ^ ((7 : ℝ) / 5) =
        (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5) * (1 / 2 : ℝ) ^ ((7 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hh : (1 / 2 : ℝ) ^ ((7 : ℝ) / 5) * (2 : ℝ) ^ ((7 : ℝ) / 5) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hle : (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5) ≤ ρ ^ ((7 : ℝ) / 5) * (2 : ℝ) ^ ((7 : ℝ) / 5) := by
      have h3 : (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5) =
          ((1 / 2 : ℝ) ^ (n + 1)) ^ ((7 : ℝ) / 5) * (2 : ℝ) ^ ((7 : ℝ) / 5) := by
        rw [hq]
        calc (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5)
            = (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5) *
              ((1 / 2 : ℝ) ^ ((7 : ℝ) / 5) * (2 : ℝ) ^ ((7 : ℝ) / 5)) := by rw [hh, mul_one]
          _ = _ := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right hrp h2pos.le
    have hρp : 0 ≤ ρ ^ ((7 : ℝ) / 5) := by positivity
    have hκ0 : 0 ≤ κ := by linarith
    calc 9 * (κ * (1 / 2 : ℝ) ^ ((7 * (n : ℝ)) / 5))
        ≤ 9 * (κ * (ρ ^ ((7 : ℝ) / 5) * (2 : ℝ) ^ ((7 : ℝ) / 5))) := by gcongr
      _ = (9 * κ * (2 : ℝ) ^ ((7 : ℝ) / 5)) * ρ ^ ((7 : ℝ) / 5) := by ring
      _ ≤ (9 * κ * (2 : ℝ) ^ ((7 : ℝ) / 5) + 4) * ρ ^ ((7 : ℝ) / 5) := by
          nlinarith
  · have hρ' : 1 < ρ := lt_of_not_ge hρ1
    calc μ (Metric.ball x ρ) ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal ((9 * κ * (2 : ℝ) ^ ((7 : ℝ) / 5) + 4) * ρ ^ ((7 : ℝ) / 5)) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 : ℝ) ≤ ρ ^ ((7 : ℝ) / 5) := Real.one_le_rpow hρ'.le (by norm_num)
          have hκ0 : 0 ≤ κ := by linarith
          have : 0 ≤ 9 * κ * (2 : ℝ) ^ ((7 : ℝ) / 5) := by positivity
          nlinarith

/-- The limit set of the marker tree is compact. -/
theorem isCompact_limitSet (A : Set ℕ) : IsCompact (tree A).limitSet :=
  (tree A).isCompact_level 0 |>.of_isClosed_subset
    (isClosed_iInter fun d => (tree A).isClosed_level d) (Set.iInter_subset _ 0)

end MarkerTree

/-- Fiedler–Stull (2309.11701), Lemma 28 and Lemma 39: the marker targets of the empty oracle form
a compact family with a Frostman measure of exponent `7/5` such that, for every extra oracle,
almost every point retains the empty base oracle. -/
theorem markerStageFrostmanFamily : MarkerStageFrostmanFamily := by
  obtain ⟨μ, hprob, hlev, hopen⟩ := (MarkerTree.tree_valid (∅ : Set ℕ)).exists_measure
  have hsupp : μ ((MarkerTree.tree (∅ : Set ℕ)).limitSet)ᶜ = 0 := by
    have : ((MarkerTree.tree (∅ : Set ℕ)).limitSet)ᶜ =
        ⋃ d, ((MarkerTree.tree (∅ : Set ℕ)).level d)ᶜ := by
      unfold WeightedTree.limitSet
      rw [Set.compl_iInter]
    rw [this]
    exact measure_iUnion_null hlev
  obtain ⟨Cf, hCf⟩ := MarkerTree.tree_frostman (∅ : Set ℕ) hopen hsupp
  exact ⟨(MarkerTree.tree (∅ : Set ℕ)).limitSet, 7 / 5,
    ⟨μ, inferInstance, hprob.ne_zero, hsupp, Cf, hCf⟩,
    MarkerTree.isCompact_limitSet ∅, by norm_num, by norm_num,
    fun y hy => MarkerTree.markerStageTarget_of_mem_limitSet ∅ hy,
    fun J => MarkerTree.tree_retention ∅ hopen J⟩

/-- Fiedler–Stull (2309.11701), Lemma 28 with the pin conditions of Section 4 fails at strict
saturation. -/
theorem not_FS2309Lemma28SaturatedPinned : ¬ FS2309Lemma28SaturatedPinned :=
  not_FS2309Lemma28SaturatedPinned_of_family markerStageFrostmanFamily

end

end Kolmogorov.PointToSet
