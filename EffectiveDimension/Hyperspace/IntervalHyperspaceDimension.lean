/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.HyperspaceFiniteCovers
import EffectiveDimension.Dimension.PackingLipschitz
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Tactic

/-!
# Ordinary dimensions of the interval hyperspace

Finite-dimensional balls occur in the image of a distance-coordinate
map on the Hausdorff hyperspace. This proves Corollary D.4 of
Lutz–Lutz–Mayordomo.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

private noncomputable def intervalHyperspaceSpacing (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private theorem intervalHyperspaceSpacing_pos (n : ℕ) :
    0 < intervalHyperspaceSpacing n := by
  unfold intervalHyperspaceSpacing
  positivity

private noncomputable def intervalHyperspaceCoordinates (n : ℕ)
    (K : NonemptyCompacts ℝ) : Fin (n + 1) → ℝ :=
  fun i => Metric.infDist
    ((i.val : ℝ) * intervalHyperspaceSpacing n) (K : Set ℝ)

private theorem intervalHyperspaceCoordinates_lipschitz (n : ℕ) :
    LipschitzWith 1 (intervalHyperspaceCoordinates n) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro K L
  have h : dist (intervalHyperspaceCoordinates n K)
      (intervalHyperspaceCoordinates n L) ≤ dist K L := by
    apply (dist_pi_le_iff (dist_nonneg : 0 ≤ dist K L)).mpr
    intro i
    simpa only [intervalHyperspaceCoordinates, NNReal.coe_one, one_mul] using
      (NonemptyCompacts.lipschitz_infDist_const
        ((i.val : ℝ) * intervalHyperspaceSpacing n)).dist_le_mul K L
  simpa only [NNReal.coe_one, one_mul] using h

private theorem intervalHyperspaceCoordinates_contains_ball (n : ℕ) :
    Metric.ball
      (fun _ : Fin (n + 1) => intervalHyperspaceSpacing n / 4)
      (intervalHyperspaceSpacing n / 4) ⊆
        intervalHyperspaceCoordinates n ''
          hyperspaceOver (Set.Icc (0 : ℝ) 1) := by
  classical
  let h : ℝ := intervalHyperspaceSpacing n
  have hh : 0 < h := intervalHyperspaceSpacing_pos n
  have hr : 0 < h / 4 := by positivity
  intro x hx
  have hx' (i : Fin (n + 1)) : 0 < x i ∧ x i < h / 2 := by
    have hi := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hx) i
    change dist (x i) (h / 4) < h / 4 at hi
    rw [Real.dist_eq, abs_lt] at hi
    constructor <;> linarith only [hi.1, hi.2]
  let q : Fin (n + 1) → ℝ := fun i => (i.val : ℝ) * h + x i
  let K : NonemptyCompacts ℝ :=
    { carrier := Set.range q
      isCompact' := (Set.finite_range q).isCompact
      nonempty' := ⟨q 0, ⟨0, rfl⟩⟩ }
  refine ⟨K, ?_, ?_⟩
  · change Set.range q ⊆ Set.Icc (0 : ℝ) 1
    rintro _ ⟨i, rfl⟩
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have hn : i.val + 1 ≤ n + 1 := i.isLt
      exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hi hh.le
    have hunit : ((n : ℝ) + 1) * h = 1 := by
      dsimp [h, intervalHyperspaceSpacing]
      field_simp
    have hi0 : 0 ≤ (i.val : ℝ) * h :=
      mul_nonneg (Nat.cast_nonneg _) hh.le
    change 0 ≤ q i ∧ q i ≤ 1
    dsimp [q]
    constructor
    · linarith only [hi0, (hx' i).1]
    · nlinarith only [hm, hunit, hh, (hx' i).2]
  · funext i
    change Metric.infDist ((i.val : ℝ) * h) (Set.range q) = x i
    have hne : (Set.range q).Nonempty := ⟨q 0, ⟨0, rfl⟩⟩
    have hself : dist ((i.val : ℝ) * h) (q i) = x i := by
      rw [Real.dist_eq]
      have he : (i.val : ℝ) * h - q i = -(x i) := by
        dsimp [q]
        ring
      rw [he, abs_neg, abs_of_pos (hx' i).1]
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem
        (show q i ∈ Set.range q from ⟨i, rfl⟩)).trans_eq hself
    · apply (Metric.le_infDist hne).mpr
      rintro y ⟨j, rfl⟩
      by_cases he : j = i
      · subst j
        exact le_of_eq hself.symm
      · have hval : j.val ≠ i.val := fun hv => he (Fin.ext hv)
        rw [Real.dist_eq]
        by_cases hj : j.val < i.val
        · have hji : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hj)
          have hm := mul_le_mul_of_nonneg_right hji hh.le
          have hdist : x i ≤ (i.val : ℝ) * h - q j := by
            dsimp [q]
            nlinarith only [hm, (hx' i).2, (hx' j).2]
          exact hdist.trans (le_abs_self _)
        · have hij : i.val < j.val := by omega
          have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hij)
          have hm := mul_le_mul_of_nonneg_right hij' hh.le
          have hdist : x i ≤ -((i.val : ℝ) * h - q j) := by
            dsimp [q]
            nlinarith only [hm, hh, (hx' i).2, (hx' j).1]
          exact hdist.trans (neg_le_abs _)

/-- In the specified-radius convention, the classical point-to-set
identities give the usual comparison on complete separable spaces. -/
private theorem intervalHyperspace_dimH_le_packing
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SeparableSpace Y] [Nonempty Y] (E : Set Y) :
    dimH E ≤ metricPackingDimension E := by
  let P : Presentation Y :=
    { ι := TopologicalSpace.denseSeq Y
      dense := TopologicalSpace.denseRange_denseSeq Y
      complete := inferInstance }
  rw [classicalPointToSet P E, classicalPointToSet_upper P E]
  apply iInf_mono
  intro A
  apply iSup₂_mono
  intro x _
  change liminf (normalizedPrecisionComplexity P A x)
      (𝓝[>] (0 : ℝ)) ≤
    limsup (normalizedPrecisionComplexity P A x) (𝓝[>] (0 : ℝ))
  exact liminf_le_limsup

private theorem intervalHyperspace_top_of_succ_le (d : ℝ≥0∞)
    (hd : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ≤ d) :
    d = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_gt d.toReal
  have hle : ((m + 1 : ℕ) : ℝ) ≤ d.toReal := by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hne (hd m)
  have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ m)
  exact (not_le_of_gt hm) (hmle.trans hle)

/-- Corollary D.4, Hausdorff dimension in the ambient Hausdorff metric. -/
theorem intervalHyperspace_dimH_eq_top :
    dimH (hyperspaceOver (Set.Icc (0 : ℝ) 1)) = ⊤ := by
  apply intervalHyperspace_top_of_succ_le
  intro n
  let r : ℝ := intervalHyperspaceSpacing n / 4
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (intervalHyperspaceSpacing_pos n) (by norm_num)
  calc
    ((n + 1 : ℕ) : ℝ≥0∞) =
        dimH (Metric.ball (fun _ : Fin (n + 1) => r) r) :=
      (Real.dimH_ball_pi_fin _ hr).symm
    _ ≤ dimH (intervalHyperspaceCoordinates n ''
        hyperspaceOver (Set.Icc (0 : ℝ) 1)) :=
      dimH_mono (intervalHyperspaceCoordinates_contains_ball n)
    _ ≤ _ := (intervalHyperspaceCoordinates_lipschitz n).dimH_image_le _

/-- Corollary D.4, packing dimension in the specified-radius convention. -/
theorem intervalHyperspace_metricPackingDimension_eq_top :
    metricPackingDimension (hyperspaceOver (Set.Icc (0 : ℝ) 1)) = ⊤ := by
  apply intervalHyperspace_top_of_succ_le
  intro n
  let r : ℝ := intervalHyperspaceSpacing n / 4
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (intervalHyperspaceSpacing_pos n) (by norm_num)
  let E := hyperspaceOver (Set.Icc (0 : ℝ) 1)
  calc
    ((n + 1 : ℕ) : ℝ≥0∞) =
        dimH (Metric.ball (fun _ : Fin (n + 1) => r) r) :=
      (Real.dimH_ball_pi_fin _ hr).symm
    _ ≤ dimH (intervalHyperspaceCoordinates n '' E) :=
      dimH_mono (intervalHyperspaceCoordinates_contains_ball n)
    _ ≤ metricPackingDimension (intervalHyperspaceCoordinates n '' E) :=
      intervalHyperspace_dimH_le_packing _
    _ ≤ metricPackingDimension E :=
      metricPackingDimension_image_le_of_lipschitz
        (intervalHyperspaceCoordinates_lipschitz n) E

/-- Both ordinary dimensions of the nonempty compact subsets of the unit
interval are infinite. -/
theorem intervalHyperspace_corollaryD4 :
    dimH (hyperspaceOver (Set.Icc (0 : ℝ) 1)) = ⊤ ∧
      metricPackingDimension (hyperspaceOver (Set.Icc (0 : ℝ) 1)) = ⊤ :=
  ⟨intervalHyperspace_dimH_eq_top,
    intervalHyperspace_metricPackingDimension_eq_top⟩

end Kolmogorov.PointToSet
