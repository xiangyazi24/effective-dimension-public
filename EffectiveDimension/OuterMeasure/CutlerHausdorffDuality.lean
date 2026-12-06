/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerExponentThresholds
import EffectiveDimension.OuterMeasure.CutlerAtomicProbability

/-!
# The Hausdorff formula for Cutler weak duality

Countably many small-diameter covers supply a single closure-supported
probability measure, even when the tested set itself is not measurable.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

private theorem cutler_tsum_half_succ :
    (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem cutler_centered_cover {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} (hE : E.Nonempty) {s : ℝ} (hs : 0 < s)
    (hzero : μH[s] E = 0) {b : ℝ≥0∞} (hb : 0 < b) (hbfin : b ≠ ⊤) :
    ∃ x : ℕ → X, ∃ r : ℕ → ℝ, (∀ j, x j ∈ E) ∧ (∀ j, 0 < r j) ∧
      E ⊆ (⋃ j, ball (x j) (r j)) ∧
      (∑' j, (ENNReal.ofReal (r j)) ^ s) ≤ b + b := by
  classical
  obtain ⟨t, hcover, _, hcost⟩ := exists_cutler_diameter_cover E hs hzero
    (show (0 : ℝ≥0∞) < 1 by simp) hb
  obtain ⟨x₀, hx₀⟩ := hE
  let x (j : ℕ) : X := if h : (t j ∩ E).Nonempty then h.some else x₀
  let u (j : ℕ) : ℝ≥0∞ := ediam (t j) ^ s + b * (2⁻¹ : ℝ≥0∞) ^ (j + 1)
  have hsum : (∑' j, u j) ≤ b + b := by
    simp only [u, ENNReal.tsum_add, ENNReal.tsum_mul_left, cutler_tsum_half_succ, mul_one]
    exact add_le_add_left hcost.le b
  have huFin (j : ℕ) : u j ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbfin, hbfin⟩)
      ((ENNReal.le_tsum j).trans hsum)
  have huPos (j : ℕ) : 0 < u j := by
    have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
    exact (ENNReal.mul_pos hb.ne' (pow_ne_zero _ hhalf.ne')).trans_le le_add_self
  let R (j : ℕ) : ℝ≥0∞ := u j ^ s⁻¹
  have hRFin (j : ℕ) : R j ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hs.le) (huFin j)).ne
  have hRPos (j : ℕ) : 0 < R j := ENNReal.rpow_pos (huPos j) (huFin j)
  let r (j : ℕ) : ℝ := (R j).toReal
  have hr (j : ℕ) : ENNReal.ofReal (r j) = R j := ENNReal.ofReal_toReal (hRFin j)
  have hrPow (j : ℕ) : (ENNReal.ofReal (r j)) ^ s = u j := by
    rw [hr]
    change (u j ^ s⁻¹) ^ s = u j
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]
  refine ⟨x, r, ?_, fun j => ENNReal.toReal_pos (hRPos j).ne' (hRFin j), ?_, ?_⟩
  · intro j
    by_cases hj : (t j ∩ E).Nonempty
    · simpa only [x, dite_eq_left hj] using (Set.Nonempty.some_mem hj).2
    · simpa only [x, dite_eq_right hj] using hx₀
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hy)
    have hh : (t j ∩ E).Nonempty := ⟨y, hj, hy⟩
    have hxj : x j ∈ t j := by
      simpa only [x, dite_eq_left hh] using (Set.Nonempty.some_mem hh).1
    have hD : ediam (t j) ^ s < u j := by
      have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
      have hpos : 0 < b * (2⁻¹ : ℝ≥0∞) ^ (j + 1) :=
        ENNReal.mul_pos hb.ne' (pow_ne_zero _ hhalf.ne')
      have hfin : ediam (t j) ^ s ≠ ⊤ :=
        ne_top_of_le_ne_top (huFin j) le_self_add
      exact ENNReal.lt_add_right hfin hpos.ne'
    have hd : edist y (x j) < ENNReal.ofReal (r j) := by
      apply (edist_le_ediam_of_mem hj hxj).trans_lt
      exact (ENNReal.rpow_lt_rpow_iff hs).mp (by rwa [hrPow])
    exact Set.mem_iUnion.mpr ⟨j, Metric.mem_ball.mpr ((edist_lt_ofReal).mp hd)⟩
  · simpa only [hrPow] using hsum

/-- At any strictly larger finite power than the Hausdorff dimension, there is
one ambient Borel probability with full mass on the closure and with all
lower local dimensions on the original nonempty set bounded by that power. -/
theorem exists_cutlerProbability_lowerLocalDimension_le {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} (hE : E.Nonempty) {s : ℝ≥0} (hs : dimH E < (s : ℝ≥0∞)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ (closure E) = 1 ∧
      ∀ x ∈ E, cutlerLowerLocalDimension μ x ≤ s := by
  have hs₀ : 0 < (s : ℝ) := by
    have hh : (0 : ℝ≥0∞) < s := bot_le.trans_lt hs
    exact_mod_cast hh
  have hzero := hausdorffMeasure_of_dimH_lt hs
  let b (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (k + 2)
  have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
  have hb (k : ℕ) : 0 < b k := pos_iff_ne_zero.mpr (pow_ne_zero _ hhalf.ne')
  have hbFin (k : ℕ) : b k ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  choose x r hx hr hcover hsum using fun k =>
    cutler_centered_cover hE hs₀ hzero (hb k) (hbFin k)
  let c (p : ℕ × ℕ) : X := x p.1 p.2
  let w (p : ℕ × ℕ) : ℝ≥0∞ := (ENNReal.ofReal (r p.1 p.2)) ^ (s : ℝ)
  let W : ℝ≥0∞ := ∑' p, w p
  have hw (p : ℕ × ℕ) : 0 < w p :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (hr _ _)) s.coe_nonneg
  have hW₀ : W ≠ 0 := ((hw (0, 0)).trans_le (ENNReal.le_tsum (0, 0))).ne'
  have hbSum (k : ℕ) : b k + b k = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    dsimp only [b]
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, ← mul_add]
    have htwo : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      rw [← mul_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    rw [htwo, mul_one]
  have hW₁ : W ≤ 1 := by
    change (∑' p, w p) ≤ 1
    rw [ENNReal.tsum_prod', ← cutler_tsum_half_succ]
    apply ENNReal.tsum_le_tsum
    intro k
    exact (hsum k).trans_eq (hbSum k)
  have hWfin : W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hW₁
  let μ := weightedDiracProbability c w
  have hμ : IsProbabilityMeasure μ := weightedDiracProbability_isProbability c w hW₀ hWfin
  let : IsProbabilityMeasure μ := hμ
  refine ⟨μ, hμ, weightedDiracProbability_apply_eq_one_of_mem c w hW₀ hWfin
    isClosed_closure.measurableSet (fun p => subset_closure (hx _ _)), ?_⟩
  intro y hy
  apply cutlerLowerLocalDimension_le_of_frequently_rpow_le_mass μ y
  rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
  intro δ hδ
  have hpow : 0 < (ENNReal.ofReal δ) ^ (s : ℝ) :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hδ) s.coe_nonneg
  have ht : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hpow).exists
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover k hy)
  have hwlt : w (k, j) < (ENNReal.ofReal δ) ^ (s : ℝ) :=
    (((ENNReal.le_tsum j).trans (hsum k)).trans_eq (hbSum k)).trans_lt hk
  have hrl : r k j < δ := by
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
    exact (ENNReal.rpow_lt_rpow_iff hs₀).mp hwlt
  have hInv : 1 ≤ W⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hW₁
  refine ⟨r k j, ⟨hr k j, hrl⟩, ?_⟩
  have hwi : w (k, j) ≤ W⁻¹ * w (k, j) := by
    simpa only [one_mul] using mul_le_mul_left hInv (w (k, j))
  exact hwi.trans (weightedDiracProbability_ball_le c w (k, j) hj)

/-- The Hausdorff half of Cutler's weak duality for a nonempty set.
Probability measures live on the ambient Borel space, give mass one to the
closure, and are tested only at points of the original set. -/
theorem cutler_hausdorff_weakDuality {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (hE : E.Nonempty) :
    dimH E = ⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
      ⨆ x : E, cutlerLowerLocalDimension μ.1 x := by
  apply le_antisymm (dimH_le_iInf_iSup_cutlerLowerLocalDimension E)
  by_contra! h
  obtain ⟨s, hs, hlt⟩ := exists_between h
  lift s to ℝ≥0 using ne_top_of_lt hlt
  obtain ⟨μ, hμ, hclosure, hdim⟩ := exists_cutlerProbability_lowerLocalDimension_le hE hs
  exact not_le_of_gt hlt (iInf_le_of_le ⟨μ, hμ, hclosure⟩ (iSup_le fun x => hdim x x.2))

end Kolmogorov.PointToSet
