/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Metric.MaskedCantorCoveringNumbers
import EffectiveDimension.Metric.DimHZeroOfCovers

/-! Sparse Hausdorff covers from retained binary coordinates. -/

namespace EffectiveDimension.CantorMetric

noncomputable section

open Kolmogorov Filter Set
open scoped ENNReal NNReal Topology

local instance maskedCantorSparseMetric : MetricSpace CantorSeq := PiNat.metricSpace

/-- If there are no retained coordinates between the two cutoffs, the count
at the later cutoff is bounded by the earlier cutoff. -/
theorem maskedRetainedCount_le_of_gap (F : Set ℕ) {a b : ℕ}
    (h : ∀ i, a ≤ i → i < b → i ∉ F) :
    maskedRetainedCount F b ≤ a := by
  let f : MaskedRetainedIndex F b → Fin a :=
    fun i => ⟨i.val, by
      by_contra! hi
      exact h i.val hi i.val.isLt i.property⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (Fin.ext (congrArg (fun x : Fin a => x.val) hij))
  simpa [maskedRetainedCount] using Nat.card_le_card_of_injective f hf

/-- Cylinder sets indexed by assignments to the retained bits give a cover
whose diameter bound does not incur the factor of two from generic balls. -/
theorem maskedCantor_sparseCover (F : Set ℕ) (n : ℕ) :
    ∃ U : Fin (2 ^ maskedRetainedCount F n) → Set CantorSeq,
      maskedCantor F ⊆ (⋃ i, U i) ∧
        ∀ i, Metric.ediam (U i) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  classical
  let : Fintype (MaskedRetainedIndex F n) := Fintype.ofFinite _
  have hc : Fintype.card (MaskedRetainedIndex F n → Bool) =
      2 ^ maskedRetainedCount F n := by
    simp [maskedRetainedCount, Nat.card_eq_fintype_card]
  let e := Fintype.equivFinOfCardEq hc
  let U : Fin (2 ^ maskedRetainedCount F n) → Set CantorSeq :=
    fun j => {x | x ∈ maskedCantor F ∧ ∀ i : MaskedRetainedIndex F n, x i.val = e.symm j i}
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    refine mem_iUnion.mpr ⟨e (fun i => x i.val), hx, ?_⟩
    intro i
    rw [e.symm_apply_apply]
  · intro j
    refine Metric.ediam_le_iff.mpr ?_
    intro x hx y hy
    have hp : cantorPrefix x n = cantorPrefix y n := by
      unfold cantorPrefix
      congr 1
      funext i
      by_cases hi : (i : ℕ) ∈ F
      · exact (hx.2 ⟨i, hi⟩).trans (hy.2 ⟨i, hi⟩).symm
      · rw [hx.1 _ hi, hy.1 _ hi]
    have hd := dist_le_dyadic_iff_prefix_eq.mpr hp
    rw [edist_dist]
    have he : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [← he, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal hd

/-- A vanishing retained-coordinate fraction along unbounded scales
implies Hausdorff dimension zero in the Cantor metric. -/
theorem maskedCantor_dimH_eq_zero (F : Set ℕ) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hsparse : Tendsto (fun k => (maskedRetainedCount F (m k) : ℝ) / (m k : ℝ)) atTop (𝓝 0)) :
    dimH (maskedCantor F) = 0 := by
  refine PointToSet.dimH_eq_zero_of_sparse_covers _ (fun k => 2 ^ maskedRetainedCount F (m k))
    m hm (fun k => maskedCantor_sparseCover F (m k)) ?_
  have hrecip : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) := by
    exact tendsto_one_div_atTop_nhds_zero_nat.comp hm
  have hb : Tendsto (fun k => ((maskedRetainedCount F (m k) : ℝ) + 1) / (m k : ℝ))
      atTop (𝓝 0) := by
    simpa [add_div] using hsparse.add hrecip
  refine squeeze_zero (fun k => div_nonneg (Real.logb_nonneg (by norm_num) ?_)
    (by positivity)) (fun k => ?_) hb
  · push_cast
    linarith [show (0 : ℝ) ≤ 2 ^ maskedRetainedCount F (m k) by positivity]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    let r := maskedRetainedCount F (m k)
    change Real.logb 2 ((2 : ℝ) ^ r + 1) ≤ (r : ℝ) + 1
    have hpow : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (r + 1)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        rw [pow_succ]
        linarith
      _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; simp

/-- Arbitrarily long erased blocks suffice when the left cutoff divided by
the right cutoff tends to zero. No disjointness assumption is needed. -/
theorem maskedCantor_dimH_eq_zero_of_gaps (F : Set ℕ) (a b : ℕ → ℕ)
    (hb : Tendsto b atTop atTop)
    (hsparse : Tendsto (fun k => (a k : ℝ) / (b k : ℝ)) atTop (𝓝 0))
    (hgap : ∀ k i, a k ≤ i → i < b k → i ∉ F) :
    dimH (maskedCantor F) = 0 := by
  apply maskedCantor_dimH_eq_zero F b hb
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_) hsparse
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast maskedRetainedCount_le_of_gap F (hgap k)) (by positivity)


end

end EffectiveDimension.CantorMetric
