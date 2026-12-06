/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.CantorSlice
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section

open Classical MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace Kolmogorov.PointToSet

private theorem hausdorffMeasure_hamelCantorSet_le_one
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    MeasureTheory.Measure.hausdorffMeasure s (hamelCantorSet s) ≤ 1 := by
  classical
  let N : ℕ → ℕ := fun n =>
    Classical.choose (hamelCantorSet_level_cover hs0 hs1 n)
  let U : (n : ℕ) → Fin (N n) → Set ℝ := fun n =>
    Classical.choose
      ((Classical.choose_spec (hamelCantorSet_level_cover hs0 hs1 n)).2)
  have hN (n : ℕ) : N n ≤ 2 ^ ⌊s * (n : ℝ)⌋₊ :=
    (Classical.choose_spec (hamelCantorSet_level_cover hs0 hs1 n)).1
  have hU (n : ℕ) :
      (∀ j, ∃ a : ℝ, U n j = Set.Icc a (a + (2 : ℝ)⁻¹ ^ n)) ∧
      (hamelCantorSet s ⊆ ⋃ j, U n j) ∧
      (∀ j, Metric.ediam (U n j) ≤ (2 : ℝ≥0∞)⁻¹ ^ n) :=
    Classical.choose_spec
      ((Classical.choose_spec (hamelCantorSet_level_cover hs0 hs1 n)).2)
  have hcount (n : ℕ) :
      (N n : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ n) ^ s := by
    have hfloor :
        (⌊s * (n : ℝ)⌋₊ : ℝ) ≤ s * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hs0 (Nat.cast_nonneg n))
    calc
      (N n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ ⌊s * (n : ℝ)⌋₊ := by
        exact_mod_cast (hN n)
      _ = (2 : ℝ≥0∞) ^ (⌊s * (n : ℝ)⌋₊ : ℝ) :=
        (ENNReal.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ≥0∞) ^ (s * (n : ℝ)) :=
        ENNReal.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) hfloor
      _ = ((2 : ℝ≥0∞) ^ n) ^ s := by
        rw [mul_comm s (n : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast]
  have hsum (n : ℕ) :
      (∑ j : Fin (N n), Metric.ediam (U n j) ^ s) ≤
        (1 : ℝ≥0∞) := by
    have hterm (j : Fin (N n)) :
        Metric.ediam (U n j) ^ s ≤
          (((2 : ℝ≥0∞) ^ n) ^ s)⁻¹ := by
      calc
        _ ≤ (((2 : ℝ≥0∞)⁻¹) ^ n) ^ s :=
          ENNReal.rpow_le_rpow ((hU n).2.2 j) hs0
        _ = (((2 : ℝ≥0∞) ^ n) ^ s)⁻¹ := by
          calc
            (((2 : ℝ≥0∞)⁻¹) ^ n) ^ s =
                (((2 : ℝ≥0∞) ^ n)⁻¹) ^ s :=
              congrArg (fun x : ℝ≥0∞ => x ^ s)
                (ENNReal.inv_pow (a := (2 : ℝ≥0∞)) (n := n)).symm
            _ = (((2 : ℝ≥0∞) ^ n) ^ s)⁻¹ :=
              ENNReal.inv_rpow ((2 : ℝ≥0∞) ^ n) s
    have hbase_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ n := by
      positivity
    have hbase_fin : (2 : ℝ≥0∞) ^ n ≠ ⊤ :=
      ENNReal.pow_ne_top (by norm_num)
    have hpos : (((2 : ℝ≥0∞) ^ n) ^ s) ≠ 0 :=
      (ENNReal.rpow_pos hbase_pos hbase_fin).ne'
    have hfin : (((2 : ℝ≥0∞) ^ n) ^ s) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hs0 hbase_fin
    calc
      (∑ j : Fin (N n), Metric.ediam (U n j) ^ s) ≤
          ∑ _j : Fin (N n), ((((2 : ℝ≥0∞) ^ n) ^ s)⁻¹) :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ = (N n : ℝ≥0∞) * ((((2 : ℝ≥0∞) ^ n) ^ s)⁻¹) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ ≤ (((2 : ℝ≥0∞) ^ n) ^ s) *
          ((((2 : ℝ≥0∞) ^ n) ^ s)⁻¹) :=
        mul_le_mul_of_nonneg_right (hcount n) (by positivity)
      _ = 1 := ENNReal.mul_inv_cancel hpos hfin
  have hhaus :
      MeasureTheory.Measure.hausdorffMeasure s (hamelCantorSet s) ≤
        liminf (fun n : ℕ =>
          ∑ j : Fin (N n), Metric.ediam (U n j) ^ s) atTop := by
    exact MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
      (ι := fun n : ℕ => Fin (N n)) (l := atTop)
      s (hamelCantorSet s)
      (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      U
      (Filter.Eventually.of_forall (fun n j => (hU n).2.2 j))
      (Filter.Eventually.of_forall (fun n => (hU n).2.1))
  have hlim :
      liminf (fun n : ℕ =>
        ∑ j : Fin (N n), Metric.ediam (U n j) ^ s) atTop ≤
        (1 : ℝ≥0∞) := by
    apply Filter.liminf_le_of_le (by isBoundedDefault)
    intro a ha
    obtain ⟨n, hn⟩ := ha.exists
    exact hn.trans (hsum n)
  exact hhaus.trans hlim

/-- The free-digit set of the construction has Hausdorff dimension equal to
the density of its retained binary positions. This is the dimension of the
set `hamelCantorSet s` itself; Lutz–Qi–Yu (2024) use a different parameter
family `C_s` (interval-removal ratios), and the connection to their Theorem 1
goes through a spanning carrier formed from the zero-dimensional alternating binary images and the free-digit set. -/
theorem dimH_hamelCantorSet {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dimH (hamelCantorSet s) = ENNReal.ofReal s := by
  apply le_antisymm
  · have hfinite :
        MeasureTheory.Measure.hausdorffMeasure (⟨s, hs0⟩ : NNReal)
          (hamelCantorSet s) < ⊤ :=
      (hausdorffMeasure_hamelCantorSet_le_one hs0 hs1).trans_lt
        ENNReal.one_lt_top
    have hupper := dimH_le_of_hausdorffMeasure_ne_top
      (d := (⟨s, hs0⟩ : NNReal)) (s := hamelCantorSet s)
      (by
        change MeasureTheory.Measure.hausdorffMeasure (⟨s, hs0⟩ : NNReal)
          (hamelCantorSet s) ≠ ⊤
        exact hfinite.ne)
    convert hupper using 2
    exact ENNReal.ofReal_eq_coe_nnreal hs0
  · exact le_dimH_hamelCantorSet hs0 hs1

end Kolmogorov.PointToSet
