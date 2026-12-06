/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerPackingCoverBound
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingPointDimension

/-!
# Packing dimension is bounded by the upper local dimensions

A static fivefold enlargement changes a dyadic scale by at most three
indices. Strict exponent slack absorbs the resulting constant factor.
-/

namespace Kolmogorov.PointToSet

open Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

private theorem cutler_pressureRate_le_of_le_rpow {q : ℕ → ℝ≥0∞} (t : ℝ≥0)
    {n : ℕ} (hn : 0 < n) (hq : q n ≤ (2 : ℝ≥0∞) ^ ((t : ℝ) * n)) :
    (pressureRate q n).toENNReal ≤ (t : ℝ≥0∞) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : ENNReal.log (2 : ℝ≥0∞) = ((Real.log 2 : ℝ) : EReal) := by
    simpa using ENNReal.log_ofReal_of_pos (x := 2) (by norm_num)
  have hlog : ENNReal.log (q n) ≤ ((((t : ℝ) * n) * Real.log 2 : ℝ) : EReal) := by
    calc
      _ ≤ ENNReal.log ((2 : ℝ≥0∞) ^ ((t : ℝ) * n)) := ENNReal.log_monotone hq
      _ = _ := by
        rw [ENNReal.log_rpow, h2]
        norm_cast
  have hrate : pressureRate q n ≤ ((t : ℝ) : EReal) := by
    have hnn : (0 : EReal) ≤ (((Real.log 2)⁻¹ * (n : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hlog hnn
    simp only [pressureRate, ite_eq_right hn.ne', pressureLog, mul_assoc, ← EReal.coe_mul]
    refine hmul.trans (le_of_eq ?_)
    rw [← EReal.coe_mul]
    congr 1
    field_simp
  simpa [ENNReal.ofReal_coe_nnreal] using EReal.toENNReal_le_toENNReal hrate

private theorem cutler_inv_rpow_dyadicRadius (n : ℕ) (s : ℝ≥0) :
    ((ENNReal.ofReal (dyadicRadius n)) ^ (s : ℝ))⁻¹ =
      (2 : ℝ≥0∞) ^ ((s : ℝ) * n) := by
  rw [dyadicRadius, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  have h₂ : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h₂, ← ENNReal.inv_rpow, ENNReal.inv_pow, inv_inv,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]

private theorem cutler_five_mul_dyadicRadius_add (n : ℕ) :
    5 * dyadicRadius (n + 3) ≤ dyadicRadius n := by
  rw [dyadicRadius, dyadicRadius, pow_add]
  have h : (5 : ℝ) * (2 : ℝ)⁻¹ ^ 3 ≤ 1 := by norm_num
  calc
    (5 : ℝ) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ 3) =
        (2 : ℝ)⁻¹ ^ n * (5 * (2 : ℝ)⁻¹ ^ 3) := by ring
    _ ≤ (2 : ℝ)⁻¹ ^ n * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_one _

private theorem cutler_upperBoxDimension_le_of_covering_bound {X : Type*}
    [MetricSpace X] (F : Set X) (N : ℕ) (s t : ℝ≥0) (hst : s < t)
    (h : ∀ (r : ℝ), 0 < r → r < (1 / 2 : ℝ) ^ N →
      (externalCoveringNumber (5 * r).toNNReal F : ℝ≥0∞) ≤
        ((ENNReal.ofReal r) ^ (s : ℝ))⁻¹) :
    upperBoxDimension F ≤ (t : ℝ≥0∞) := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  apply limsup_le_of_le (by isBoundedDefault)
  have hpos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hst)
  obtain ⟨M, hM⟩ := exists_nat_gt ((3 * (s : ℝ)) / ((t : ℝ) - (s : ℝ)))
  refine eventually_atTop.mpr ⟨max (N + 1) M, fun n hn => ?_⟩
  have hN : N + 1 ≤ n := (le_max_left _ _).trans hn
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn₀ : 0 < n := by omega
  have hsmall : dyadicRadius (n + 3) < (1 / 2 : ℝ) ^ N := by
    rw [dyadicRadius, one_div]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpow : (s : ℝ) * ((n + 3 : ℕ) : ℝ) ≤ (t : ℝ) * n := by
    have hmul := (div_lt_iff₀ hpos).mp (hM.trans_le hMn)
    push_cast
    linarith
  apply cutler_pressureRate_le_of_le_rpow t hn₀
  calc
    (externalCoveringNumber (dyadicRadius n).toNNReal F : ℝ≥0∞) ≤
        (externalCoveringNumber (5 * dyadicRadius (n + 3)).toNNReal F : ℝ≥0∞) :=
      ENat.toENNReal_le.mpr
        (externalCoveringNumber_anti (Real.toNNReal_mono (cutler_five_mul_dyadicRadius_add n)))
    _ ≤ ((ENNReal.ofReal (dyadicRadius (n + 3))) ^ (s : ℝ))⁻¹ :=
      h _ (dyadicRadius_pos _) hsmall
    _ = (2 : ℝ≥0∞) ^ ((s : ℝ) * ((n + 3 : ℕ) : ℝ)) :=
      cutler_inv_rpow_dyadicRadius _ _
    _ ≤ (2 : ℝ≥0∞) ^ ((t : ℝ) * n) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hpow

/-- Packing dimension is at most the supremum of upper local dimensions
for any ambient Borel probability. Neither measurability of the set nor
a support condition on the measure is needed for this direction. -/
theorem metricPackingDimension_le_iSup_cutlerUpperLocalDimension {X : Type*}
    [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) :
    metricPackingDimension E ≤ ⨆ x : E, cutlerUpperLocalDimension μ x := by
  by_contra! h
  obtain ⟨t, h₁, h₂⟩ := exists_between h
  obtain ⟨s, hs₁, hs₂⟩ := exists_between h₁
  have ht : t ≠ ⊤ := ne_top_of_lt h₂
  have hs : s ≠ ⊤ := ne_top_of_lt hs₂
  lift t to ℝ≥0 using ht
  lift s to ℝ≥0 using hs
  obtain ⟨F, _, hcover, hb⟩ := exists_cutlerPacking_covering_strata μ E s
    (fun x hx => (le_iSup (fun y : E => cutlerUpperLocalDimension μ y) ⟨x, hx⟩).trans_lt hs₁)
  have hdim : metricPackingDimension E ≤ (t : ℝ≥0∞) := by
    rw [packingEqModifiedUpperBox E, modifiedUpperBoxDimension]
    exact iInf_le_of_le F (iInf_le_of_le hcover (iSup_le fun N =>
      cutler_upperBoxDimension_le_of_covering_bound (F N) N s t (by exact_mod_cast hs₂) (hb N)))
  exact (not_lt_of_ge hdim) h₂

/-- The lower packing inequality in Cutler weak duality. The probability
has full mass on the closure, and the supremum is over the original set. -/
theorem metricPackingDimension_le_iInf_iSup_cutlerUpperLocalDimension {X : Type*}
    [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (E : Set X) :
    metricPackingDimension E ≤
      ⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
        ⨆ x : E, cutlerUpperLocalDimension μ.1 x := by
  apply le_iInf
  intro μ
  let : IsProbabilityMeasure μ.1 := μ.property.1
  exact metricPackingDimension_le_iSup_cutlerUpperLocalDimension μ.1 E

end Kolmogorov.PointToSet
