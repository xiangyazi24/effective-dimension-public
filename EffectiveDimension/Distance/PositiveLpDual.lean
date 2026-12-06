/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Kolmogorov.PointToSet
open Set MeasureTheory Filter
open scoped ENNReal Topology
theorem lintegral_rpow_le_of_normalized_dual
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : X → ℝ≥0∞) (hh : Measurable h) (K : ℝ≥0∞)
    (hTest : ∀ f : X → ℝ≥0∞, Measurable f → (∫⁻ x, f x ^ q ∂μ) ≤ 1 →
      (∫⁻ x, h x * f x ∂μ) ≤ K) :
    (∫⁻ x, h x ^ p ∂μ) ≤ K ^ p := by
  let a (n : ℕ) (x : X) := min (h x) (n : ℝ≥0∞)
  have ham (n : ℕ) : Measurable (a n) := hh.min measurable_const
  have hpow (n : ℕ) : Measurable (fun x => a n x ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (ham n)
  have hpoint (n : ℕ) : (∫⁻ x, a n x ^ p ∂μ) ≤ K ^ p := by
    let M := ∫⁻ x, a n x ^ p ∂μ
    have hMfin : M < ⊤ := by
      apply (lintegral_mono (g := fun _ => (n : ℝ≥0∞)^p) (fun _ =>
        ENNReal.rpow_le_rpow (min_le_right _ _) hpq.nonneg)).trans_lt
      rw [lintegral_const]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hpq.nonneg (by simp)) (measure_lt_top _ _)
    change M ≤ _
    by_cases hM0 : M = 0
    · simp [hM0]
    let A := (M ^ (1/q))⁻¹
    let f (x : X) := A * (a n x) ^ (p-1)
    have hf : Measurable f := measurable_const.mul
      (ENNReal.continuous_rpow_const.measurable.comp (ham n))
    have hnorm : (∫⁻ x, f x ^ q ∂μ) = 1 := by
      simp_rw [f, ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg, ← ENNReal.rpow_mul,
        hpq.sub_one_mul_conj]
      rw [lintegral_const_mul _ (hpow n)]
      change A^q * M = 1
      rw [show A^q = M⁻¹ by
        rw [show A = (M ^ (1/q))⁻¹ from rfl, ENNReal.inv_rpow, ← ENNReal.rpow_mul,
          one_div_mul_cancel hpq.symm.ne_zero, ENNReal.rpow_one]]
      exact ENNReal.inv_mul_cancel hM0 hMfin.ne
    have hT := hTest f hf hnorm.le
    have hcalc : (∫⁻ x, a n x * f x ∂μ) = M ^ (1/p) := by
      have hpt (x : X) : a n x * f x = A * (a n x)^p := by
        change a n x * (A * (a n x)^(p-1)) = _
        rw [← mul_left_comm A]
        by_cases hz : a n x = 0
        · simp [hz, ENNReal.zero_rpow_of_pos hpq.pos]
        · nth_rw 1 [← ENNReal.rpow_one (a n x)]
          rw [← ENNReal.rpow_add _ _ hz
            ((min_le_right _ (n : ℝ≥0∞)).trans_lt (by simp)).ne]
          congr 2
          ring
      simp_rw [hpt]
      rw [lintegral_const_mul _ (hpow n)]
      change (M ^ (1/q))⁻¹ * M = _
      calc
        _ = M ^ (-(1/q)) * M ^ (1 : ℝ) := by rw [ENNReal.rpow_neg, ENNReal.rpow_one]
        _ = M ^ (1/p) := by
          rw [← ENNReal.rpow_add _ _ hM0 hMfin.ne]
          congr 1
          linarith [hpq.one_div_add_one_div]
    have hle : M ^ (1/p) ≤ K := hcalc ▸
      (lintegral_mono (fun x => mul_le_mul' (min_le_left _ _) le_rfl)).trans hT
    have hh := ENNReal.rpow_le_rpow hle hpq.nonneg
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpq.ne_zero, ENNReal.rpow_one] at hh
  have hm : Monotone (fun n x => a n x ^ p) := fun i j hij x =>
    ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hij)) hpq.nonneg
  have hlim (x : X) : (⨆ n, a n x ^ p) = h x ^ p := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.rpow_le_rpow (min_le_left _ _) hpq.nonneg
    · have hnt : Tendsto (fun n : ℕ => (n : ℝ≥0∞)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_nat_nhds_top
      have hmin : Tendsto (fun n => a n x) atTop (𝓝 (h x)) := by
        simpa [a] using tendsto_const_nhds.min hnt
      exact le_of_tendsto' ((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hmin)
        (fun n => le_iSup (fun i => a i x ^ p) n)
  have heq : (∫⁻ x, h x ^ p ∂μ) = ⨆ n, ∫⁻ x, a n x ^ p ∂μ := by
    rw [← lintegral_iSup hpow hm]
    exact lintegral_congr fun x => (hlim x).symm
  rw [heq]
  exact iSup_le hpoint
end Kolmogorov.PointToSet
