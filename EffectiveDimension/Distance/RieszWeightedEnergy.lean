/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialFourierSlice
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Hölder for weighted pair energies, the inner duality step in Orponen. -/
namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Weighting a finite scalar measure by a normalized nonnegative dual
test function costs only the corresponding higher pair-energy exponent. -/
theorem scalarInversePowerPairIntegral_withDensity_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    {p q s : ℝ} (hpq : p.HolderConjugate q) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hn : (∫⁻ x, f x ^ q ∂ν) ≤ 1) :
    scalarInversePowerPairIntegral s (ν.withDensity f) ≤
      scalarInversePowerPairIntegral (s*p) ν ^ (1/p) := by
  let K : ℝ × ℝ → ℝ≥0∞ := fun z => (ENNReal.ofReal |z.1-z.2|) ^ (-s)
  let G : ℝ × ℝ → ℝ≥0∞ := fun z => f z.1 * f z.2
  have hK : Measurable K := ENNReal.continuous_rpow_const.measurable.comp
    (ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).abs.measurable)
  have hG : Measurable G := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  unfold scalarInversePowerPairIntegral
  rw [prod_withDensity hf hf, lintegral_withDensity_eq_lintegral_mul _ hG hK]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.prod ν) hpq hK.aemeasurable hG.aemeasurable
  change (∫⁻ z, (G*K) z ∂(ν.prod ν)) ≤ _
  rw [mul_comm G K]
  refine hh.trans ?_
  have hpm : (∫⁻ z, K z ^ p ∂(ν.prod ν)) =
      scalarInversePowerPairIntegral (s*p) ν := by
    simp [K, scalarInversePowerPairIntegral, ← ENNReal.rpow_mul, neg_mul]
  have hqm : (∫⁻ z, G z ^ q ∂(ν.prod ν)) ≤ 1 := by
    let g : ℝ → ℝ≥0∞ := fun x => f x ^ q
    have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp hf
    have heq : (∫⁻ z, G z ^ q ∂(ν.prod ν)) =
        (∫⁻ x, g x ∂ν) * (∫⁻ x, g x ∂ν) := by
      simp_rw [G, ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg]
      exact lintegral_prod_mul hg.aemeasurable hg.aemeasurable
    rw [heq]
    exact (mul_le_mul' hn hn).trans_eq (by simp)
  rw [hpm]
  simpa only [mul_one, scalarInversePowerPairIntegral] using mul_le_mul' (le_refl ((scalarInversePowerPairIntegral (s*p) ν) ^ (1/p)))
    (ENNReal.rpow_le_one hqm (one_div_nonneg.mpr hpq.symm.nonneg))

end Kolmogorov.PointToSet

