/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalOptimalitySingletonMass
import EffectiveDimension.OuterMeasure.PrefixComplexitySubexponential
import Mathlib.Basic.ENNReal.Inv

/-!
# Local optimality of the prefix complexity outer measure

Lutz–Lutz, Algorithmically Optimal Outer Measures, Theorem 4.5.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- Multiplication by a positive constant preserves a subexponential factor.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Theorem 4.5. -/
theorem subexponentialFactor_const_mul {b : ℕ → ℝ≥0∞}
    (hb : IsSubexponentialFactor b) {a : ℝ≥0∞} (ha : 0 < a) :
    IsSubexponentialFactor (fun r => a * b r) := by
  obtain ⟨c, hc⟩ := ENNReal.exists_inv_two_pow_lt (ne_of_gt ha)
  have hconst : IsSubexponentialFactor (fun _ : ℕ => a) := by
    intro k hk
    refine ⟨c * k, fun r hr => ?_⟩
    have hkreal : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast hk
    have hcr : (c : ℝ) * (k : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hr
    have hneg : -((r : ℝ) / (k : ℝ)) ≤ -(c : ℝ) :=
      neg_le_neg ((le_div_iff₀ hkreal).2 hcr)
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(c : ℝ))) :=
        ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 2) hneg)
      _ = ((2 : ℝ≥0∞)⁻¹)^c := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
        rw [ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ a := hc.le
  exact hconst.mul hb

/-- The prefix complexity outer measure is strongly finite, lower
semicomputable, and dominates every such outer measure on dyadic cubes.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Theorem 4.5. -/
theorem prefixComplexityOuterMeasure_locallyOptimal {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    IsLocallyOptimalRat (prefixComplexityOuterMeasure (n := n) U) := by
  refine ⟨prefixComplexityOuterMeasure_stronglyFinite
    n U hU.isPrefixDecompressor,
    prefixComplexityOuterMeasure_lowerSemicomputableRat U hU, ?_⟩
  intro ν hν hνlsc
  obtain ⟨a, ha, hsingle⟩ := hνlsc.singletonMass U hU hν
  obtain ⟨c, hcube⟩ :=
    prefixComplexityOuterMeasure_cubeDomination_of_singletons
      n U hU ν hν hsingle
  refine ⟨fun r =>
    a * (((2 : ℝ≥0∞)⁻¹)^c *
      complexityWeight (KPPlain U (natBits r))),
    subexponentialFactor_const_mul
      (prefixComplexity_weight_subexponential U hU c) ha, ?_⟩
  intro r m
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hcube r m

end Kolmogorov.PointToSet
