/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.DyadicScaleLoss
import EffectiveDimension.OuterMeasure.LocalOptimalityRat

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem ofReal_nat_pow_inv (s : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ))) = ((2 : ℝ≥0∞)⁻¹)^s := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The scale factor of the dyadic cube domination of the prefix complexity
outer measure, a constant power of `2` times the complexity weight of the
scale, is subexponential: the prefix complexity of the scale is `O(log r)`.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Theorem 4.5. -/
theorem prefixComplexity_weight_subexponential (U : Map)
    (hU : IsOptimalPrefixConditional U) (c : ℕ) :
    IsSubexponentialFactor
      (fun r => ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))) := by
  intro k hk
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hevent : ∀ᶠ r : ℕ in atTop,
      (((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ)) / (r : ℝ) < (1 : ℝ) / (k : ℝ) :=
    (dyadicScaleLoss_prefix_tendsto_zero U hU c).eventually
      (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < (1 : ℝ) / (k : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨max N 1, fun r hr => ?_⟩
  have hNr : N ≤ r := (le_max_left N 1).trans hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show (0 : ℕ) < r by omega)
  let K : ℕ := (KPPlain U (natBits r)).toNat
  have hsmall : ((K : ℝ) + (c : ℝ)) / (r : ℝ) < (1 : ℝ) / (k : ℝ) := hN r hNr
  have hprod : ((K : ℝ) + (c : ℝ)) * (k : ℝ) < (r : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hrpos hkreal).mp hsmall
  have hmul : (K + c) * k ≤ r := by
    exact_mod_cast (le_of_lt hprod)
  have hmulR : ((K : ℝ) + (c : ℝ)) * (k : ℝ) ≤ (r : ℝ) := by
    have hcast : ((K + c : ℕ) : ℝ) * (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmul
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hcast
  have hexp : (K : ℝ) + (c : ℝ) ≤ (r : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkreal]
    exact hmulR
  have hneg : -((r : ℝ) / (k : ℝ)) ≤ -((K : ℝ) + (c : ℝ)) := by linarith
  have hpow : (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) ≤ (2 : ℝ) ^ (-((K : ℝ) + (c : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hneg
  have hK : (K : ENat) = KPPlain U (natBits r) :=
    ENat.natCast_toNat (KPPlain_ne_top_of_optimal U hU (natBits r))
  have hweight : complexityWeight (KPPlain U (natBits r)) = ((2 : ℝ≥0∞)⁻¹)^K := by
    rw [← hK, complexityWeight_coe]
  calc
    ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((K : ℝ) + (c : ℝ)))) :=
      ENNReal.ofReal_le_ofReal hpow
    _ = ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r)) := by
      rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (by positivity), ofReal_nat_pow_inv, ofReal_nat_pow_inv, hweight,
        mul_comm]

end Kolmogorov.PointToSet
