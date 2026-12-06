/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.PrefixComplexityLocalOptimality
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sublinear exponent losses for dyadic cube domination

The explicit exponent convention in Lutz–Lutz, *Algorithmically Optimal
Outer Measures*, Definition 4.4 and Theorem 4.5.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal Topology

/-- An exponent is an `o(r)` loss when its ratio to the precision tends
to zero. Lutz–Lutz, Definition 4.4 and Theorem 4.5. -/
def IsSubexponentialLoss (a : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun r : ℕ => a r / (r : ℝ)) Filter.atTop (𝓝 (0 : ℝ))

/-- Cube domination by one explicitly chosen sublinear exponent, uniform
over all scales and cubes. Lutz–Lutz, Definition 4.4. -/
def CubeDominatesByLoss {n : ℕ}
    (μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ a : ℕ → ℝ, IsSubexponentialLoss a ∧
    ∀ r : ℕ, ∀ m : Fin n → ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (-(a r))) * ν (dyadicCube r m) ≤
        μ (dyadicCube r m)

/-- An explicit sublinear exponent satisfies the eventual lower bound
used by the one-sided factor class. Lutz–Lutz, Definition 4.4. -/
theorem isSubexponentialFactor_of_loss {a : ℕ → ℝ}
    (ha : IsSubexponentialLoss a) :
    IsSubexponentialFactor
      (fun r => ENNReal.ofReal ((2 : ℝ) ^ (-(a r)))) := by
  change Tendsto (fun r : ℕ => a r / (r : ℝ)) atTop (𝓝 (0 : ℝ)) at ha
  intro k hk
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hevent : ∀ᶠ r : ℕ in atTop,
      a r / (r : ℝ) < (1 : ℝ) / (k : ℝ) :=
    ha.eventually (isOpen_Iio.mem_nhds
      (by positivity : (0 : ℝ) < (1 : ℝ) / (k : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨max N 1, fun r hr => ?_⟩
  have hNr : N ≤ r := (le_max_left N 1).trans hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have hprod : a r * (k : ℝ) < (r : ℝ) := by
    simpa only [one_mul] using
      (div_lt_div_iff₀ hrpos hkreal).mp (hN r hNr)
  have hexp : a r ≤ (r : ℝ) / (k : ℝ) :=
    le_of_lt ((lt_div_iff₀ hkreal).mpr hprod)
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hexp))

/-- An explicit sublinear cube loss also witnesses the one-sided
notion of cube domination. Lutz–Lutz, Definition 4.4. -/
theorem cubeDominatesRat_of_loss {n : ℕ}
    {μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (h : CubeDominatesByLoss μ ν) : CubeDominatesRat μ ν := by
  obtain ⟨a, ha, hdom⟩ := h
  exact ⟨fun r => ENNReal.ofReal ((2 : ℝ) ^ (-(a r))),
    isSubexponentialFactor_of_loss ha, hdom⟩

/-- Adding a fixed real coding overhead preserves an `o(r)` exponent
loss. Lutz–Lutz, Definition 4.4 and Theorem 4.5. -/
theorem IsSubexponentialLoss.add_const {a : ℕ → ℝ}
    (ha : IsSubexponentialLoss a) (c : ℝ) :
    IsSubexponentialLoss (fun r => a r + c) := by
  change Tendsto (fun r : ℕ => a r / (r : ℝ)) atTop (𝓝 (0 : ℝ)) at ha
  change Tendsto (fun r : ℕ => (a r + c) / (r : ℝ)) atTop (𝓝 (0 : ℝ))
  have hc : Tendsto (fun r : ℕ => c / (r : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_inv_atTop_nhds_zero_nat.const_mul c
  simpa only [add_div, zero_add] using ha.add hc

private theorem ofReal_negative_nat_power (s : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ))) =
      ((2 : ℝ≥0∞)⁻¹) ^ s := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
  rw [ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private theorem prefixComplexityLoss_exponential
    (U : Map) (hU : IsOptimalPrefixConditional U) (r c d : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^
      (-((((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ)) + (d : ℝ)))) =
      ((2 : ℝ≥0∞)⁻¹) ^ d *
        (((2 : ℝ≥0∞)⁻¹) ^ c *
          complexityWeight (KPPlain U (natBits r))) := by
  let K : ℕ := (KPPlain U (natBits r)).toNat
  have hK : (K : ENat) = KPPlain U (natBits r) :=
    ENat.natCast_toNat (KPPlain_ne_top_of_optimal U hU (natBits r))
  change ENNReal.ofReal ((2 : ℝ) ^
    (-(((K : ℝ) + (c : ℝ)) + (d : ℝ)))) = _
  rw [← hK, complexityWeight_coe, neg_add, neg_add,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ofReal_negative_nat_power, ofReal_negative_nat_power,
    ofReal_negative_nat_power]
  ac_rfl

/-- The prefix-complexity outer measure dominates every strongly finite
rationally lower-semicomputable outer measure by one explicit `o(r)`
loss on all dyadic cubes. Lutz–Lutz, Theorem 4.5. -/
theorem prefixComplexityOuterMeasure_locallyOptimal_paperForm {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
      StronglyFiniteOuterMeasure ν →
      LowerSemicomputableOuterMeasureRat ν →
      ∃ a : ℕ → ℝ, IsSubexponentialLoss a ∧
        ∀ r : ℕ, ∀ m : Fin n → ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ (-(a r))) *
            ν (dyadicCube r m) ≤
              prefixComplexityOuterMeasure (n := n) U (dyadicCube r m) := by
  intro ν hstrong hlsc
  obtain ⟨α, hα, hsingle⟩ := hlsc.singletonMass U hU hstrong
  obtain ⟨c, hcube⟩ :=
    prefixComplexityOuterMeasure_cubeDomination_of_singletons
      n U hU ν hstrong hsingle
  obtain ⟨d, hd⟩ := ENNReal.exists_inv_two_pow_lt (ne_of_gt hα)
  have hscale : IsSubexponentialLoss
      (fun r => (((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ))) :=
    dyadicScaleLoss_prefix_tendsto_zero U hU c
  refine ⟨fun r => (((KPPlain U (natBits r)).toNat : ℝ) +
    (c : ℝ)) + (d : ℝ), hscale.add_const (d : ℝ), ?_⟩
  intro r m
  calc
    ENNReal.ofReal ((2 : ℝ) ^
      (-((((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ)) +
        (d : ℝ)))) * ν (dyadicCube r m) =
        ((2 : ℝ≥0∞)⁻¹) ^ d *
          ((((2 : ℝ≥0∞)⁻¹) ^ c *
            complexityWeight (KPPlain U (natBits r))) *
            ν (dyadicCube r m)) := by
              rw [prefixComplexityLoss_exponential U hU r c d]
              ac_rfl
    _ ≤ α * ((((2 : ℝ≥0∞)⁻¹) ^ c *
        complexityWeight (KPPlain U (natBits r))) *
        ν (dyadicCube r m)) :=
      mul_le_mul_of_nonneg_right hd.le (zero_le : (0 : ℝ≥0∞) ≤ _)
    _ = ((2 : ℝ≥0∞)⁻¹) ^ c *
          complexityWeight (KPPlain U (natBits r)) *
          α * ν (dyadicCube r m) := by ac_rfl
    _ ≤ prefixComplexityOuterMeasure (n := n) U (dyadicCube r m) :=
      hcube r m

end Kolmogorov.PointToSet
