/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.DyadicBallComplexity
import KolmogorovMathlib.Prefix.Properties.StableAliasesSUVTheorem
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The normalized losses in ball and cube domination -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- Shifting a sublinear loss by a constant precision and adding a
sublinear coding loss produces a sublinear loss. -/
theorem dyadicScaleLoss_shift_add {a e : ℕ → ℝ} (k : ℕ)
    (ha : Tendsto (fun r => a r / r) atTop (𝓝 0))
    (he : Tendsto (fun r => e r / r) atTop (𝓝 0)) :
    Tendsto (fun r => (a (r+k) + e r) / r) atTop (𝓝 0) := by
  have hshift : Tendsto (fun r : ℕ => a (r+k) / ((r+k : ℕ) : ℝ)) atTop (𝓝 0) :=
    ha.comp (tendsto_add_atTop_nat k)
  have hsmall : Tendsto (fun r : ℕ => (k : ℝ) / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero]
      using tendsto_inv_atTop_nhds_zero_nat.const_mul (k : ℝ)
  have hratio : Tendsto (fun r : ℕ => ((r+k : ℕ) : ℝ) / r) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.add hsmall
    apply (show Tendsto (fun r : ℕ => 1 + (k : ℝ) / r) atTop (𝓝 1) by simpa using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp [Nat.cast_add, add_div, hr']
  have hh := (hshift.mul hratio).add he
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) by simpa only [zero_mul, zero_add] using hh).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  have hpos : (0 : ℝ) < ((r+k : ℕ) : ℝ) := by exact_mod_cast (show 0 < r+k by omega)
  have hcancel : (a (r+k) / ((r+k : ℕ) : ℝ)) * (((r+k : ℕ) : ℝ) / r) = a (r+k) / r := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hpos.ne' (by exact_mod_cast hr.ne'))
      (by exact_mod_cast hr.ne')]
    ring
  rw [hcancel, add_div]

private theorem dyadicScaleLoss_log : Tendsto (fun r : ℕ => Real.log (r + 1) / r) atTop (𝓝 0) := by
  have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hshift : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using hlog.comp hshift

private theorem dyadicScaleLoss_bits_le_log (r : ℕ) (hr : 0 < r) :
    ((Nat.bits r).length : ℝ) ≤ Real.log (r + 1) / Real.log 2 + 1 := by
  have hpow : 2 ^ (Nat.size r - 1) ≤ r :=
    Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr hr) zero_lt_one)
  have hpow' : (2 : ℝ) ^ (Nat.size r - 1) ≤ r := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpow'
  rw [Real.log_pow, Nat.cast_sub (Nat.size_pos.mpr hr), Nat.cast_one] at hlog
  have hsize : (Nat.size r : ℝ) - 1 ≤ Real.log r / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  have hmono : Real.log (r : ℝ) ≤ Real.log (r + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hr) (by linarith)
  have hql := div_le_div_of_nonneg_right hmono (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [Nat.size_eq_bits_len]
  linarith

/-- The scale's prefix complexity and a constant overhead are negligible
after division by the scale. Optimality ensures finite prefix complexity. -/
theorem dyadicScaleLoss_prefix_tendsto_zero (U : Map) (hU : IsOptimalPrefixConditional U)
    (c : ℕ) :
    Tendsto (fun r : ℕ => (((KPPlain U (natBits r)).toNat : ℝ) + c) / r) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := KPPlain_le_two_mul_length U hU
  have hlim : Tendsto (fun r : ℕ =>
      ((2 / Real.log 2) * Real.log (r+1) + (2 + d + c)) / r) atTop (𝓝 0) := by
    have h1 := dyadicScaleLoss_log.const_mul (2 / Real.log 2)
    have h2 := tendsto_inv_atTop_nhds_zero_nat.const_mul ((2 : ℝ) + d + c)
    convert h1.add h2 using 1
    · ext r
      simp only [div_eq_mul_inv]
      ring
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun r => div_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have hk := hd (natBits r)
    rw [← ENat.natCast_toNat (KPPlain_ne_top_of_optimal U hU (natBits r))] at hk
    have hk' : ((KPPlain U (natBits r)).toNat : ℝ) ≤ 2 * ((Nat.bits r).length : ℝ) + d := by
      exact_mod_cast (show (KPPlain U (natBits r)).toNat ≤ 2 * (Nat.bits r).length + d by
        exact_mod_cast hk)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
    have hl := dyadicScaleLoss_bits_le_log r hr
    rw [show (2 / Real.log 2) * Real.log (r+1) = 2 * (Real.log (r+1) / Real.log 2) by ring]
    linarith only [hk', hl]

private theorem dyadicScaleLoss_ofReal_nat (s : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ))) = ((2 : ℝ≥0∞)⁻¹)^s := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private theorem dyadicScaleLoss_ofReal_add_prefix (U : Map)
    (hU : IsOptimalPrefixConditional U) (a : ℝ) (r c : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(a + (((KPPlain U (natBits r)).toNat : ℝ) + c)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-a)) *
        (((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))) := by
  let K := (KPPlain U (natBits r)).toNat
  have hK : (K : ENat) = KPPlain U (natBits r) :=
    ENat.natCast_toNat (KPPlain_ne_top_of_optimal U hU (natBits r))
  change ENNReal.ofReal ((2 : ℝ) ^ (-(a + ((K : ℝ) + c)))) = _
  rw [← hK, complexityWeight_coe, neg_add, neg_add, Real.rpow_add (by norm_num),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(K : ℝ)), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), dyadicScaleLoss_ofReal_nat, dyadicScaleLoss_ofReal_nat]
  rw [mul_comm (((2 : ℝ≥0∞)⁻¹)^K)]

/-- Lutz–Lutz Lemma 4.8 with an explicit sublinear logarithmic loss:
an outer measure dominates the complexity outer measure on dyadic balls
exactly when it does on half-open dyadic cubes. -/
theorem prefixComplexityOuterMeasure_ballCubeDomination_iff
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : MeasureTheory.OuterMeasure (EuclideanSpace ℝ (Fin n))) :
    (∃ a : ℕ → ℝ, Tendsto (fun r => a r / r) atTop (𝓝 0) ∧
      ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        ENNReal.ofReal ((2 : ℝ)^(-a r)) *
          prefixComplexityOuterMeasure U (Metric.ball x (1 / (2 : ℝ)^r)) ≤
          μ (Metric.ball x (1 / (2 : ℝ)^r))) ↔
    (∃ a : ℕ → ℝ, Tendsto (fun r => a r / r) atTop (𝓝 0) ∧
      ∀ (r : ℕ) (m : Fin n → ℤ),
        ENNReal.ofReal ((2 : ℝ)^(-a r)) * prefixComplexityOuterMeasure U (dyadicCube r m) ≤
          μ (dyadicCube r m)) := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨c, hc⟩ := prefixComplexityOuterMeasure_cube_domination_of_ball U hU μ
      (fun r => ENNReal.ofReal ((2 : ℝ)^(-a r))) h
    refine ⟨_, dyadicScaleLoss_shift_add 1 ha (dyadicScaleLoss_prefix_tendsto_zero U hU c),
      fun r m => ?_⟩
    rw [dyadicScaleLoss_ofReal_add_prefix U hU]
    exact hc r m
  · rintro ⟨a, ha, h⟩
    obtain ⟨k, c, hc⟩ := prefixComplexityOuterMeasure_ball_domination_of_cube U hU μ
      (fun r => ENNReal.ofReal ((2 : ℝ)^(-a r))) h
    refine ⟨_, dyadicScaleLoss_shift_add k ha (dyadicScaleLoss_prefix_tendsto_zero U hU c),
      fun r x => ?_⟩
    rw [dyadicScaleLoss_ofReal_add_prefix U hU]
    exact hc r x

end Kolmogorov.PointToSet
