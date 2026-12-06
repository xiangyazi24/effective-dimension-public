/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugeFamily
import EffectiveDimension.Hyperspace.FactorialMetric
import EffectiveDimension.Hyperspace.FactorialJumpPackingZero
import EffectiveDimension.Hyperspace.JumpGaugeHypotheses
import KolmogorovMathlib.PointToSet.Conformal.TheoremE.ActualDiameterBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Power gauges and actual-diameter packing on the factorial product


The power family satisfies the precision and scale hypotheses in
Lutz–Lutz–Mayordomo (2023), §§2, 4, and Theorems 5.2 and 5.4.
For the paper's actual-diameter convention, however, the factorial
product has packing dimension zero, as does its compact hyperspace
for the jump gauge.
-/


namespace Kolmogorov.PointToSet


open Filter
open scoped Topology ENNReal NNReal


noncomputable section


/-- The rational radii 2^(-n) for the power-gauge precision family,
Lutz–Lutz–Mayordomo (2023), §4. -/
def powerPrecisionRadius (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ n


/-- Positivity of the power-gauge precision radii,
Lutz–Lutz–Mayordomo (2023), §4. -/
theorem powerPrecisionRadius_pos (n : ℕ) :
    0 < powerPrecisionRadius n := by
  unfold powerPrecisionRadius
  positivity


/-- Real coercion of the power-gauge precision radii,
Lutz–Lutz–Mayordomo (2023), §4. -/
private theorem powerPrecisionRadius_cast (n : ℕ) :
    (powerPrecisionRadius n : ℝ) = (1 / 2 : ℝ) ^ n := by
  simp [powerPrecisionRadius]


/-- The power-gauge precision radii converge to zero,
Lutz–Lutz–Mayordomo (2023), §4. -/
theorem powerPrecisionRadius_tendsto_zero :
    Tendsto (fun n : ℕ => (powerPrecisionRadius n : ℝ))
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
  simpa only [powerPrecisionRadius_cast] using h


/-- A finite power-gauge weight at a nonnegative real radius,
Lutz–Lutz–Mayordomo (2023), §2. -/
private theorem powerGauge_weight_ofReal_rpow
    (s : PositiveGaugeIndex) (r : ℝ) (hr : 0 ≤ r) :
    (powerGauge.gaugeAt s).weight (ENNReal.ofReal r) =
      ENNReal.ofReal (r ^ s.1) := by
  change (ENNReal.ofReal r) ^ s.1 =
    ENNReal.ofReal (r ^ s.1)
  exact ENNReal.ofReal_rpow_of_nonneg hr s.2.le


/-- The successive power-gauge precision costs have ratio 2^s,
Lutz–Lutz–Mayordomo (2023), §4. -/
private theorem powerPrecision_next_cost_eq
    (s : PositiveGaugeIndex) (n : ℕ) :
    (powerGauge.gaugeAt s).weight
        (ENNReal.ofReal (powerPrecisionRadius n : ℝ)) =
      ENNReal.ofReal (2 ^ s.1) *
        (powerGauge.gaugeAt s).weight
          (ENNReal.ofReal (powerPrecisionRadius (n + 1) : ℝ)) := by
  have hα :
      (powerPrecisionRadius n : ℝ) =
        2 * (powerPrecisionRadius (n + 1) : ℝ) := by
    calc
      (powerPrecisionRadius n : ℝ) =
          (1 / 2 : ℝ) ^ n :=
        powerPrecisionRadius_cast n
      _ = 2 * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        ring
      _ = 2 * (powerPrecisionRadius (n + 1) : ℝ) := by
        rw [powerPrecisionRadius_cast (n + 1)]
  have hαpos : 0 < (powerPrecisionRadius n : ℝ) := by
    exact_mod_cast powerPrecisionRadius_pos n
  have hβpos : 0 < (powerPrecisionRadius (n + 1) : ℝ) := by
    exact_mod_cast powerPrecisionRadius_pos (n + 1)
  have htwo : 0 ≤ (2 : ℝ) ^ s.1 :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s.1
  calc
    _ = ENNReal.ofReal
          ((powerPrecisionRadius n : ℝ) ^ s.1) :=
      powerGauge_weight_ofReal_rpow s _ hαpos.le
    _ = ENNReal.ofReal
          ((2 : ℝ) ^ s.1 *
            (powerPrecisionRadius (n + 1) : ℝ) ^ s.1) := by
      rw [hα, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hβpos.le]
    _ = ENNReal.ofReal (2 ^ s.1) *
          ENNReal.ofReal
            ((powerPrecisionRadius (n + 1) : ℝ) ^ s.1) := by
      rw [← ENNReal.ofReal_mul htwo]
    _ = _ := by
      rw [← powerGauge_weight_ofReal_rpow s
        (powerPrecisionRadius (n + 1) : ℝ) hβpos.le]


/-- The cross-parameter precision quotient is geometric:
its ratio is 2^(-(t-s)), Lutz–Lutz–Mayordomo (2023), §4. -/
private theorem powerPrecision_cross_term
    (s t : PositiveGaugeIndex) (n : ℕ) :
    ((powerGauge.gaugeAt t).weight
        (ENNReal.ofReal (powerPrecisionRadius n : ℝ))).toReal /
      ((powerGauge.gaugeAt s).weight
        (ENNReal.ofReal (powerPrecisionRadius n : ℝ))).toReal =
      ((1 / 2 : ℝ) ^ (t.1 - s.1)) ^ n := by
  have hαpos : 0 < (powerPrecisionRadius n : ℝ) := by
    exact_mod_cast powerPrecisionRadius_pos n
  have hbase : 0 < (1 / 2 : ℝ) ^ n :=
    pow_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)) _
  rw [powerGauge_weight_ofReal_rpow t _ hαpos.le,
    powerGauge_weight_ofReal_rpow s _ hαpos.le]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hαpos.le t.1),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hαpos.le s.1)]
  rw [powerPrecisionRadius_cast]
  rw [← Real.rpow_sub hbase t.1 s.1]
  rw [← Real.rpow_pow_comm
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (t.1 - s.1) n]


/-- A paper precision family for the power gauge, with radii 2^(-n),
Lutz–Lutz–Mayordomo (2023), §4. -/
def powerPaperPrecisionFamily : PaperPrecisionFamily powerGauge where
  alpha := fun _ n => powerPrecisionRadius n
  alpha_pos := by
    intro s n
    exact powerPrecisionRadius_pos n
  alpha_zero := by
    intro s
    exact powerPrecisionRadius_tendsto_zero
  next_cost := by
    intro s
    refine ⟨2 ^ s.1,
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s.1, ?_⟩
    exact Filter.Eventually.of_forall fun n =>
      le_of_eq (powerPrecision_next_cost_eq s n)
  cross_summable := by
    intro s t hst
    have hq0 : 0 ≤ (1 / 2 : ℝ) ^ (t.1 - s.1) :=
      Real.rpow_nonneg (by norm_num) _
    have hq1 : (1 / 2 : ℝ) ^ (t.1 - s.1) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      apply Real.exp_lt_one_iff.mpr
      exact mul_neg_of_neg_of_pos
        (Real.log_neg (by norm_num) (by norm_num))
        (sub_pos.mpr hst)
    simpa only [powerPrecision_cross_term] using
      (summable_geometric_of_lt_one hq0 hq1)


/-- The power gauge has a precision family in the sense of
Lutz–Lutz–Mayordomo (2023), §4. -/
theorem powerGauge_hasPrecisionFamily :
    HasPrecisionFamily powerGauge :=
  ⟨powerPaperPrecisionFamily⟩


/-- Doubling a radius multiplies its power-gauge weight by 2^s,
Lutz–Lutz–Mayordomo (2023), Theorem 5.4. -/
theorem powerGauge_same_parameter_doubling
    (s : PositiveGaugeIndex) (r : ℝ) (hr : 0 ≤ r) :
    (powerGauge.gaugeAt s).weight (ENNReal.ofReal (2 * r)) =
      ENNReal.ofReal (2 ^ s.1) *
        (powerGauge.gaugeAt s).weight (ENNReal.ofReal r) := by
  have h2r : 0 ≤ 2 * r := mul_nonneg (by norm_num) hr
  have htwo : 0 ≤ (2 : ℝ) ^ s.1 :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s.1
  calc
    _ = ENNReal.ofReal ((2 * r) ^ s.1) :=
      powerGauge_weight_ofReal_rpow s _ h2r
    _ = ENNReal.ofReal (2 ^ s.1 * r ^ s.1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
    _ = ENNReal.ofReal (2 ^ s.1) *
          ENNReal.ofReal (r ^ s.1) := by
      rw [← ENNReal.ofReal_mul htwo]
    _ = _ := by
      rw [← powerGauge_weight_ofReal_rpow s r hr]


/-- For s < t, the power gauge at 2r is bounded by 2^t
times the power gauge at r for all sufficiently small positive r,
Lutz–Lutz–Mayordomo (2023), Theorem 5.2. -/
theorem powerGauge_cross_parameter_scale_eventually
    (s t : PositiveGaugeIndex) (hst : s.1 < t.1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (powerGauge.gaugeAt t).weight (ENNReal.ofReal (2 * r)) ≤
        ENNReal.ofReal (2 ^ t.1) *
          (powerGauge.gaugeAt s).weight (ENNReal.ofReal r) := by
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.eventually_of_mem
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
        (fun r hr => hr))
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hrsmall
  have hpow : r ^ t.1 ≤ r ^ s.1 :=
    Real.rpow_le_rpow_of_exponent_ge hr hrsmall.le (le_of_lt hst)
  have hreal : (2 * r) ^ t.1 ≤ 2 ^ t.1 * r ^ s.1 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    exact mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.1)
  have htwo : 0 ≤ (2 : ℝ) ^ t.1 :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.1
  calc
    _ = ENNReal.ofReal ((2 * r) ^ t.1) :=
      powerGauge_weight_ofReal_rpow t _ (mul_nonneg (by norm_num) hr.le)
    _ ≤ ENNReal.ofReal (2 ^ t.1 * r ^ s.1) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 ^ t.1) *
          (powerGauge.gaugeAt s).weight (ENNReal.ofReal r) := by
      rw [powerGauge_weight_ofReal_rpow s r hr.le,
        ← ENNReal.ofReal_mul htwo]


/-- The power gauge is bounded by 1/log(log(1/r)) at small positive
radii, Lutz–Lutz–Mayordomo (2023), Theorems 5.2 and 5.4. -/
theorem powerGauge_loglog_eventually_le
    (s : PositiveGaugeIndex) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((powerGauge.gaugeAt s).weight (ENNReal.ofReal r)).toReal ≤
        1 / Real.log (Real.log (r⁻¹)) := by
  have hlim : Tendsto
      (fun r : ℝ => Real.log (r⁻¹) * r ^ (s.1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_inv] using
      (tendsto_log_mul_rpow_nhdsGT_zero
        (div_pos s.2 (by norm_num : (0 : ℝ) < 2))).neg
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Real.log (r⁻¹) * r ^ (s.1 / 2) ≤ 1 :=
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      (fun _ h => h.le)
  have hlog : Tendsto (fun r : ℝ => Real.log (r⁻¹))
      (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hloglog : Tendsto
      (fun r : ℝ => Real.log (Real.log (r⁻¹)))
      (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < Real.log (r⁻¹) ∧
        0 < Real.log (Real.log (r⁻¹)) :=
    (hlog.eventually_gt_atTop 0).and
      (hloglog.eventually_gt_atTop 0)
  have hr_lt_one : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.eventually_of_mem
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
        (fun r hr => hr))
  filter_upwards
    [self_mem_nhdsWithin, hpositive, hsmall, hr_lt_one]
    with r hr hlogs hsmall hrsmall
  have hlogbound :
      Real.log (Real.log (r⁻¹)) ≤ Real.log (r⁻¹) := by
    have h := Real.log_le_sub_one_of_pos hlogs.1
    linarith
  have hhalf : s.1 / 2 ≤ s.1 := by
    linarith [s.2]
  have hpow : r ^ s.1 ≤ r ^ (s.1 / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrsmall.le hhalf
  have hprod :
      r ^ s.1 * Real.log (Real.log (r⁻¹)) ≤ 1 := by
    calc
      _ ≤ r ^ (s.1 / 2) * Real.log (r⁻¹) :=
        mul_le_mul hpow hlogbound hlogs.2.le
          (Real.rpow_nonneg hr.le _)
      _ = Real.log (r⁻¹) * r ^ (s.1 / 2) := by ring
      _ ≤ 1 := hsmall
  have hweight :
      ((powerGauge.gaugeAt s).weight (ENNReal.ofReal r)).toReal =
        r ^ s.1 := by
    rw [powerGauge_weight_ofReal_rpow s r hr.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le s.1)]
  rw [hweight]
  exact (le_div_iff₀ hlogs.2).2 hprod


/-- The actual-diameter power-gauged packing dimension on a metric
space, using disjoint open balls centred in the set, their actual
extended diameters, and weights diam^s, as in Lutz–Lutz–Mayordomo
(2023), §2. -/
def powerActualDiameterPackingDimension
    {X : Type*} [MetricSpace X] (E : Set X) : ℝ≥0∞ :=
  actualDiameterPackingDimension E


/-- The whole factorial product is compact, and hence is an analytic
set in its compact Polish metric space, Lutz–Lutz–Mayordomo (2023),
Theorem 5.4. -/
theorem factorialProduct_isCompact :
    IsCompact (Set.univ : Set FactorialProduct) :=
  isCompact_univ


/-- The actual-diameter power-gauged packing dimension of the whole
factorial product is exactly zero. At depth n, the cylinder count
times the s-th power of the exact factorial scale is eventually
bounded by the geometric sequence 2^(-s*n/2), Lutz–Lutz–Mayordomo
(2023), §2. -/
theorem factorialProduct_powerPackingDimension_eq_zero :
    powerActualDiameterPackingDimension
      (Set.univ : Set FactorialProduct) = 0 := by
  change actualDiameterPackingDimension
    (Set.univ : Set FactorialProduct) = 0
  exact factorialPackingDimension_eq_zero
    (inferInstance : MetricSpace FactorialProduct)
    factorialProduct_ultrametric
    factorialProduct_first_difference


/-- The factorial hyperspace and its base have equal actual-diameter
packing dimensions for the jump and power gauges, respectively,
Lutz–Lutz–Mayordomo (2023), Theorem 5.4. -/
theorem factorialTheorem54_dimensions_equal :
    jumpActualDiameterPackingDimension
        (Set.univ : Set FactorialHyperspace) =
      powerActualDiameterPackingDimension
        (Set.univ : Set FactorialProduct) := by
  rw [factorialHyperspace_jumpPackingDimension_eq_zero,
    factorialProduct_powerPackingDimension_eq_zero]


/-- The lower bound in Lutz–Lutz–Mayordomo (2023), Theorem 5.4,
holds with equality on the full factorial product. -/
theorem factorialTheorem54_lower_bound :
    powerActualDiameterPackingDimension
        (Set.univ : Set FactorialProduct) ≤
      jumpActualDiameterPackingDimension
        (Set.univ : Set FactorialHyperspace) := by
  rw [factorialProduct_powerPackingDimension_eq_zero,
    factorialHyperspace_jumpPackingDimension_eq_zero]


/-- The proposed strict separation of the jump and base packing
dimensions is false for the factorial product: both dimensions are
zero, Lutz–Lutz–Mayordomo (2023), Theorem 5.4. -/
theorem factorialTheorem54_strict_inequality_false :
    ¬ jumpActualDiameterPackingDimension
        (Set.univ : Set FactorialHyperspace) <
      powerActualDiameterPackingDimension
        (Set.univ : Set FactorialProduct) := by
  rw [factorialHyperspace_jumpPackingDimension_eq_zero,
    factorialProduct_powerPackingDimension_eq_zero]
  exact lt_irrefl 0


end


end Kolmogorov.PointToSet
