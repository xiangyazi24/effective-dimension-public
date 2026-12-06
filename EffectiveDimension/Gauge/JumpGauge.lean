/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.ExponentialGauge
import EffectiveDimension.Gauge.GaugedPointOrder
import EffectiveDimension.Gauge.GaugedStrongPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Jumps of gauge families and point information

The jump has finite positive-radius weights given by the binary
exponential of minus the reciprocal original weight. Its value at
infinite radius is infinite, as required by the extended gauge convention.
The critical-index characterizations apply to every natural-valued cost.

Reference: Lutz–Lutz–Mayordomo, Extending the Reach of the
Point-to-Set Principle, Observations 3.3 and 3.6, Lemma 3.4,
Corollary 3.5, and Theorem 3.7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal NNReal

noncomputable section

private def jumpKernel : Gauge :=
  exponentialGauge.gaugeAt ⟨1, by norm_num⟩

/-- Every gauge weight tends to zero at radius zero.
Lutz–Lutz–Mayordomo, Section 2 and Observation 3.3. -/
theorem Gauge.weight_tendsto_zero (g : Gauge) :
    Tendsto g.weight (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
  have h : ContinuousAt g.weight 0 :=
    g.continuous_finite.continuousAt
      (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))
  simpa only [g.zero] using h.tendsto

/-- Gauge weights vanish along positive real approximation radii.
Lutz–Lutz–Mayordomo, Section 2 and Theorem 3.7. -/
theorem Gauge.weight_tendsto_zero_ofReal (g : Gauge) :
    Tendsto (fun r : ℝ => g.weight (ENNReal.ofReal r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => ENNReal.ofReal r)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))
        |>.mono_left nhdsWithin_le_nhds)
  exact g.weight_tendsto_zero.comp h

private def jumpGaugeAt (g : Gauge) : Gauge where
  weight := fun r => jumpKernel.weight (g.weight r)
  zero := by rw [g.zero, jumpKernel.zero]
  mono := jumpKernel.mono.comp g.mono
  pos_finite := by
    intro r hr ht
    exact jumpKernel.pos_finite _ (g.pos_finite r hr ht).1
      (g.pos_finite r hr ht).2
  continuous_finite := by
    apply jumpKernel.continuous_finite.comp' g.continuous_finite
    intro r hr
    change (g.weight r) < ⊤
    by_cases hzero : r = 0
    · simpa only [hzero, g.zero] using (ENNReal.zero_lt_top)
    · exact (g.pos_finite r (pos_iff_ne_zero.mpr hzero) hr).2
  top := by rw [g.top, jumpKernel.top]

private theorem jumpKernel_weight {r : ℝ≥0∞}
    (hr : 0 < r) (ht : r < ⊤) :
    jumpKernel.weight r =
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / r.toReal)) := by
  have h := exponentialGauge_weight_ofReal
    (⟨1, by norm_num⟩ : PositiveGaugeIndex)
    (ENNReal.toReal_pos hr.ne' ht.ne)
  simpa only [ENNReal.ofReal_toReal ht.ne, jumpKernel] using h

private theorem jump_nhds_zero :
    𝓝 (0 : ℝ≥0∞) = 𝓝[>] (0 : ℝ≥0∞) ⊔ pure 0 := by
  have hset : Set.Ici (0 : ℝ≥0∞) = Set.univ := by
    ext r
    simp
  have hge : 𝓝[≥] (0 : ℝ≥0∞) = 𝓝 (0 : ℝ≥0∞) := by
    rw [hset, nhdsWithin_univ]
  rw [← hge, ← nhdsGT_sup_nhdsWithin_singleton,
    nhdsWithin_singleton]

private theorem jump_right_finite :
    ∀ᶠ r : ℝ≥0∞ in 𝓝[>] (0 : ℝ≥0∞), r ≠ ⊤ := by
  have h : ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞), r ≠ ⊤ :=
    ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
  exact h.filter_mono nhdsWithin_le_nhds

private theorem jump_right_toReal :
    Tendsto ENNReal.toReal (𝓝[>] (0 : ℝ≥0∞))
      (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left
        nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin, jump_right_finite]
      with r hr ht
    exact ENNReal.toReal_pos hr.ne' ht

private theorem jump_real_quotient_tendsto :
    Tendsto (fun r : ℝ => (2 : ℝ) ^ (-(1 : ℝ) / r) / r)
      (𝓝[>] 0) (𝓝 0) := by
  have h :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      1 (Real.log 2) (Real.log_pos (by norm_num))).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h.congr' (Eventually.of_forall ?_)
  intro r
  change (r⁻¹) ^ (1 : ℝ) * Real.exp (-Real.log 2 * r⁻¹) =
    (2 : ℝ) ^ (-(1 : ℝ) / r) / r
  rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [div_eq_mul_inv, neg_mul, mul_neg, one_mul]
  ring

private theorem jumpKernel_little_o (c : ℝ≥0) (hc : 0 < c) :
    jumpKernel.weight ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * r) := by
  have hcReal : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hsmall :=
    (jump_real_quotient_tendsto.comp jump_right_toReal).eventually
      (Iio_mem_nhds hcReal)
  have hright :
      jumpKernel.weight ≤ᶠ[𝓝[>] (0 : ℝ≥0∞)]
        (fun r => (c : ℝ≥0∞) * r) := by
    filter_upwards [self_mem_nhdsWithin, jump_right_finite, hsmall]
      with r hr ht hsmall
    have hrReal : 0 < r.toReal := ENNReal.toReal_pos hr.ne' ht
    have hmul : (2 : ℝ) ^ (-(1 : ℝ) / r.toReal) ≤
        (c : ℝ) * r.toReal :=
      ((div_lt_iff₀ hrReal).mp hsmall).le
    rw [jumpKernel_weight hr (lt_top_iff_ne_top.mpr ht)]
    have hcast :
        ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / r.toReal)) ≤
          ENNReal.ofReal ((c : ℝ) * r.toReal) :=
      ENNReal.ofReal_le_ofReal hmul
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / r.toReal)) ≤
          ENNReal.ofReal ((c : ℝ) * r.toReal) := hcast
      _ = (c : ℝ≥0∞) * r := by
        calc
          ENNReal.ofReal ((c : ℝ) * r.toReal) =
              ENNReal.ofReal (c : ℝ) * ENNReal.ofReal r.toReal :=
            ENNReal.ofReal_mul c.2
          _ = (c : ℝ≥0∞) * r := by
            rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal ht]
  have hpure :
      jumpKernel.weight ≤ᶠ[pure (0 : ℝ≥0∞)]
        (fun r => (c : ℝ≥0∞) * r) := by
    exact (Filter.eventually_pure).mpr
      (by simpa only [jumpKernel.zero, mul_zero] using
        (le_refl (0 : ℝ≥0∞)))
  rw [jump_nhds_zero]
  exact Filter.eventually_sup.mpr ⟨hright, hpure⟩

private theorem jumpKernel_half_bound
    {a b : ℝ≥0∞} (ha : 0 < a) (haTop : a < ⊤)
    (hb : 0 < b) (hbTop : b < ⊤)
    (hab : a ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * b) :
    jumpKernel.weight a ≤ jumpKernel.weight b * jumpKernel.weight b := by
  have haReal : 0 < a.toReal := ENNReal.toReal_pos ha.ne' haTop.ne
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbTop.ne
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hbTop.ne) hab
  have hhalf : a.toReal ≤ (1 / 2 : ℝ) * b.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_two] using hreal
  have hinv : (2 : ℝ) / b.toReal ≤ 1 / a.toReal := by
    apply (div_le_div_iff₀ hbReal haReal).2
    nlinarith only [hhalf]
  have hsum : (2 : ℝ) / b.toReal =
      1 / b.toReal + 1 / b.toReal := by ring
  rw [hsum] at hinv
  have hexponent :
      -(1 : ℝ) / a.toReal ≤
        -(1 : ℝ) / b.toReal + -(1 : ℝ) / b.toReal := by
    simpa only [neg_div, neg_add] using neg_le_neg hinv
  rw [jumpKernel_weight ha haTop, jumpKernel_weight hb hbTop,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

private theorem jumpGauge_cross_little_o
    (φ : GaugeFamily) (s t : PositiveGaugeIndex) (hst : s.1 < t.1)
    (c : ℝ≥0) (hc : 0 < c) :
    (jumpGaugeAt (φ.gaugeAt t)).weight ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * (jumpGaugeAt (φ.gaugeAt s)).weight r) := by
  have hcENN : (0 : ℝ≥0∞) < c := by exact_mod_cast hc
  have hsmall :=
    ((jumpGaugeAt (φ.gaugeAt s)).weight_tendsto_zero).eventually
      (Iio_mem_nhds hcENN)
  have hfinite : ∀ᶠ r : ℝ≥0∞ in 𝓝 (0 : ℝ≥0∞), r ≠ ⊤ :=
    ENNReal.isOpen_ne_top.mem_nhds ENNReal.zero_ne_top
  filter_upwards [φ.little_o s t hst (1 / 2) (by norm_num),
    hsmall, hfinite] with r hr hs ht
  by_cases hzero : r = 0
  · simp only [hzero, (jumpGaugeAt (φ.gaugeAt t)).zero,
      (jumpGaugeAt (φ.gaugeAt s)).zero, mul_zero, le_refl]
  have hrpos : 0 < r := pos_iff_ne_zero.mpr hzero
  have hrtop : r < ⊤ := lt_top_iff_ne_top.mpr ht
  have hsp := (φ.gaugeAt s).pos_finite r hrpos hrtop
  have htp := (φ.gaugeAt t).pos_finite r hrpos hrtop
  change jumpKernel.weight ((φ.gaugeAt t).weight r) ≤
    (c : ℝ≥0∞) * jumpKernel.weight ((φ.gaugeAt s).weight r)
  calc
    jumpKernel.weight ((φ.gaugeAt t).weight r) ≤
        jumpKernel.weight ((φ.gaugeAt s).weight r) *
          jumpKernel.weight ((φ.gaugeAt s).weight r) :=
      jumpKernel_half_bound htp.1 htp.2 hsp.1 hsp.2 hr
    _ ≤ (c : ℝ≥0∞) * jumpKernel.weight ((φ.gaugeAt s).weight r) :=
      mul_le_mul_of_nonneg_right hs.le (by positivity)

/-- The jump of an arbitrary gauge family, with value infinity at
infinite radius. Lutz–Lutz–Mayordomo, Observation 3.3. -/
def jumpGauge (φ : GaugeFamily) : GaugeFamily where
  gaugeAt := fun s => jumpGaugeAt (φ.gaugeAt s)
  little_o := jumpGauge_cross_little_o φ

/-- The jump vanishes at radius zero.
Lutz–Lutz–Mayordomo, Observation 3.3. -/
@[simp] theorem jumpGauge_weight_zero
    (φ : GaugeFamily) (s : PositiveGaugeIndex) :
    ((jumpGauge φ).gaugeAt s).weight 0 = 0 :=
  ((jumpGauge φ).gaugeAt s).zero

/-- The extended jump takes the value infinity at infinite radius.
Lutz–Lutz–Mayordomo, Observation 3.3. -/
@[simp] theorem jumpGauge_weight_top
    (φ : GaugeFamily) (s : PositiveGaugeIndex) :
    ((jumpGauge φ).gaugeAt s).weight ⊤ = ⊤ :=
  ((jumpGauge φ).gaugeAt s).top

/-- At positive finite radius the jump has the paper's exponential
formula. Lutz–Lutz–Mayordomo, Observation 3.3. -/
theorem jumpGauge_weight (φ : GaugeFamily) (s : PositiveGaugeIndex)
    {r : ℝ≥0∞} (hr : 0 < r) (ht : r < ⊤) :
    ((jumpGauge φ).gaugeAt s).weight r =
      ENNReal.ofReal ((2 : ℝ) ^
        (-(1 : ℝ) / ((φ.gaugeAt s).weight r).toReal)) :=
  jumpKernel_weight ((φ.gaugeAt s).pos_finite r hr ht).1
    ((φ.gaugeAt s).pos_finite r hr ht).2

/-- The jump formula at positive real radius.
Lutz–Lutz–Mayordomo, Observation 3.3. -/
theorem jumpGauge_weight_ofReal
    (φ : GaugeFamily) (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) :
    ((jumpGauge φ).gaugeAt s).weight (ENNReal.ofReal r) =
      ENNReal.ofReal ((2 : ℝ) ^
        (-(1 : ℝ) / ((φ.gaugeAt s).weight (ENNReal.ofReal r)).toReal)) :=
  jumpGauge_weight φ s (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top

/-- Jump weights tend to zero with the radius.
Lutz–Lutz–Mayordomo, Observation 3.3. -/
theorem jumpGauge_tendsto_zero (φ : GaugeFamily) (s : PositiveGaugeIndex) :
    Tendsto ((jumpGauge φ).gaugeAt s).weight
      (𝓝 (0 : ℝ≥0∞)) (𝓝 0) :=
  Gauge.weight_tendsto_zero _

/-- Each jump weight is little-o of the corresponding original
weight, in the small-multiplier neighborhood formulation.
Lutz–Lutz–Mayordomo, Lemma 3.4. -/
theorem jumpGauge_little_o
    (φ : GaugeFamily) (s : PositiveGaugeIndex)
    (c : ℝ≥0) (hc : 0 < c) :
    ((jumpGauge φ).gaugeAt s).weight ≤ᶠ[𝓝 (0 : ℝ≥0∞)]
      (fun r => (c : ℝ≥0∞) * (φ.gaugeAt s).weight r) :=
  ((φ.gaugeAt s).weight_tendsto_zero).eventually
    (jumpKernel_little_o c hc)

/-- Precision cost multiplied by the original gauge weight.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
noncomputable def gaugeCostProduct (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) (δ : ℝ) : ℝ≥0∞ :=
  (cost δ : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal δ)

/-- Exponential information mass for an arbitrary natural-valued
precision cost. Lutz–Lutz–Mayordomo, Section 3. -/
noncomputable def gaugeCostMass (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) (δ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ cost δ * (φ.gaugeAt s).weight (ENNReal.ofReal δ)

private noncomputable def gaugeCostDecay (g : Gauge) (δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^
    (-(1 / 2 : ℝ) * (g.weight (ENNReal.ofReal δ)).toReal⁻¹))

private theorem gaugeCost_ofReal_tendsto :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] (0 : ℝ))
      (𝓝 (0 : ℝ≥0∞)) := by
  simpa only [ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))
      |>.mono_left nhdsWithin_le_nhds)

private theorem gaugeCost_weight_tendsto (g : Gauge) :
    Tendsto (fun δ : ℝ => g.weight (ENNReal.ofReal δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
  g.weight_tendsto_zero_ofReal

private theorem gaugeCostDecay_tendsto (g : Gauge) :
    Tendsto (gaugeCostDecay g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hw : Tendsto
      (fun δ : ℝ => (g.weight (ENNReal.ofReal δ)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (gaugeCost_weight_tendsto g)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < (g.weight (ENNReal.ofReal δ)).toReal := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h := g.pos_finite (ENNReal.ofReal δ)
      (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  have hwr : Tendsto
      (fun δ : ℝ => (g.weight (ENNReal.ofReal δ)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, hp⟩
  have hi := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hwr
  have hn : Tendsto
      (fun δ : ℝ =>
        -(1 / 2 : ℝ) * (g.weight (ENNReal.ofReal δ)).toReal⁻¹)
      (𝓝[>] (0 : ℝ)) atBot := by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp
        (hi.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have he := (tendsto_rpow_atBot_of_base_gt_one
    (2 : ℝ) (by norm_num)).comp hn
  change Tendsto
    (fun δ : ℝ => ENNReal.ofReal ((2 : ℝ) ^
      (-(1 / 2 : ℝ) * (g.weight (ENNReal.ofReal δ)).toReal⁻¹)))
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞))
  have h2 := ENNReal.tendsto_ofReal he
  rw [ENNReal.ofReal_zero] at h2
  exact h2

private theorem gaugeCostProduct_eq_ofReal (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) {δ : ℝ} (hδ : 0 < δ) :
    gaugeCostProduct φ cost s δ =
      ENNReal.ofReal ((cost δ : ℝ) *
        ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal) := by
  have hw := (φ.gaugeAt s).pos_finite (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_lt_top
  unfold gaugeCostProduct
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal hw.2.ne]

private theorem gaugeCostMass_jump_eq_ofReal (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) {δ : ℝ} (hδ : 0 < δ) :
    gaugeCostMass (jumpGauge φ) cost s δ =
      ENNReal.ofReal ((2 : ℝ) ^ ((cost δ : ℝ) -
        ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal⁻¹)) := by
  unfold gaugeCostMass
  rw [jumpGauge_weight_ofReal φ s hδ,
    ← (show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num),
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  congr 1
  simp only [neg_div, one_div, sub_eq_add_neg]

/-- The binary logarithm of jump information mass is the original
cost product minus one, divided by the original positive weight.
Lutz–Lutz–Mayordomo, Observation 3.6. -/
theorem gaugeCostMass_jump_log (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) {δ : ℝ} (hδ : 0 < δ) :
    Real.logb 2 (gaugeCostMass (jumpGauge φ) cost s δ).toReal =
      ((cost δ : ℝ) * ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal - 1) /
        ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal := by
  have hw := (φ.gaugeAt s).pos_finite (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_lt_top
  have hwp := ENNReal.toReal_pos hw.1.ne' hw.2.ne
  rw [gaugeCostMass_jump_eq_ofReal φ cost s hδ,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _),
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  field_simp [hwp.ne']

private theorem gaugeCostMass_le_decay (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) {δ : ℝ} (hδ : 0 < δ)
    (hc : gaugeCostProduct φ cost s δ < (1 / 2 : ℝ≥0∞)) :
    gaugeCostMass (jumpGauge φ) cost s δ ≤
      gaugeCostDecay (φ.gaugeAt s) δ := by
  have hw := (φ.gaugeAt s).pos_finite (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_lt_top
  have hwp := ENNReal.toReal_pos hw.1.ne' hw.2.ne
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal (1 / 2 : ℝ) =
          ENNReal.ofReal (1 : ℝ) / ENNReal.ofReal (2 : ℝ) :=
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)
      _ = (1 / 2 : ℝ≥0∞) := by
        simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [gaugeCostProduct_eq_ofReal φ cost s hδ, ← hhalf] at hc
  have hreal :
      (cost δ : ℝ) * ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal <
        (1 / 2 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hc
  have hdiv : (cost δ : ℝ) <
      (1 / 2 : ℝ) / ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal :=
    (lt_div_iff₀ hwp).mpr hreal
  have he : (cost δ : ℝ) -
      ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal⁻¹ ≤
      -(1 / 2 : ℝ) *
        ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal⁻¹ := by
    rw [div_eq_mul_inv] at hdiv
    linarith only [hdiv]
  rw [gaugeCostMass_jump_eq_ofReal φ cost s hδ]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

private theorem gaugeCostProduct_lt_one_of_jump_mass (φ : GaugeFamily)
    (cost : ℝ → ℕ) (s : PositiveGaugeIndex) {δ : ℝ} (hδ : 0 < δ)
    (hm : gaugeCostMass (jumpGauge φ) cost s δ < 1) :
    gaugeCostProduct φ cost s δ < 1 := by
  have hw := (φ.gaugeAt s).pos_finite (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_lt_top
  have hwp := ENNReal.toReal_pos hw.1.ne' hw.2.ne
  rw [gaugeCostMass_jump_eq_ofReal φ cost s hδ] at hm
  have hr :
      (2 : ℝ) ^ ((cost δ : ℝ) -
        ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal⁻¹) < 1 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mp
      (by simpa only [ENNReal.ofReal_one] using hm)
  have he : (cost δ : ℝ) -
      ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal⁻¹ < 0 := by
    by_contra hn
    have hb := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hn)
    have hone : 1 ≤
        (2 : ℝ) ^ ((cost δ : ℝ) -
          ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal⁻¹) := by
      simpa only [Real.rpow_zero] using hb
    exact (not_lt_of_ge hone) hr
  have hc : (cost δ : ℝ) *
      ((φ.gaugeAt s).weight (ENNReal.ofReal δ)).toReal < 1 := by
    have h := mul_lt_mul_of_pos_right (sub_neg.mp he) hwp
    simpa only [inv_mul_cancel₀ hwp.ne'] using h
  rw [gaugeCostProduct_eq_ofReal φ cost s hδ]
  simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hc

private theorem gaugeCostProduct_eventually_le (φ : GaugeFamily)
    (cost : ℝ → ℕ) {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (c : ℝ≥0) (hc : 0 < c) :
    gaugeCostProduct φ cost t ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ => (c : ℝ≥0∞) * gaugeCostProduct φ cost s δ) := by
  have hw := gaugeCost_ofReal_tendsto.eventually
    (φ.little_o s t hst c hc)
  filter_upwards [hw] with δ hδ
  calc
    gaugeCostProduct φ cost t δ ≤
        (cost δ : ℝ≥0∞) *
          ((c : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal δ)) :=
      mul_le_mul' le_rfl hδ
    _ = (c : ℝ≥0∞) * gaugeCostProduct φ cost s δ := by
      unfold gaugeCostProduct
      ac_rfl

/-- A zero lower limit of the original-weight cost product gives zero
lower jump information mass at the same parameter.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostMass_jump_liminf_zero_of_product
    (φ : GaugeFamily) (cost : ℝ → ℕ) (s : PositiveGaugeIndex)
    (h : liminf (gaugeCostProduct φ cost s) (𝓝[>] (0 : ℝ)) = 0) :
    liminf (gaugeCostMass (jumpGauge φ) cost s) (𝓝[>] (0 : ℝ)) = 0 := by
  refine le_antisymm ((liminf_le_iff).mpr ?_) bot_le
  intro ε hε
  have hc : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      gaugeCostProduct φ cost s δ < (1 / 2 : ℝ≥0∞) :=
    (liminf_le_iff).mp h.le _ (by norm_num)
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      gaugeCostDecay (φ.gaugeAt s) δ < ε :=
    (gaugeCostDecay_tendsto (φ.gaugeAt s)).eventually (Iio_mem_nhds hε)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ :=
    self_mem_nhdsWithin
  have hcombined : ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      gaugeCostProduct φ cost s δ < (1 / 2 : ℝ≥0∞) ∧
        0 < δ ∧ gaugeCostDecay (φ.gaugeAt s) δ < ε :=
    hc.and_eventually (hpos.and hd)
  exact hcombined.mono (fun δ hδ =>
    (gaugeCostMass_le_decay φ cost s hδ.2.1 hδ.1).trans_lt hδ.2.2)

/-- A zero upper limit of the original-weight cost product gives zero
upper jump information mass at the same parameter.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostMass_jump_limsup_zero_of_product
    (φ : GaugeFamily) (cost : ℝ → ℕ) (s : PositiveGaugeIndex)
    (h : limsup (gaugeCostProduct φ cost s) (𝓝[>] (0 : ℝ)) = 0) :
    limsup (gaugeCostMass (jumpGauge φ) cost s) (𝓝[>] (0 : ℝ)) = 0 := by
  refine le_antisymm ((limsup_le_iff).mpr ?_) bot_le
  intro ε hε
  have hc : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      gaugeCostProduct φ cost s δ < (1 / 2 : ℝ≥0∞) :=
    (limsup_le_iff).mp h.le _ (by norm_num)
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      gaugeCostDecay (φ.gaugeAt s) δ < ε :=
    (gaugeCostDecay_tendsto (φ.gaugeAt s)).eventually (Iio_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hc, hd] with δ hδ hc hd
  exact (gaugeCostMass_le_decay φ cost s hδ hc).trans_lt hd

/-- Zero lower jump information mass implies a zero lower limit of
the original-weight cost product at every larger parameter.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostProduct_liminf_zero_of_jump_mass
    (φ : GaugeFamily) (cost : ℝ → ℕ) {s t : PositiveGaugeIndex}
    (hst : s.1 < t.1)
    (h : liminf (gaugeCostMass (jumpGauge φ) cost s)
      (𝓝[>] (0 : ℝ)) = 0) :
    liminf (gaugeCostProduct φ cost t) (𝓝[>] (0 : ℝ)) = 0 := by
  refine le_antisymm ((liminf_le_iff).mpr ?_) bot_le
  intro ε hε
  obtain ⟨c, hc, hce⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hc' : 0 < c := by exact_mod_cast hc
  have hm : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      gaugeCostMass (jumpGauge φ) cost s δ < 1 :=
    (liminf_le_iff).mp h.le _ (by norm_num)
  have hw := gaugeCostProduct_eventually_le φ cost hst c hc'
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ :=
    self_mem_nhdsWithin
  have hcombined : ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      gaugeCostMass (jumpGauge φ) cost s δ < 1 ∧
        0 < δ ∧ gaugeCostProduct φ cost t δ ≤
          (c : ℝ≥0∞) * gaugeCostProduct φ cost s δ :=
    hm.and_eventually (hpos.and hw)
  exact hcombined.mono
    (fun δ hδ => by
      have hp := gaugeCostProduct_lt_one_of_jump_mass
        φ cost s hδ.2.1 hδ.1
      calc
        gaugeCostProduct φ cost t δ ≤
            (c : ℝ≥0∞) * gaugeCostProduct φ cost s δ := hδ.2.2
        _ ≤ (c : ℝ≥0∞) * 1 := mul_le_mul' le_rfl hp.le
        _ < ε := by simpa only [mul_one] using hce)

/-- Zero upper jump information mass implies a zero upper limit of
the original-weight cost product at every larger parameter.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostProduct_limsup_zero_of_jump_mass
    (φ : GaugeFamily) (cost : ℝ → ℕ) {s t : PositiveGaugeIndex}
    (hst : s.1 < t.1)
    (h : limsup (gaugeCostMass (jumpGauge φ) cost s)
      (𝓝[>] (0 : ℝ)) = 0) :
    limsup (gaugeCostProduct φ cost t) (𝓝[>] (0 : ℝ)) = 0 := by
  refine le_antisymm ((limsup_le_iff).mpr ?_) bot_le
  intro ε hε
  obtain ⟨c, hc, hce⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hc' : 0 < c := by exact_mod_cast hc
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      gaugeCostMass (jumpGauge φ) cost s δ < 1 :=
    (limsup_le_iff).mp h.le _ (by norm_num)
  have hw := gaugeCostProduct_eventually_le φ cost hst c hc'
  filter_upwards [self_mem_nhdsWithin, hm, hw] with δ hδ hm hw
  have hp := gaugeCostProduct_lt_one_of_jump_mass φ cost s hδ hm
  calc
    gaugeCostProduct φ cost t δ ≤
        (c : ℝ≥0∞) * gaugeCostProduct φ cost s δ := hw
    _ ≤ (c : ℝ≥0∞) * 1 := mul_le_mul' le_rfl hp.le
    _ < ε := by simpa only [mul_one] using hce

private theorem gaugeCost_critical_eq
    (P Q : PositiveGaugeIndex → Prop)
    (hQP : ∀ s : PositiveGaugeIndex, Q s → P s)
    (hPQ : ∀ s t : PositiveGaugeIndex, s.1 < t.1 → P s → Q t) :
    (⨅ s : PositiveGaugeIndex, ⨅ (_ : P s), ENNReal.ofReal s.1) =
      ⨅ s : PositiveGaugeIndex, ⨅ (_ : Q s), ENNReal.ofReal s.1 := by
  apply le_antisymm
  · refine le_iInf fun s => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le_of_le (hQP s hs) le_rfl)
  · refine le_iInf fun s => le_iInf fun hs => ?_
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hεr : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    let t : PositiveGaugeIndex := ⟨s.1 + (ε : ℝ), add_pos s.2 hεr⟩
    have hst : s.1 < t.1 := by
      dsimp [t]
      linarith only [hεr]
    calc
      (⨅ u : PositiveGaugeIndex, ⨅ (_ : Q u), ENNReal.ofReal u.1) ≤
          ENNReal.ofReal t.1 :=
        iInf_le_of_le t (iInf_le_of_le (hPQ s t hst hs) le_rfl)
      _ = ENNReal.ofReal s.1 + ε := by
        dsimp [t]
        rw [ENNReal.ofReal_add s.2.le ε.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

/-- The lower jump critical index is characterized by the zero lower
limit of precision cost times the original gauge, for every natural
cost function. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostMass_jump_liminf_characterization
    (φ : GaugeFamily) (cost : ℝ → ℕ) :
    (⨅ s : PositiveGaugeIndex,
      ⨅ (_ : liminf (gaugeCostMass (jumpGauge φ) cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1) =
    ⨅ s : PositiveGaugeIndex,
      ⨅ (_ : liminf (gaugeCostProduct φ cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 :=
  gaugeCost_critical_eq _ _
    (gaugeCostMass_jump_liminf_zero_of_product φ cost)
    (fun _ _ hst h => gaugeCostProduct_liminf_zero_of_jump_mass φ cost hst h)

/-- The upper jump critical index is characterized by the zero upper
limit of precision cost times the original gauge, for every natural
cost function. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostMass_jump_limsup_characterization
    (φ : GaugeFamily) (cost : ℝ → ℕ) :
    (⨅ s : PositiveGaugeIndex,
      ⨅ (_ : limsup (gaugeCostMass (jumpGauge φ) cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1) =
    ⨅ s : PositiveGaugeIndex,
      ⨅ (_ : limsup (gaugeCostProduct φ cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 :=
  gaugeCost_critical_eq _ _
    (gaugeCostMass_jump_limsup_zero_of_product φ cost)
    (fun _ _ hst h => gaugeCostProduct_limsup_zero_of_jump_mass φ cost hst h)

/-- Jump mass is eventually bounded by the original mass for every
natural-valued cost. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem gaugeCostMass_jump_eventually_le
    (φ : GaugeFamily) (cost : ℝ → ℕ) (s : PositiveGaugeIndex) :
    gaugeCostMass (jumpGauge φ) cost s ≤ᶠ[𝓝[>] (0 : ℝ)]
      gaugeCostMass φ cost s := by
  have h := gaugeCost_ofReal_tendsto.eventually
    (jumpGauge_little_o φ s 1 (by norm_num))
  filter_upwards [h] with δ hδ
  have hw : ((jumpGauge φ).gaugeAt s).weight (ENNReal.ofReal δ) ≤
      (φ.gaugeAt s).weight (ENNReal.ofReal δ) := by
    simpa using hδ
  exact mul_le_mul_of_nonneg_left hw (by positivity)

/-- The lower jump critical index does not exceed the original
critical index for any cost. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem gaugeCostMass_jump_liminf_dimension_le
    (φ : GaugeFamily) (cost : ℝ → ℕ) :
    (⨅ s : PositiveGaugeIndex,
      ⨅ (_ : liminf (gaugeCostMass (jumpGauge φ) cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1) ≤
    ⨅ s : PositiveGaugeIndex,
      ⨅ (_ : liminf (gaugeCostMass φ cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 := by
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hz : liminf (gaugeCostMass (jumpGauge φ) cost s)
      (𝓝[>] (0 : ℝ)) = 0 :=
    le_antisymm
      ((liminf_le_liminf
        (gaugeCostMass_jump_eventually_le φ cost s)).trans_eq hs) bot_le
  exact iInf_le_of_le s (iInf_le_of_le hz le_rfl)

/-- The upper jump critical index does not exceed the original
critical index for any cost. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem gaugeCostMass_jump_limsup_dimension_le
    (φ : GaugeFamily) (cost : ℝ → ℕ) :
    (⨅ s : PositiveGaugeIndex,
      ⨅ (_ : limsup (gaugeCostMass (jumpGauge φ) cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1) ≤
    ⨅ s : PositiveGaugeIndex,
      ⨅ (_ : limsup (gaugeCostMass φ cost s)
        (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 := by
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hz : limsup (gaugeCostMass (jumpGauge φ) cost s)
      (𝓝[>] (0 : ℝ)) = 0 :=
    le_antisymm
      ((limsup_le_limsup
        (gaugeCostMass_jump_eventually_le φ cost s)).trans_eq hs) bot_le
  exact iInf_le_of_le s (iInf_le_of_le hz le_rfl)

/-- The jump information mass is eventually bounded by the original
information mass at the same parameter. Lutz–Lutz–Mayordomo,
Corollary 3.5. -/
theorem gaugedPointMass_jump_eventually_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X)
    (s : PositiveGaugeIndex) :
    gaugedPointMass P (jumpGauge φ) A x s ≤ᶠ[𝓝[>] (0 : ℝ)]
      gaugedPointMass P φ A x s := by
  have hr : Tendsto (fun r : ℝ => ENNReal.ofReal r)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))
        |>.mono_left nhdsWithin_le_nhds)
  have h := hr.eventually (jumpGauge_little_o φ s 1 (by norm_num))
  filter_upwards [h] with r hweight
  have hw : ((jumpGauge φ).gaugeAt s).weight (ENNReal.ofReal r) ≤
      (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
    simpa using hweight
  exact mul_le_mul_of_nonneg_left hw (by positivity)

/-- A zero lower information mass for a gauge implies the same
test for its jump. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem gaugedPointZero_jump
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X)
    (s : PositiveGaugeIndex) (h : GaugedPointZero P φ A x s) :
    GaugedPointZero P (jumpGauge φ) A x s := by
  unfold GaugedPointZero at h ⊢
  exact le_antisymm
    ((liminf_le_liminf
      (gaugedPointMass_jump_eventually_le P φ A x s)).trans_eq h)
    bot_le

/-- Taking the jump cannot increase lower gauged point dimension,
at any oracle. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem gaugedPointDimension_jump_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    gaugedPointDimension P (jumpGauge φ) A x ≤
      gaugedPointDimension P φ A x := by
  unfold gaugedPointDimension
  refine le_iInf fun s => le_iInf fun hs => ?_
  exact iInf_le_of_le s
    (iInf_le_of_le (gaugedPointZero_jump P φ A x s hs) le_rfl)

/-- Taking the jump cannot increase upper gauged point dimension,
at any oracle. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem gaugedStrongPointDimension_jump_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    gaugedStrongPointDimension P (jumpGauge φ) A x ≤
      gaugedStrongPointDimension P φ A x := by
  unfold gaugedStrongPointDimension
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hz : limsup (gaugedPointMass P (jumpGauge φ) A x s)
      (𝓝[>] (0 : ℝ)) = 0 :=
    le_antisymm
      ((limsup_le_limsup
        (gaugedPointMass_jump_eventually_le P φ A x s)).trans_eq hs)
      bot_le
  exact iInf_le_of_le s (iInf_le_of_le hz le_rfl)

end
end Kolmogorov.PointToSet
